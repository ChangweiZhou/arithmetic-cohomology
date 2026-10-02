#!/usr/bin/env python3
"""Plan, or explicitly run, the complete configured-source proof acceptance DAG.

The normal --run uses real Lake through an isolated, serialized compiler shim.
--proof-only explicitly omits that Lake phase. No proof compiler or source/axiom
gate runs without --run. --validate-shadow runs only version/dependency probes.
"""
from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import time
import tomllib

from check_axioms import check as check_axioms
from check_source import check as check_source, mask_comments_and_strings

ROOT = Path(__file__).resolve().parents[1]
CONFIGS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
PARTS = ("olean", "olean.private", "olean.server", "ilean", "ir")
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$", re.M)
AXIOMS = re.compile(r"^\s*#print\s+axioms\s+([\w.']+)", re.M)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def dump(path, value):
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def guarded_lean(arguments):
    """Forward Lake's arguments verbatim; hold the shared locks across exec."""
    ed = read(ROOT / ".verification/lean-compiler-env.json")
    exe = Path(ed["lean_executable"])
    require(sha(exe) == ed["lean_executable_sha256"], "Pinned compiler changed")
    diagnostic = (arguments in (["--version"], ["--githash"], ["--print-prefix"])
                  or (len(arguments) == 2 and arguments[0] == "--deps"))
    require(diagnostic or os.environ.get("ARITHMETIC_FINAL_ALLOW_COMPILE") == "1",
            "Shadow compiler is diagnostic-only until final --run")
    home = ROOT.parent / ".arithmetic-watchdog"
    held = []
    # --version/--githash are tiny installation probes; --deps and all actual
    # compiles share the existing admission protocol and reserve both slots.
    if arguments not in (["--version"], ["--githash"], ["--print-prefix"]):
        while True:
            require(not (ROOT / ".verification/stop_after_current").exists(), "Build paused")
            with (home / "compiler-admission.lock").open("a") as admission:
                fcntl.flock(admission, fcntl.LOCK_EX)
                try:
                    for name in ("compiler.lock", "compiler-2.lock"):
                        stream = (home / name).open("a")
                        held.append(stream)
                        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    available = int(next(line.split()[1] for line in Path("/proc/meminfo").read_text().splitlines()
                                         if line.startswith("MemAvailable:"))) * 1024
                    if available >= 2684354560:
                        break
                except BlockingIOError:
                    pass
                for stream in held:
                    stream.close()
                held = []
            time.sleep(10)
        # Python descriptors default to close-on-exec; retain locks in real Lean.
        for stream in held:
            os.set_inheritable(stream.fileno(), True)
    logdir = Path(os.environ.get("ARITHMETIC_FINAL_INVOCATIONS", str(ROOT / ".verification/lake-shadow/invocations")))
    logdir.mkdir(parents=True, exist_ok=True)
    entry = {"started_at_utc": now(), "pid": os.getpid(), "cwd": os.getcwd(),
             "executable": str(exe), "executable_sha256": sha(exe), "arguments": arguments,
             "diagnostic": diagnostic, "reserved_both_compiler_slots": bool(held),
             "note": "Invocation record only; exit results are owned by the calling Lake process"}
    run_env = dict(os.environ)
    if not diagnostic and run_env.get("ARITHMETIC_FINAL_IMPORT_CACHE", "1") == "1":
        cache = Path("/tmp/arithmetic-mathlib-exported-8f9d9cff")
        manifest = cache / "MANIFEST.json"
        expected_manifest = "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
        require(sha(manifest) == expected_manifest, "Pinned exported Mathlib cache changed")
        cm = read(manifest)
        require(cm["mathlib_commit"] == "8f9d9cff6bd728b17a24e163c9402775d9e6a365"
                and cm["lean_version"] == "4.28.0", "Exported cache identity differs")
        actual = subprocess.check_output(
            ["git", "-C", str(ROOT / ".lake/packages/mathlib"), "rev-parse", "HEAD"],
            text=True).strip()
        require(actual == cm["mathlib_commit"], "Mathlib checkout differs from exported cache")
        run_env["LEAN_PATH"] = str(cache) + os.pathsep + run_env.get("LEAN_PATH", "")
        entry["exported_cache_manifest_sha256"] = expected_manifest
        entry["import_cache_note"] = "Same immutable export cache as validated focused checks; real Lake arguments and output paths unchanged"
    dump(logdir / (str(time.time_ns()) + "-" + str(os.getpid()) + ".json"), entry)
    os.execve(exe, [str(exe), *arguments], run_env)


def shadow_environment(root):
    ed = read(root / ".verification/lean-compiler-env.json")
    original = Path(ed["lean_executable"]).parent.parent
    shadow = root / ".verification/lake-shadow"
    (shadow / "bin").mkdir(parents=True, exist_ok=True)
    for item in original.iterdir():
        if item.name != "bin":
            link = shadow / item.name
            if not link.exists():
                link.symlink_to(item, target_is_directory=item.is_dir())
            require(link.is_symlink() and link.resolve() == item.resolve(), f"Unexpected shadow path: {link}")
    for item in (original / "bin").iterdir():
        if item.name != "lean":
            link = shadow / "bin" / item.name
            if not link.exists():
                link.symlink_to(item)
            require(link.is_symlink() and link.resolve() == item.resolve(), f"Unexpected shadow binary: {link}")
    wrapper = shadow / "bin/lean"
    # Queue in small flock processes, rather than accumulating a Python process
    # for every ready Lake module while the single compiler is busy.
    require(Path("/usr/bin/flock").is_file(), "The supported flock utility is missing")
    body = ("#!/bin/sh\nexec /usr/bin/flock -F " + shlex.quote(str(shadow / "compiler-queue.lock"))
            + " " + shlex.quote(sys.executable) + " " + shlex.quote(str(Path(__file__).resolve()))
            + ' --guard-lean "$@"\n')
    require(not wrapper.is_symlink(), "Wrapper cannot overwrite a symlink")
    if not wrapper.exists() or wrapper.read_text() != body:
        wrapper.write_text(body)
        wrapper.chmod(0o755)
    env = dict(os.environ)
    for key, value in ed["env"].items():
        if value is None:
            env.pop(key, None)
        else:
            env[key] = value
    env.update(LAKE_OVERRIDE_LEAN="true", LEAN_SYSROOT=str(shadow), LEAN=str(wrapper),
               LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    env.pop("ARITHMETIC_FINAL_ALLOW_COMPILE", None)
    return original / "bin/lake", wrapper, env


def validate_shadow(root):
    ident = identity(root)
    lake, wrapper, env = shadow_environment(root)
    observed = subprocess.check_output([str(lake), "env", "printenv", "LEAN", "LEAN_SYSROOT"], cwd=root, env=env, text=True)
    require(observed.splitlines() == [str(wrapper), str(wrapper.parent.parent)], "Lake did not select the shadow compiler")
    source = "RequestProject/ClosedImmersion/OpenRestriction.lean"
    results = {}
    original = read(root / ".verification/lean-compiler-env.json")["lean_executable"]
    for arguments in (["--version"], ["--deps", source]):
        command = [str(lake), "env", str(wrapper), *arguments]
        wrapped = subprocess.check_output(command, cwd=root, env=env)
        direct = subprocess.check_output([original, *arguments], cwd=root, env=env)
        # Symlinked standard-library paths may legitimately have different spelling.
        normalized = wrapped.replace(str(wrapper.parent.parent).encode(), str(Path(original).parent.parent).encode())
        require(normalized == direct.replace(str(wrapper.parent.parent).encode(), str(Path(original).parent.parent).encode()),
                "Shadow diagnostic differs from the original compiler")
        results[arguments[0]] = {"command": command, "stdout_sha256": hashlib.sha256(wrapped).hexdigest(),
                               "matches_original_after_sysroot_path_normalization": True}
    result = {"passed": True, "validated_at_utc": now(), "identity": ident,
              "wrapper_sha256": sha(wrapper), "script_sha256": sha(Path(__file__).resolve()),
              "lake_executable": str(lake), "lake_executable_sha256": sha(lake),
              "probes": results, "literal_lake_build": "not_run", "proof_compiles": 0}
    dump(root / ".verification/lake-shadow/VALIDATION.json", result)
    return result


def graph(root):
    """Fail closed if the current simple Lake target configuration changes."""
    cfg = tomllib.loads((root / "lakefile.toml").read_text())
    require(set(cfg) == {"name", "defaultTargets", "require", "lean_lib"},
            "Unsupported Lake configuration; review target coverage first")
    require(cfg["name"] == "RequestProject" and cfg["defaultTargets"] == ["RequestProject"]
            and cfg["lean_lib"] == [{"name": "RequestProject", "globs": ["RequestProject.+"]}],
            "Target changed; this supervisor supports exactly RequestProject.+")
    files = {str(p.relative_to(root).with_suffix("")).replace("/", "."): p
             for p in sorted((root / "RequestProject").rglob("*.lean"))}
    require(files, "No configured target sources")
    deps, audits = {}, {}
    for name, path in files.items():
        code = mask_comments_and_strings(path.read_text())
        imports = set()
        for match in IMPORT.finditer(code):
            for module in match[1].split():
                require(re.fullmatch(r"[A-Za-z_][\w'.]*", module),
                        f"Unsupported import syntax in {path}: {module}")
                local = root / (module.replace(".", "/") + ".lean")
                if module.startswith("RequestProject.") or local.is_file():
                    require(module in files, f"Uncovered/missing local import: {name} -> {module}")
                    imports.add(module)
        deps[name] = imports
        if names := AXIOMS.findall(code):
            audits[name] = names
    order, seen, active = [], set(), set()

    def visit(name):
        require(name not in active, f"Import cycle at {name}")
        if name in seen:
            return
        active.add(name)
        for dep in sorted(deps[name]):
            visit(dep)
        active.remove(name)
        seen.add(name)
        order.append(name)

    # Put independent audits last; imported audit modules still obey the DAG.
    for name in sorted(files, key=lambda n: (n in audits, n)):
        visit(name)
    frozen = {str(p.relative_to(root)): sha(p) for p in files.values()}
    frozen.update({p: sha(root / p) for p in CONFIGS})
    inputs, legacy = {}, {}
    for name in order:
        rel = str(files[name].relative_to(root))
        inputs[name] = {p: frozen[p] for p in CONFIGS}
        for dep in deps[name]:
            inputs[name].update(inputs[dep])
        inputs[name][rel] = frozen[rel]
        legacy[name] = hashlib.sha256((frozen[rel] + "\n" + "".join(
            d + ":" + legacy[d] + "\n" for d in sorted(deps[name]))).encode()).hexdigest()
    return files, deps, audits, order, frozen, inputs, legacy


def identity(root):
    ep = root / ".verification/lean-compiler-env.json"
    ed = read(ep)
    vd = read(root / ".verification/lean-env-validation.json")
    require(ed["root"] == str(root) and vd["passed"]
            and sha(ep) == vd["env_capture_sha256"], "Invalid cached Lake environment")
    require(all(sha(root / k) == v for k, v in ed["config_hashes"].items())
            and set(ed["config_hashes"]) == set(CONFIGS), "Compiler config changed")
    require(sha(Path(ed["lean_executable"])) == ed["lean_executable_sha256"],
            "Pinned compiler changed")
    packages = []
    for package in read(root / "lake-manifest.json")["packages"]:
        path = root / ".lake/packages" / package["name"]
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"], text=True)
        require(rev == package["rev"] and not dirty,
                f"Pinned package changed: {package['name']}")
        packages.append({"name": package["name"], "rev": rev})
    return {"env_capture_sha256": sha(ep), "lean_version": ed["lean_version"],
            "lean_executable_sha256": ed["lean_executable_sha256"],
            "config_hashes": ed["config_hashes"], "packages": packages}


def artifact_hashes(root, name, source):
    base = ".lake/build/lib/lean/" + name.replace(".", "/")
    is_module = bool(re.match(r"\s*module\b", mask_comments_and_strings(source)))
    extensions = PARTS if is_module else ("olean", "ilean")
    paths = [base + "." + part for part in extensions]
    if not all((root / p).is_file() for p in paths):
        return {}
    return {p: sha(root / p) for p in paths}


def focused_match(root, name, row, expected, artifacts, env_id):
    return (row.get("module") == name and row.get("terminal") is True
            and row.get("exit_code") == 0 and row.get("source_unchanged") is True
            and row.get("inputs_unchanged") is True
            and row.get("project_import_source_hashes") == expected
            and row.get("input_sha256") == hashlib.sha256(json.dumps(expected, sort_keys=True).encode()).hexdigest()
            and row.get("cached_lake_env_sha256") == env_id
            and artifacts and row.get("artifact_sha256") == artifacts
            and row.get("olean_sha256") == artifacts.get(
                ".lake/build/lib/lean/" + name.replace(".", "/") + ".olean"))


def legacy_bundles(root, ident):
    bundles = []
    for base in (root.parent / "arithmetic-integration/verification/aristotle-consolidation",
                 root.parent / "arithmetic-recovered/verification/iteration-2-fresh"):
        mp = base / "ARTIFACT_BACKUP_MANIFEST.json"
        if not mp.exists():
            continue
        manifest = read(mp)
        hashes = manifest["sha256"]
        checkpoint = base / ("ARTIFACT_CHECKPOINT.json" if (base / "ARTIFACT_CHECKPOINT.json").exists() else "CHECKS.json")
        prefix = "verification/" + base.name + "/"
        if hashes.get(prefix + checkpoint.name) != sha(checkpoint):
            continue
        data = read(checkpoint)
        if (data.get("lean_version") != ident["lean_version"]
                or data.get("mathlib_commit") != next(p["rev"] for p in ident["packages"] if p["name"] == "mathlib")
                or any(hashes.get(k) != v for k, v in ident["config_hashes"].items())):
            continue
        bundles.append((base, mp, hashes, prefix))
    return bundles


def reuse(root, name, expected, legacy_hash, artifacts, ident, bundles):
    if not artifacts:
        return None
    receipt = root / "verification/focused-runs/receipts" / (name + ".json")
    if receipt.exists():
        row = read(receipt)
        if focused_match(root, name, row, expected, artifacts, ident["env_capture_sha256"]):
            log = root / row["log"]
            if log.is_file():
                return {"receipt": str(receipt), "receipt_sha256": sha(receipt),
                        "log": str(log), "log_sha256": sha(log), "kind": "focused"}
    for base, mp, hashes, prefix in bundles:
        rp = base / "receipts" / (name + ".json")
        if not rp.is_file() or hashes.get(prefix + "receipts/" + rp.name) != sha(rp):
            continue
        row = read(rp)
        rel = name.replace(".", "/") + ".lean"
        if (row.get("module") != name or row.get("exit_code") != 0
                or row.get("source_unchanged") is not True
                or row.get("source_sha256") != expected[rel]
                or row.get("input_sha256") != legacy_hash
                or any(hashes.get(k) != v for k, v in artifacts.items())
                or row.get("olean_sha256") != artifacts[".lake/build/lib/lean/" + name.replace(".", "/") + ".olean"]):
            continue
        # Recursive source map and all artifact parts come from the immutable bundle.
        if any(hashes.get(k) != v for k, v in expected.items()):
            continue
        log = base / row["log"]
        if not log.is_file() or hashes.get(prefix + row["log"]) != sha(log):
            continue
        return {"receipt": str(rp), "receipt_sha256": sha(rp), "kind": "legacy",
                "manifest": str(mp), "manifest_sha256": sha(mp),
                "log": str(log), "log_sha256": sha(log)}
    return None


JOB = re.compile(r"^\S+\s+\[\d+/\d+\]\s+(\w+)\s+(\S+)")
DIAGNOSTIC = re.compile(r"^(info|warning|error|trace):\s*(.*)$")


def lake_audit_extract(text, name, relative):
    """Select one freshly Built job; preserve multiline Lean diagnostics."""
    blocks, current = [], None
    for number, line in enumerate(text.splitlines(), 1):
        if match := JOB.match(line):
            current = {"action": match[1], "module": match[2], "line": number,
                       "header": line, "lines": []}
            blocks.append(current)
        elif current is not None:
            current["lines"].append(line)
    matching = [b for b in blocks if b["module"] == name]
    require(len(matching) == 1 and matching[0]["action"] == "Built",
            "No unique fresh Built job for " + name)
    block = matching[0]
    output, taking = [], False
    location = re.compile(r"^(?:.*/)?" + re.escape(relative) + r":\d+:\d+:\s?(.*)$")
    for line in block["lines"]:
        # Exact whole-build footer forms from pinned Lake/Build/Run.lean:279-294.
        if line == "Some required targets logged failures:" or re.fullmatch(
                r"(?:Build completed successfully|All targets up-to-date) \(\d+ jobs?\)\.", line):
            break
        if match := DIAGNOSTIC.match(line):
            located = location.match(match[2])
            taking = bool(located and match[1] == "info")
            if located and match[1] == "error":
                raise RuntimeError("Error in purported successful audit job: " + name)
            if taking:
                output.append(located[1])
        elif taking:
            output.append(line)
    return "\n".join(output).strip() + "\n", {k: block[k] for k in ("line", "header")}


def load_lake_audit_run(root, run, ident, *, current=False):
    run = run.resolve()
    require(run.parent == (root / "verification/final-acceptance").resolve(),
            "Audit evidence must be an existing final-acceptance run")
    checks = read(run / "CHECKS.json")
    require(current or checks.get("terminal") is True, "Prior Lake run is not terminal")
    require(checks.get("identity") == ident, "Prior audit compiler/config/package identity differs")
    lake = checks.get("literal_lake_build")
    require(isinstance(lake, dict) and isinstance(lake.get("exit_code"), int),
            "Missing actual Lake exit evidence")
    log = run / "LAKE_BUILD.log"
    require(Path(lake["log"]).resolve() == log and sha(log) == lake["log_sha256"],
            "Lake log path/hash differs from recorded exit evidence")
    return {"run": run, "checks": checks, "sources": read(run / "SOURCE_HASHES_INITIAL.json"),
            "log": log, "log_sha256": sha(log), "text": log.read_text(),
            "invocations": [(p, read(p)) for p in sorted((run / "lake-invocations").glob("*.json"))]}


def lake_audit_candidate(root, run, name, source, expected, ident, label, destination, digest_cache):
    """Create genuine Lake-audit evidence, never a fabricated focused receipt."""
    def digest(path):
        key = str(path)
        if key not in digest_cache:
            digest_cache[key] = sha(path)
        return digest_cache[key]

    relative = name.replace(".", "/") + ".lean"
    require(all(run["sources"].get(k) == v for k, v in expected.items()),
            "Audit recursive source/config closure changed: " + name)
    extracted, job = lake_audit_extract(run["text"], name, relative)
    parsed = check_axioms(source, extracted)
    require(parsed["passed"], "Lake audit parser failed for " + name + ": " + json.dumps(parsed))
    matches = [(p, x) for p, x in run["invocations"]
               if str(root / relative) in x.get("arguments", []) and not x.get("diagnostic")]
    require(len(matches) == 1, "Audit has no unique fresh compiler invocation: " + name)
    invocation, call = matches[0]
    require(call.get("executable_sha256") == ident["lean_executable_sha256"]
            and call.get("reserved_both_compiler_slots") is True and Path(call["cwd"]).resolve() == root,
            "Audit compiler invocation identity differs: " + name)
    base = root / ".lake/build/lib/lean" / name.replace(".", "/")
    trace_path = Path(str(base) + ".trace")
    trace = read(trace_path)
    require(trace.get("synthetic") is False and not any(x.get("level") == "error" for x in trace["log"]),
            "Audit requires a genuine successful native Lake trace: " + name)
    location = re.compile(r"^(?:.*/)?" + re.escape(relative) + r":\d+:\d+:\s?(.*)$", re.S)
    trace_text = "\n".join(match[1] for entry in trace["log"]
                           if entry.get("level") == "info" and (match := location.match(entry["message"])))
    require(trace_text.strip() == extracted.strip(), "Native trace/raw log audit differs: " + name)
    support = {str(run["log"]): run["log_sha256"], str(invocation): digest(invocation),
               str(run["run"] / "SOURCE_HASHES_INITIAL.json"): digest(run["run"] / "SOURCE_HASHES_INITIAL.json"),
               str(trace_path): digest(trace_path)}
    # Native Lake output descriptors must agree with their genuine hash sidecars.
    # SHA256 freezes the actual bytes before the corrected run; no trace is written.
    descriptors = [s for value in trace["outputs"].values()
                   for s in (value if isinstance(value, list) else [value])]
    for descriptor in descriptors:
        native_hash, extension = descriptor.split(".", 1)
        directory = "ir" if extension in ("c", "bc") else "lib/lean"
        artifact = root / ".lake/build" / directory / (name.replace(".", "/") + "." + extension)
        sidecar = Path(str(artifact) + ".hash")
        require(sidecar.read_text().strip() == native_hash, "Native artifact/hash-sidecar mismatch: " + str(artifact))
        support.update({str(artifact): digest(artifact), str(sidecar): digest(sidecar)})
    setup = root / ".lake/build/ir" / (name.replace(".", "/") + ".setup.json")
    argv = call["arguments"]
    require("--setup" in argv and Path(argv[argv.index("--setup") + 1]).resolve() == setup.resolve(),
            "Compiler setup path differs: " + name)
    require(read(setup)["name"] == name, "Compiler setup module differs: " + name)
    support[str(setup)] = digest(setup)
    for rel in expected:
        if rel.endswith(".lean"):
            module = rel[:-5].replace("/", ".")
            parts = artifact_hashes(root, module, (root / rel).read_text())
            require(parts, "Missing recursive proof artifact: " + module)
            support.update({str(root / p): h for p, h in parts.items()})
    destination.mkdir(parents=True, exist_ok=True)
    extract = destination / (name + ".txt")
    extract.write_text(extracted)
    support[str(extract)] = sha(extract)
    evidence = {"kind": "lake_audit", "origin": label, "run": str(run["run"]),
                "whole_run_exit_code": run["checks"]["literal_lake_build"]["exit_code"],
                "log": str(run["log"]), "log_sha256": run["log_sha256"],
                "built_job": job, "invocation": str(invocation), "audit_extract": str(extract),
                "source_closure_sha256": expected, "supporting_sha256": support,
                "artifact_capture_note": "Actual bytes captured from genuine successful Lake output before reuse; unchanged across corrected acceptance"}
    proof = artifact_hashes(root, name, source)
    return {"evidence": evidence, "axiom_audit": parsed, "artifact_sha256": proof}


def lake_audit_still_matches(candidate):
    return all(Path(p).is_file() and sha(Path(p)) == digest
               for p, digest in candidate["evidence"]["supporting_sha256"].items())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--run", action="store_true", help="Launch only after all semantic edits are complete")
    ap.add_argument("--proof-only", action="store_true", help="Explicitly omit actual Lake; report the gap")
    ap.add_argument("--validate-shadow", action="store_true", help="Only version/dependency probes; no proof compiles")
    ap.add_argument("--no-import-cache", action="store_true")
    ap.add_argument("--reuse-lake-audits-from", type=Path, action="append", default=[],
                    help="Reuse matched fresh audits from a terminal integration run; repeat for additional runs")
    args = ap.parse_args()
    require(not (args.reuse_lake_audits_from and args.proof_only),
            "Lake-audit reuse requires a corrected full Lake target with exit zero")
    root = ROOT
    if args.validate_shadow:
        require(not args.run, "Keep shadow validation separate from acceptance")
        print(json.dumps(validate_shadow(root), indent=2))
        return 0
    files, deps, audits, order, frozen, inputs, legacy = graph(root)
    plan = {"mode": "run" if args.run else "plan_only", "target": "RequestProject.+",
            "target_source_count": len(files), "audit_source_count": len(audits),
            "audit_declaration_count": sum(map(len, audits.values())),
            "order": order, "fresh_audits": audits,
            "literal_lake_build": "not_run", "passed": False}
    if not args.run:
        print(json.dumps(plan, indent=2))
        return 0
    os.chdir(root)
    state = root / ".verification"
    with (state / "final-acceptance.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S%f")
        out = root / "verification/final-acceptance" / stamp
        out.mkdir(parents=True, exist_ok=False)
        result = {**plan, "started_at_utc": now(), "terminal": False, "modules": [],
                  "scope": "All configured project sources; receipt-validated incremental proof build plus fresh listed audits"}
        child = None
        child_group = False

        def interrupted(sig, frame):
            if child is not None and child.poll() is None:
                if child_group:
                    os.killpg(child.pid, sig)
                else:
                    child.send_signal(sig)  # runner forwards to its Lean process group
            raise KeyboardInterrupt

        signal.signal(signal.SIGINT, interrupted)
        signal.signal(signal.SIGTERM, interrupted)

        def persist():
            dump(out / "CHECKS.json", result)
            dump(state / "final-acceptance-current.json", {
                "run": str(out), "updated_at_utc": now(), "supervisor_pid": os.getpid(),
                "completed": len(result["modules"]), "total": len(order),
                "active": result.get("active"), "active_details": result.get("active_details"),
                "terminal": result["terminal"],
                "passed": result["passed"], "error": result.get("error")})

        def unchanged():
            require(graph(root)[4] == frozen, "Source set or configuration changed during acceptance")

        try:
            persist()
            ident = identity(root)
            result["identity"] = ident
            runner = root.parent / ".arithmetic-watchdog/run_focused.py"
            controls = {str(p): sha(p) for p in [runner, Path(__file__).resolve(),
                        root / "scripts/check_source.py", root / "scripts/check_axioms.py"]}
            result["supervisor_and_gate_hashes"] = controls
            dump(out / "SOURCE_HASHES_INITIAL.json", frozen)
            dump(out / "TARGET_DAG.json", {n: sorted(deps[n]) for n in order})
            scan = check_source(root)
            dump(out / "SOURCE_SCAN_INITIAL.json", scan)
            require(scan["passed"], "Initial source scan failed")
            bundles = legacy_bundles(root, ident)
            prior_audits = {}
            for index, previous_path in enumerate(args.reuse_lake_audits_from):
                previous = load_lake_audit_run(root, previous_path, ident)
                saved = out / "lake-audit-evidence" / (f"prior-{index + 1}-" + previous["run"].name)
                saved.mkdir(parents=True)
                # Preserve each original whole-run outcome, including failures.
                for filename in ("CHECKS.json", "LAKE_BUILD.log", "SOURCE_HASHES_INITIAL.json"):
                    (saved / filename).write_bytes((previous["run"] / filename).read_bytes())
                summary = {"path": str(previous["run"]),
                    "whole_run_exit_code": previous["checks"]["literal_lake_build"]["exit_code"],
                    "log_sha256": previous["log_sha256"],
                    "preserved_files": {str(p): sha(p) for p in saved.iterdir()}, "rejected_audits": {}}
                result.setdefault("prior_lake_runs", []).append(summary)
                accepted = {}
                digests = {}
                for name in audits:
                    try:
                        accepted[name] = lake_audit_candidate(root, previous, name, files[name].read_text(),
                            inputs[name], ident, "prior_run", saved, digests)
                    except (RuntimeError, OSError, KeyError, ValueError) as error:
                        summary["rejected_audits"][name] = str(error)
                # Later supplied runs take precedence only for genuinely fresh,
                # fully matched successful jobs; Replayed jobs replace nothing.
                prior_audits.update(accepted)
                dump(saved / "AUDIT_EVIDENCE.json", accepted)
                persist()
            if not args.proof_only:
                lake, wrapper, lake_env = shadow_environment(root)
                validation = read(root / ".verification/lake-shadow/VALIDATION.json")
                require(validation["passed"] and validation["identity"] == ident
                        and validation["script_sha256"] == sha(Path(__file__).resolve())
                        and validation["wrapper_sha256"] == sha(wrapper)
                        and validation["lake_executable_sha256"] == sha(lake),
                        "Run --validate-shadow against this exact final supervisor first")
                lake_env.update(ARITHMETIC_FINAL_ALLOW_COMPILE="1",
                                ARITHMETIC_FINAL_IMPORT_CACHE="0" if args.no_import_cache else "1",
                                ARITHMETIC_FINAL_INVOCATIONS=str(out / "lake-invocations"))
                command = [str(lake), "--no-cache", "build", "RequestProject"]
                result["active"] = "lake build RequestProject"
                result["lake_command"] = command
                persist()
                log = out / "LAKE_BUILD.log"
                print("Running real Lake with a serialized pinned compiler", flush=True)
                with log.open("w") as stream:
                    child_group = True
                    child = subprocess.Popen(command, cwd=root, env=lake_env, stdout=stream,
                                             stderr=subprocess.STDOUT, start_new_session=True)
                    while child.poll() is None:
                        invocations = sorted((out / "lake-invocations").glob("*.json"))
                        last = read(invocations[-1]) if invocations else None
                        result["active_details"] = {
                            "lake_pid": child.pid, "sampled_at_utc": now(),
                            "log_bytes": log.stat().st_size, "wrapper_invocations": len(invocations),
                            "latest_invocation": str(invocations[-1]) if invocations else None,
                            "latest_compiler_sources": [arg for arg in last["arguments"] if arg.endswith(".lean")] if last else [],
                            "latest_compiler_pid": last["pid"] if last else None}
                        persist()
                        time.sleep(10)
                    rc = child.returncode
                child = None
                child_group = False
                result["active_details"] = None
                result["literal_lake_build"] = {"exit_code": rc, "log": str(log), "log_sha256": sha(log)}
                persist()
                require(rc == 0, "Actual Lake target failed; inspect LAKE_BUILD.log")
                unchanged()
            current_audit_run = load_lake_audit_run(root, out, ident, current=True) if args.reuse_lake_audits_from else None
            current_digests = {}
            for name in order:
                unchanged()
                require(not (state / "stop_after_current").exists(), "Paused by stop_after_current")
                require(all(sha(Path(p)) == v for p, v in controls.items()), "Runner or gates changed")
                source = files[name].read_text()
                arts = artifact_hashes(root, name, source)
                hit = None if name in audits else reuse(root, name, inputs[name], legacy[name], arts, ident, bundles)
                row = {"module": name, "source_sha256": frozen[str(files[name].relative_to(root))],
                       "project_import_source_hashes": inputs[name], "artifact_sha256": arts,
                       "reused": bool(hit), "axiom_audit": None}
                audit_hit = None
                if name in audits and current_audit_run:
                    try:
                        audit_hit = lake_audit_candidate(root, current_audit_run, name, source, inputs[name],
                            ident, "corrected_rerun", out / "lake-audit-evidence/corrected-rerun", current_digests)
                    except (RuntimeError, OSError, KeyError, ValueError) as error:
                        row["current_lake_audit_not_reusable"] = str(error)
                    if audit_hit is None and name in prior_audits and lake_audit_still_matches(prior_audits[name]):
                        audit_hit = prior_audits[name]
                    if audit_hit is not None:
                        row.update(audit_hit)
                        row["reused"] = audit_hit["evidence"]["origin"] == "prior_run"
                        print("Audited from " + audit_hit["evidence"]["origin"] + ": " + name, flush=True)
                if audit_hit is not None:
                    pass
                elif hit:
                    row["evidence"] = hit
                    print("Reused " + name, flush=True)
                elif not args.proof_only and name not in audits:
                    require(arts, "Lake succeeded but required proof artifacts are missing: " + name)
                    row["evidence"] = {"kind": "actual_lake_target", **result["literal_lake_build"]}
                    print("Lake checked " + name, flush=True)
                else:
                    relative = str(files[name].relative_to(root))
                    cmd = [sys.executable, str(runner), relative, "--slot", "1", "--cached-env"]
                    if not args.no_import_cache:
                        cmd.append("--import-cache")
                    transcript = out / (name + ".runner.log")
                    rp = root / "verification/focused-runs/receipts" / (name + ".json")
                    before = sha(rp) if rp.exists() else None
                    result["active"] = name
                    persist()
                    print("Checking " + name, flush=True)
                    with transcript.open("w") as stream:
                        child = subprocess.Popen(cmd, stdout=stream, stderr=subprocess.STDOUT)
                        rc = child.wait()
                    child = None
                    require(rc == 0, f"Guarded runner failed/refused {name}; see {transcript}")
                    require(rp.is_file() and sha(rp) != before, f"No new successful receipt for {name}")
                    receipt = read(rp)
                    arts = artifact_hashes(root, name, source)
                    require(focused_match(root, name, receipt, inputs[name], arts, ident["env_capture_sha256"]),
                            f"Fresh receipt does not match frozen inputs/artifacts: {name}")
                    log = root / receipt["log"]
                    row.update(artifact_sha256=arts, evidence={"receipt": str(rp), "receipt_sha256": sha(rp),
                               "log": str(log), "log_sha256": sha(log), "kind": "fresh_focused",
                               "runner_transcript": str(transcript)})
                    if name in audits:
                        row["axiom_audit"] = check_axioms(source, log.read_text())
                        require(row["axiom_audit"]["passed"], f"Axiom audit failed: {name}")
                row["validated_at_utc"] = now()
                result["modules"].append(row)
                result["active"] = None
                persist()
            unchanged()
            require(identity(root) == ident, "Pinned dependency/compiler identity changed")
            require(all(sha(Path(p)) == v for p, v in controls.items()), "Runner or gates changed")
            for previous in result.get("prior_lake_runs", []):
                require(all(sha(Path(p)) == h for p, h in previous["preserved_files"].items()),
                        "Preserved prior-run evidence changed")
            for row in result["modules"]:
                require(artifact_hashes(root, row["module"], files[row["module"]].read_text())
                        == row["artifact_sha256"], "An accepted artifact was overwritten")
                ev = row["evidence"]
                require(("receipt" not in ev or sha(Path(ev["receipt"])) == ev["receipt_sha256"])
                        and sha(Path(ev["log"])) == ev["log_sha256"], "Receipt/log changed")
                if ev["kind"] == "lake_audit":
                    require(lake_audit_still_matches(row), "Lake audit evidence/artifacts changed")
            scan = check_source(root)
            dump(out / "SOURCE_SCAN_FINAL.json", scan)
            require(scan["passed"], "Final source scan failed")
            unchanged()
            dump(out / "SOURCE_HASHES_FINAL.json", frozen)
            artifact_snapshot = {str(p.relative_to(root)): sha(p)
                                 for directory in (root / ".lake/build/lib/lean/RequestProject",
                                                   root / ".lake/build/ir/RequestProject")
                                 for p in sorted(directory.rglob("*")) if p.is_file()}
            dump(out / "ARTIFACT_HASHES_FINAL.json", artifact_snapshot)
            result.update(passed=True, completed_at_utc=now(),
                          reused_count=sum(row["reused"] for row in result["modules"]),
                          fresh_focused_count=sum(row["evidence"]["kind"] == "fresh_focused" for row in result["modules"]),
                          prior_run_lake_audit_count=sum(row["evidence"].get("origin") == "prior_run" for row in result["modules"]),
                          corrected_run_lake_audit_count=sum(row["evidence"].get("origin") == "corrected_rerun" for row in result["modules"]),
                          lake_evidence_count=sum(row["evidence"]["kind"] == "actual_lake_target" for row in result["modules"]))
        except (Exception, KeyboardInterrupt) as error:
            result["error"] = f"{type(error).__name__}: {error}"
            print(result["error"], file=sys.stderr, flush=True)
        finally:
            if child is not None and child.poll() is None:
                if child_group:
                    os.killpg(child.pid, signal.SIGTERM)
                else:
                    child.terminate()
                child.wait()
            result["terminal"] = True
            result["active"] = None
            persist()
        print(json.dumps({"passed": result["passed"], "literal_lake_build": result["literal_lake_build"], "evidence": str(out)}))
        return 0 if result["passed"] else 1


if __name__ == "__main__":
    if sys.argv[1:2] == ["--guard-lean"]:
        guarded_lean(sys.argv[2:])
    else:
        sys.exit(main())
