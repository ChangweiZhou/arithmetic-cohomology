#!/usr/bin/env python3
"""One-file, persistent Lean 4.32 LSP diagnostic loop; NOT a build certificate.

Run after the existing checker has produced all required import artifacts:
    python3 warm_check.py LocalAllLogFinitePostLink --expected-audit-count 5
Then send JSON lines on stdin: {"command":"reload"}, {"command":"status"},
or {"command":"quit"}. Plain reload/status/quit and {"reload":true} also work.
reload reads the SAME saved source file; {"command":"reload","force":true}
also resubmits unchanged text. No other document is ever opened.

Source-checked protocol assumptions (installed Lean 4.32):
* Lean/Language/Lean.lean reuses the import/command snapshots after didChange;
  full-text changes are sufficient because it computes firstDiffPos itself.
* Lean/Data/Lsp/Extra.lean defines dependencyBuildMode="never" and the request
  textDocument/waitForDiagnostics {uri,version}. The latter waits for the
  reporter AND all command snapshots (FileWorker/RequestHandling.lean).
* FileWorker/SetupFile.lean returns noLakefile when LAKE is an absent path.
  We use a private temporary cwd outside the project and an absent LAKE path,
  plus dependencyBuildMode=never, to prevent ANY automatic dependency build.
  LEAN_PATH (.worker-build first) is resolved exactly as in check.py;
  LEAN_SRC_PATH explicitly includes the worker and package source directories.
* #print axioms emits logInfo diagnostics. All severities must be retained;
  empty diagnostics/progress alone never mean that elaboration is complete.

Dependencies and import headers are frozen for a session. Known transitive
artifact metadata is checked on every reload; changed artifacts, toolchain,
manifest, header, or concurrent source edits require a new session. This is
a diagnostic guard, not the hash-bound import certification done by check.py.
No .olean is written. Always finish with the existing CLI checker/audit.

--self-test runs only in-memory protocol fixtures; it starts NO subprocess.
Only Python's standard library is required.
"""

from pathlib import Path
import argparse
import hashlib
import io
import json
import os
import queue
import re
import subprocess
import sys
import tempfile
import threading
import time
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SFR = HERE.parent
OUT = SFR / '.worker-build'
DIRS = [SFR / 'workers' / d for d in
        ('shifts-she', 'hull-quotient', 'descent-ipl', 'volume-comparison')] + [SFR]
OPTIONS = ['-DElab.async=false', '-Dwarn.sorry=true', '-DmaxErrors=12']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOM_PRINT = re.compile(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def emit(payload):
    print(json.dumps(payload, ensure_ascii=False), flush=True)


def atomic_json(path, payload):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + '\n')
    tmp.replace(path)


def frame(message):
    body = json.dumps(message, ensure_ascii=False).encode()
    return b'Content-Length: ' + str(len(body)).encode() + b'\r\n\r\n' + body


def read_message(stream):
    headers = {}
    while True:
        line = stream.readline()
        if not line:
            raise EOFError('Lean server output closed')
        if line in (b'\r\n', b'\n'):
            break
        key, value = line.decode('ascii').split(':', 1)
        headers[key.lower()] = value.strip()
    size = int(headers['content-length'])
    body = bytearray()
    while len(body) < size:
        part = stream.read(size - len(body))
        if not part:
            raise EOFError('Truncated Lean JSON-RPC message')
        body.extend(part)
    return json.loads(body)


def code_only(text):
    # This diagnostic import lexer is not Lean parsing or proof validation.
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        c, pair = text[i], text[i:i+2]
        if depth:
            if pair == '/-':
                depth += 1; out.extend('  '); i += 2; continue
            if pair == '-/':
                depth -= 1; out.extend('  '); i += 2; continue
            out.append('\n' if c == '\n' else ' ')
        elif string:
            if c == '\\' and i + 1 < len(text):
                out.extend('  '); i += 2; continue
            if c == '"':
                string = False
            out.append('\n' if c == '\n' else ' ')
        elif pair == '/-':
            depth = 1; out.extend('  '); i += 2; continue
        elif pair == '--':
            end = text.find('\n', i)
            if end < 0:
                out.extend(' ' * (len(text) - i)); break
            out.extend(' ' * (end - i)); i = end; continue
        elif c == '"':
            string = True; out.append(' ')
        else:
            out.append(c)
        i += 1
    return ''.join(out)


def import_header(text):
    names, flags = [], []
    for line in code_only(text).splitlines():
        match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)$', line)
        if match:
            names.extend(match.group(1).split())
        elif line.strip() in ('prelude', 'module'):
            flags.append(line.strip())
    return {'imports': names, 'flags': flags}


def fingerprint(path):
    st = path.stat()
    return [st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns]


def analyze(diagnostics, expected_count=None):
    problems, audits, axioms = [], [], set()
    for d in diagnostics:
        message = d.get('message', '')
        if d.get('severity') == 1:
            problems.append('Lean error: ' + message)
        if re.search(r'\b(?:sorry|sorryAx|admit)\b', message):
            problems.append('Sorry/admit diagnostic: ' + message)
        for m in AXIOM_PRINT.finditer(message):
            used = set(filter(None, re.split(r'[,\s]+', m.group(2) or '')))
            axioms.update(used)
            audits.append({'declaration': m.group(1), 'axioms': sorted(used)})
    unexpected = axioms - ALLOWED_AXIOMS
    if unexpected:
        problems.append('Unexpected axioms: ' + ', '.join(sorted(unexpected)))
    if expected_count is not None and len(audits) != expected_count:
        problems.append(f'Expected {expected_count} axiom prints; received {len(audits)}')
    return {'diagnostic_pass': not problems, 'problems': problems,
            'audit_count': len(audits), 'audits': audits, 'axioms': sorted(axioms)}


def merge_diagnostics(previous, params):
    return (previous if params.get('isIncremental', False) else []) + params['diagnostics']


def resolve_source(value):
    path = Path(value)
    if path.is_file():
        return path.resolve()
    rel = Path(*value.split('.')).with_suffix('.lean')
    found = [d / rel for d in DIRS if (d / rel).is_file()]
    if len(found) != 1:
        raise ValueError(f'Expected one worker source for {value}; found {len(found)}')
    return found[0].resolve()


def resolve_environment(args):
    def lake_env(*command, optional=False):
        r = subprocess.run(['lake', 'env', *command], cwd=ROOT,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode and not optional:
            raise RuntimeError(r.stderr.strip() or 'Could not resolve Lake environment')
        return r.stdout.strip() if r.returncode == 0 else ''
    lean = Path(args.lean or lake_env('which', 'lean')).resolve()
    base_path = args.library_path or lake_env('printenv', 'LEAN_PATH')
    libs = [Path(p).resolve() for p in base_path.split(os.pathsep) if p]
    libs = list(dict.fromkeys([OUT.resolve(), *libs]))
    lake_sources = (os.environ.get('LEAN_SRC_PATH', '') if args.lean and args.library_path
                    else lake_env('printenv', 'LEAN_SRC_PATH', optional=True))
    sources = [*DIRS, ROOT]
    sources.extend(Path(p) for p in lake_sources.split(os.pathsep) if p)
    for p in libs:
        raw = str(p)
        if '/.lake/build/lib/lean' in raw:
            sources.append(Path(raw.split('/.lake/build/lib/lean')[0]))
    sources.append(lean.parent.parent / 'src' / 'lean')
    sources = list(dict.fromkeys(p.resolve() for p in sources if p.is_dir()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
               LEAN_SRC_PATH=os.pathsep.join(map(str, sources)), LEAN_NUM_THREADS='1')
    return lean, env, libs, sources


def dependency_artifacts(header, libraries, sources):
    """Metadata guard for the source-resolvable import closure, not certification."""
    todo = list(header['imports'])
    if 'prelude' not in header['flags']:
        todo.append('Init')
    seen, artifacts, unresolved_sources = set(), {}, []
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = Path(*module.split('.'))
        artifact = next((p / rel.with_suffix('.olean') for p in libraries
                         if (p / rel.with_suffix('.olean')).is_file()), None)
        if artifact is None:
            raise RuntimeError(f'Missing import artifact {module}; run the existing checker first')
        artifacts[str(artifact)] = fingerprint(artifact)
        source = next((p / rel.with_suffix('.lean') for p in sources
                       if (p / rel.with_suffix('.lean')).is_file()), None)
        if source is None:
            unresolved_sources.append(module)
        else:
            subheader = import_header(source.read_text())
            todo.extend(subheader['imports'])
    return artifacts, sorted(unresolved_sources)


class WarmChecker:
    def __init__(self, args):
        self.args, self.source = args, resolve_source(args.source)
        self.uri = self.source.as_uri()
        self.lean, self.env, self.libraries, self.sources = resolve_environment(args)
        self.env['LEAN_PATH'] = os.pathsep.join(map(str, self.libraries))
        # Core artifacts can be implicitly found by Lean; include their explicit
        # directory for the metadata guard as well.
        core = self.lean.parent.parent / 'lib' / 'lean'
        if core not in self.libraries:
            self.libraries.append(core)
        self.header = import_header(self.source.read_text())
        self.artifacts, unresolved = dependency_artifacts(self.header, self.libraries, self.sources)
        self.context = {str(p): sha(p.read_bytes()) for p in
                        (ROOT / 'lean-toolchain', ROOT / 'lake-manifest.json')}
        self.version, self.last_sha, self.last_result = 0, None, None
        self.pending, self.documents, self.lock, self.write_lock = {}, {}, threading.Lock(), threading.Lock()
        self.request_id, self.proc, self.reader_error = 0, None, None
        self.tempdir, self.stderr_handle = None, None
        stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
        self.logdir = Path(args.log_dir or HERE / 'warm-logs') / f'{stamp}-{os.getpid()}'
        self.logdir.mkdir(parents=True)
        self.session = {'scope': 'LSP diagnostics only; NOT a final CLI certificate',
                        'created_at': now(), 'source': str(self.source), 'lean': str(self.lean),
                        'lean_sha256': sha(self.lean.read_bytes()), 'context': self.context,
                        'options': OPTIONS, 'LEAN_PATH': self.env['LEAN_PATH'],
                        'LEAN_SRC_PATH': self.env['LEAN_SRC_PATH'],
                        'dependency_artifacts': self.artifacts,
                        'imports_without_source': unresolved}
        atomic_json(self.logdir / 'session.json', self.session)

    def send(self, payload):
        with self.write_lock:
            self.proc.stdin.write(frame({'jsonrpc': '2.0', **payload}))
            self.proc.stdin.flush()

    def request(self, method, params, timeout=None):
        with self.lock:
            self.request_id += 1
            ident, answer = self.request_id, queue.Queue()
            self.pending[ident] = answer
        try:
            self.send({'id': ident, 'method': method, 'params': params})
            result = answer.get(timeout=self.args.timeout if timeout is None else timeout)
            if isinstance(result, Exception):
                raise result
            if 'error' in result:
                raise RuntimeError(str(result['error']))
            return result.get('result')
        except queue.Empty:
            raise TimeoutError(f'Timed out waiting for {method}') from None
        finally:
            with self.lock:
                self.pending.pop(ident, None)

    def receive(self):
        try:
            while True:
                msg = read_message(self.proc.stdout)
                if 'id' in msg and 'method' not in msg:
                    with self.lock:
                        waiter = self.pending.get(msg['id'])
                    if waiter:
                        waiter.put(msg)
                elif 'id' in msg:
                    self.send({'id': msg['id'], 'result':
                               [] if msg['method'] == 'workspace/configuration' else None})
                elif msg.get('method') == 'textDocument/publishDiagnostics':
                    params = msg['params']
                    if params.get('uri') != self.uri:
                        continue
                    with self.lock:
                        version = params.get('version')
                        doc = self.documents.get(version)
                        if doc is not None:
                            doc['notifications'].append(params)
                            doc['diagnostics'] = merge_diagnostics(doc['diagnostics'], params)
                        elif version is None and self.version in self.documents:
                            self.documents[self.version]['unversioned'].append(params)
        except Exception as exc:
            with self.lock:
                self.reader_error = repr(exc)
                pending = list(self.pending.values())
            for waiter in pending:
                waiter.put(RuntimeError(self.reader_error))

    def start(self):
        self.tempdir = tempfile.TemporaryDirectory(prefix='iut-warm-', dir='/private/tmp')
        self.env['LAKE'] = str(Path(self.tempdir.name) / 'lake-setup-disabled')
        self.stderr_handle = (self.logdir / 'server.stderr').open('wb')
        started = time.monotonic()
        self.proc = subprocess.Popen([str(self.lean), '--server', *OPTIONS],
                                     cwd=self.tempdir.name, env=self.env,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=self.stderr_handle)
        threading.Thread(target=self.receive, daemon=True).start()
        self.request('initialize', {'processId': os.getpid(), 'rootUri': ROOT.as_uri(),
                                   'capabilities': {},
                                   'initializationOptions': {'hasWidgets': False}})
        self.send({'method': 'initialized', 'params': {}})
        self.session['server_initialize_seconds'] = round(time.monotonic() - started, 3)
        self.session['server_pid'] = self.proc.pid
        atomic_json(self.logdir / 'session.json', self.session)
        emit({'event': 'server_started', 'source': str(self.source),
              'log_dir': str(self.logdir),
              'seconds': self.session['server_initialize_seconds'],
              'scope': self.session['scope']})
        self.reload()

    def changed_dependencies(self):
        changed = []
        for filename, original in self.artifacts.items():
            path = Path(filename)
            if not path.exists() or fingerprint(path) != original:
                changed.append(filename)
        for filename, original in self.context.items():
            path = Path(filename)
            if not path.exists() or sha(path.read_bytes()) != original:
                changed.append(filename)
        return changed

    def reload(self, force=False):
        data = self.source.read_bytes()
        text, digest = data.decode(), sha(data)
        if import_header(text) != self.header:
            raise RuntimeError('Import header changed: quit and start a new session')
        changed = self.changed_dependencies()
        if changed:
            raise RuntimeError('Dependencies changed: restart after final checker rebuild: ' +
                               ', '.join(changed[:6]))
        if digest == self.last_sha and not force:
            emit({'event': 'unchanged', 'version': self.version, 'source_sha256': digest})
            return
        self.version += 1
        version, started = self.version, time.monotonic()
        with self.lock:
            self.documents[version] = {'notifications': [], 'diagnostics': [], 'unversioned': []}
        if version == 1:
            self.send({'method': 'textDocument/didOpen', 'params': {
                'textDocument': {'uri': self.uri, 'languageId': 'lean4',
                                 'version': version, 'text': text},
                'dependencyBuildMode': 'never'}})
        else:
            self.send({'method': 'textDocument/didChange', 'params': {
                'textDocument': {'uri': self.uri, 'version': version},
                'contentChanges': [{'text': text}]}})
        emit({'event': 'submitted', 'version': version,
              'kind': 'startup' if version == 1 else 'warm'})
        error = None
        try:
            self.request('textDocument/waitForDiagnostics', {'uri': self.uri, 'version': version})
        except Exception as exc:
            error = str(exc)
        with self.lock:
            doc = dict(self.documents[version])
        result = analyze(doc['diagnostics'], self.args.expected_audit_count)
        if error:
            result['problems'].append(error)
        if doc['unversioned']:
            result['problems'].append('Unversioned diagnostics received; cannot bind them to this check')
        if sha(self.source.read_bytes()) != digest:
            result['problems'].append('Source changed while diagnostics were being computed')
        if self.changed_dependencies():
            result['problems'].append('Dependency context changed during this check; restart required')
        result['diagnostic_pass'] = not result['problems']
        record = {'scope': self.session['scope'], 'version': version,
                  'kind': 'startup' if version == 1 else 'warm',
                  'source_sha256': digest, 'completed_at': now(),
                  'seconds': round(time.monotonic() - started, 3),
                  'wait_for_diagnostics_completed': error is None, **doc, **result}
        json_path = self.logdir / f'v{version:04d}.json'
        atomic_json(json_path, record)
        lines = [record['scope'], f'version={version} kind={record["kind"]} '
                 f'seconds={record["seconds"]} source_sha256={digest}']
        for d in doc['diagnostics']:
            pos = d.get('range', {}).get('start', {})
            lines.append(f'{pos.get("line", -1)+1}:{pos.get("character", -1)+1} '
                         f'severity={d.get("severity")}\n{d.get("message", "")}')
        lines.extend('REJECTED: ' + p for p in record['problems'])
        json_path.with_suffix('.log').write_text('\n\n'.join(lines) + '\n')
        self.last_sha, self.last_result = digest, record
        emit({'event': 'checked', 'version': version, 'kind': record['kind'],
              'seconds': record['seconds'], 'diagnostic_pass': record['diagnostic_pass'],
              'audit_count': record['audit_count'], 'problems': record['problems'],
              'log': str(json_path), 'final_cli_certificate': False})

    def status(self):
        emit({'event': 'status', 'version': self.version,
              'server_running': self.proc is not None and self.proc.poll() is None,
              'reader_error': self.reader_error,
              'last_diagnostic_pass': None if self.last_result is None else
              self.last_result['diagnostic_pass'],
              'log_dir': str(self.logdir), 'final_cli_certificate': False})

    def close(self):
        if self.proc is not None and self.proc.poll() is None:
            try:
                self.request('shutdown', None, timeout=5)
                self.send({'method': 'exit', 'params': None})
                self.proc.wait(timeout=5)
            except Exception:
                self.proc.terminate()
                try:
                    self.proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self.proc.kill(); self.proc.wait()
        if self.stderr_handle:
            self.stderr_handle.close()
        if self.tempdir:
            self.tempdir.cleanup()


def self_test():
    # Pure fixtures: deliberately no constructor/environment/Popen calls.
    message = {'jsonrpc': '2.0', 'method': 'test', 'params': {'unicode': 'ℚ'}}
    assert read_message(io.BytesIO(frame(message))) == message
    class ShortRead(io.BytesIO):
        def read(self, n=-1):
            return super().read(min(n, 3))
    assert read_message(ShortRead(frame(message))) == message
    good = [{'severity': 3, 'message': "'T.foo' depends on axioms: [propext,\n Classical.choice, Quot.sound]"},
            {'severity': 3, 'message': "'T.bar' does not depend on any axioms"}]
    assert analyze(good, 2)['diagnostic_pass']
    assert not analyze(good, 3)['diagnostic_pass']
    assert not analyze([{'severity': 1, 'message': 'error'}])['diagnostic_pass']
    assert not analyze([{'severity': 2, 'message': "declaration uses 'sorry'"}])['diagnostic_pass']
    assert not analyze([{'severity': 3, 'message': "'T.x' depends on axioms: [customAx]"}])['diagnostic_pass']
    assert not analyze([{'severity': 3, 'message': "'T.x' depends on axioms: [sorryAx]"}])['diagnostic_pass']
    assert merge_diagnostics(good, {'diagnostics': [], 'isIncremental': False}) == []
    assert merge_diagnostics(good, {'diagnostics': good[:1], 'isIncremental': True}) == good + good[:1]
    assert import_header('/- import Wrong /- nested -/ -/\nimport Right\n-- import Bad\ntheorem t := "import Bad"')['imports'] == ['Right']
    # Reader fixture: old/new document versions must not contaminate each
    # other, and the completion response must reach its request's waiter.
    fixture = WarmChecker.__new__(WarmChecker)
    fixture.uri, fixture.version = 'file:///fixture.lean', 2
    fixture.lock = threading.Lock()
    fixture.documents = {v: {'notifications': [], 'diagnostics': [], 'unversioned': []}
                         for v in (1, 2)}
    answer = queue.Queue()
    fixture.pending, fixture.reader_error = {99: answer}, None
    messages = [
        {'jsonrpc': '2.0', 'method': 'textDocument/publishDiagnostics',
         'params': {'uri': fixture.uri, 'version': 1, 'diagnostics': good}},
        {'jsonrpc': '2.0', 'method': 'textDocument/publishDiagnostics',
         'params': {'uri': fixture.uri, 'version': 2,
                    'diagnostics': [{'severity': 1, 'message': 'v2 error'}]}},
        {'jsonrpc': '2.0', 'method': 'textDocument/publishDiagnostics',
         'params': {'uri': fixture.uri, 'version': 0,
                    'diagnostics': [{'severity': 1, 'message': 'obsolete'}]}},
        {'jsonrpc': '2.0', 'id': 99, 'result': {}},
    ]
    class FakeProcess:
        stdout = io.BytesIO(b''.join(frame(m) for m in messages))
    fixture.proc = FakeProcess()
    fixture.receive()
    assert fixture.documents[1]['diagnostics'] == good
    assert fixture.documents[2]['diagnostics'] == [{'severity': 1, 'message': 'v2 error'}]
    assert answer.get_nowait() == messages[-1]
    emit({'event': 'self_test_passed', 'scope': 'Pure in-memory fixtures; no Lean/LSP subprocess started'})


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('source', nargs='?', help='Worker module name or saved .lean path')
    parser.add_argument('--expected-audit-count', type=int)
    parser.add_argument('--timeout', type=float, default=900, help='Per request timeout in seconds')
    parser.add_argument('--lean', help='Explicit installed Lean binary (otherwise resolve through lake env)')
    parser.add_argument('--library-path', help='Existing library LEAN_PATH (worker cache is prepended)')
    parser.add_argument('--log-dir', help='Parent directory for separate session/version logs')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test(); return 0
    if not args.source:
        parser.error('source is required unless --self-test is used')
    if args.expected_audit_count is not None and args.expected_audit_count < 0:
        parser.error('--expected-audit-count must be nonnegative')
    checker = None
    try:
        checker = WarmChecker(args)
        checker.start()
        for raw in sys.stdin:
            if not raw.strip():
                continue
            try:
                command = raw.strip()
                payload = json.loads(command) if command.startswith('{') else {'command': command}
                name = payload.get('command') or next((k for k in ('reload', 'status', 'quit')
                                                       if payload.get(k)), '')
                if name == 'quit':
                    break
                if name == 'reload':
                    checker.reload(force=bool(payload.get('force', False)))
                elif name == 'status':
                    checker.status()
                else:
                    raise ValueError('Supported commands: reload, status, quit')
            except Exception as exc:
                emit({'event': 'command_error', 'error': str(exc), 'final_cli_certificate': False})
        return 0
    except KeyboardInterrupt:
        return 130
    except Exception as exc:
        emit({'event': 'fatal', 'error': str(exc), 'final_cli_certificate': False})
        return 1
    finally:
        if checker:
            checker.close()


if __name__ == '__main__':
    raise SystemExit(main())
