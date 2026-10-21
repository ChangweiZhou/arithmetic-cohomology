"use strict";
const $ = id => document.getElementById(id);
let latest = null, paused = false, fetching = false, lastRead = null, failed = false;
let signature = "";
const states = {running:"Running", completed:"Draft batch ready", queued:"Queued", needs_input:"Needs input", unknown:"Unknown"};
function reportLagsAssignment(worker) {
  const r = worker.runtime || {};
  return worker.state !== "running" && r.runtime_state === "running" &&
    Boolean(r.current_assignment) && Number.isFinite(Date.parse(r.checked_at)) &&
    Date.now() - Date.parse(r.checked_at) <= 360000;
}
function displayedState(worker) {
  return reportLagsAssignment(worker) ? "running" : worker.state;
}
function age(value) {
  if (!value || !Number.isFinite(Date.parse(value))) return "not reported";
  const seconds = Math.max(0, Math.floor((Date.now() - Date.parse(value)) / 1000));
  if (seconds < 60) return seconds + "s ago";
  if (seconds < 3600) return Math.floor(seconds / 60) + "m ago";
  if (seconds < 86400) return Math.floor(seconds / 3600) + "h ago";
  return Math.floor(seconds / 86400) + "d ago";
}
function node(tag, text, className) {
  const n = document.createElement(tag); n.textContent = text;
  if (className) n.className = className;
  return n;
}
function render(data) {
  const next = JSON.stringify([data.workers, data.gates, data.evidence, data.compiler]);
  if (next === signature) { tick(); return; }
  signature = next;
  const opened = new Set([...document.querySelectorAll("article.worker details[open]")].map(n => n.closest("article").dataset.id));
  $("workers").replaceChildren();
  for (const worker of data.workers) {
    const card = $("worker-template").content.firstElementChild.cloneNode(true);
    card.dataset.id = worker.id;
    card.querySelector(".worker-number").textContent = "WORKER " + String(worker.number).padStart(2,"0");
    const badge = card.querySelector(".worker-state");
    const reportLags = reportLagsAssignment(worker);
    badge.className = "worker-state badge " + displayedState(worker);
    badge.textContent = reportLags ? "Running · report pending" : states[worker.state] || "Unknown";
    const runtime = worker.runtime || {};
    if (runtime.runtime_state === "errored") {
      badge.textContent = "Failed"; badge.className = "worker-state badge error";
    } else if (runtime.runtime_state === "retrying") {
      badge.textContent = "Restarting";
    }
    card.querySelector("h3").textContent = worker.title;
    card.querySelector(".phase").textContent = reportLags
      ? "Resumed assignment: " + runtime.current_assignment : worker.phase;
    card.querySelector(".summary").textContent = reportLags
      ? "Previous component report: " + worker.summary : worker.summary;
    card.querySelector(".remaining p").textContent = worker.remaining;
    card.querySelector(".runtime-note").textContent = runtime.runtime_state
      ? "Activity: " + runtime.runtime_state.replaceAll("_", " ") + " · observed " + age(runtime.checked_at) +
        (runtime.reason ? " · " + runtime.reason : "")
      : "No actual runtime observation available.";
    const audit = card.querySelector(".audit");
    if (worker.audit) {
      const a = worker.audit;
      audit.append(node("strong", a.declarations + " named audit entries"));
      audit.append(document.createTextNode(" · " + (a.recorded_pass ? "audit pass recorded" : "audit result needs review")));
      audit.append(node("div", a.sources_match === true ? "Current source hashes match the audit record." : a.sources_match === false ? "Sources changed since this audit; recheck required." : "Source binding has not been automatically confirmed."));
      if (a.sources_match === false) audit.classList.add("error");
      audit.append(node("div", a.scope, "muted"));
    } else {
      audit.textContent = "No completed declaration audit recorded yet. Working files do not imply verification.";
    }
    if (worker.status_read_error) card.querySelector(".evidence-note").textContent = "The status file is being updated or could not be parsed; showing the coordinator snapshot.";
    card.querySelector(".file-count").textContent = "(" + worker.artifacts.length + ")";
    card.querySelector("details").open = opened.has(worker.id);
    const files = card.querySelector(".files");
    for (const file of worker.artifacts) {
      const li = document.createElement("li");
      const a = node("a", file.name);
      a.href = "/artifact/" + encodeURIComponent(worker.artifact_id || worker.id) + "/" + encodeURIComponent(file.name);
      a.target = "_blank"; a.rel = "noopener";
      li.append(a, node("small", age(file.modified_at)));
      files.append(li);
    }
    $("workers").append(card);
  }
  $("running-count").textContent = data.compiler && Number.isInteger(data.compiler.active_count) ? data.compiler.active_count : data.workers.filter(w => displayedState(w) === "running").length;
  $("completed-count").textContent = data.workers.filter(w => displayedState(w) === "completed").length + "/4";
  $("audit-count").textContent = data.evidence ? data.evidence.printed_axiom_audits : data.workers.reduce((sum,w) => sum + (w.audit ? w.audit.declarations : 0), 0);
  $("proof-note").textContent = data.proof_note;
  if (data.gates) {
    $("path").replaceChildren(...data.gates.map(g => {
      const li = node("li", ""); li.dataset.state = "open";
      li.append(node("span", "GATE " + g.id + " · " + g.state), node("strong", g.title), node("small", g.detail));
      return li;
    }));
  }
  if (data.evidence) {
    $("checked-components").replaceChildren(...data.evidence.components.map(c => {
      const n = node("div", "", "checked-item");
      n.append(node("strong", c.module), node("span", c.printed_axiom_audits + " named audit entries · " + age(c.finished_at)));
      return n;
    }));
    $("evidence-scope").textContent = data.evidence.scope + " Other recorded failures or stale checks remain; this is not a whole-project pass.";
  }
  tick();
}
function tick() {
  if (latest) {
    const health = latest.health || {};
    const overdue = health.enabled && (!health.checked_at ||
      !Number.isFinite(Date.parse(health.checked_at)) ||
      Date.now() - Date.parse(health.checked_at) > 360000);
    if (health.mode === "worker_progress_and_live_compilers") {
      $("worker-health").textContent = "Live compiler processes checked each refresh. Proof workers publish their own progress on transitions; each card shows the report age. An overdue report is unconfirmed, not an idle or healthy worker claim.";
      $("worker-health").classList.remove("old");
    } else if (health.mode === "explicit_runtime_snapshot") {
      $("worker-health").textContent = "Collaboration runtime observed " + age(health.checked_at) +
        ". Compiler process is checked on each page refresh. Agent observations are snapshots, not an automatic recovery service.";
      $("worker-health").classList.toggle("old", !health.checked_at || Date.now() - Date.parse(health.checked_at) > 600000);
    } else {
    $("worker-health").textContent = !health.enabled ? "Automatic worker recovery is not enabled."
      : overdue ? "Worker health check overdue · live runtime is unconfirmed"
      : "Automatic health checks every 2 minutes · checked " + age(health.checked_at) +
        " · at most 2 retries per failure";
    $("worker-health").classList.toggle("old", overdue);
    }
    for (const worker of latest.workers) {
      const card = document.querySelector('[data-id="' + worker.id + '"]');
      if (!card) continue;
      const ageNode = card.querySelector(".update-age");
      const stale = !worker.updated_at || !Number.isFinite(Date.parse(worker.updated_at)) || Date.now() - Date.parse(worker.updated_at) > latest.stale_after_seconds * 1000;
      ageNode.textContent = (stale ? "Stale report · " : "") + worker.status_source + ": " + age(worker.updated_at);
      ageNode.classList.toggle("old", stale);
      card.querySelector(".artifact-age").textContent = "Latest file activity: " + age(worker.last_artifact_at);
    }
  }
  const connection = $("connection");
  connection.textContent = paused ? "Paused" : failed ? "Disconnected" : lastRead ? "Live file feed" : "Connecting";
  connection.className = "badge " + (paused ? "neutral" : failed ? "error" : lastRead ? "connected" : "neutral");
  $("connection-time").textContent = lastRead ? "Last successful read " + age(lastRead) : "Waiting for the local server";
  $("last-read").textContent = lastRead ? "Server read: " + new Date(lastRead).toLocaleString() : "No successful read yet";
}
async function refresh() {
  if (fetching) return;
  fetching = true;
  try {
    const response = await fetch("/api/status", {cache:"no-store", signal:AbortSignal.timeout(6000)});
    if (!response.ok) throw new Error("HTTP " + response.status);
    const data = await response.json();
    latest = data; lastRead = data.observed_at; failed = false; render(data);
  } catch (_) { failed = true; tick(); }
  finally { fetching = false; }
}
$("pause").addEventListener("click", () => {
  paused = !paused;
  $("pause").textContent = paused ? "Resume" : "Pause";
  $("pause").setAttribute("aria-pressed", String(paused));
  $("refresh-label").textContent = paused ? "Automatic refresh paused" : "Refreshes every 2 seconds";
  if (!paused) refresh();
  tick();
});
$("refresh").addEventListener("click", refresh);
setInterval(() => { if (!paused) refresh(); }, 2000);
setInterval(tick, 1000);
refresh();
