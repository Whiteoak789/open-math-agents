#!/usr/bin/env python3
"""scripts/main_renew.py (the site's copy of main renewed over GitHub's REST API) and the job main_sync of batch-pr.yml.

A small repository made here (group commits of several parents, a rename, a file removed, one added again), GitHub's API
and the site played by a local server that answers from it. What is sent must be what tools/main_sync.py makes of the same
two commits from a clone; and nothing may be sent when an answer is not sure. No network. Run: python3 -I tests/test_main_renew.py
"""
import base64, http.server, json, os, re, subprocess, sys, tempfile, threading, time, urllib.parse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
T = tempfile.TemporaryDirectory(); W = T.name + "/w"
CLOCK = int(time.time()) - 86400
KEPT = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG")}


def git(*a, inp=None):
    env = {**KEPT, "GIT_COMMITTER_DATE": f"{CLOCK} +0200", "GIT_AUTHOR_DATE": f"{CLOCK} +0200", "GIT_CONFIG_GLOBAL": "/dev/null"}
    return subprocess.run(["git", "-C", W, "-c", "user.name=t", "-c", "user.email=t@t", *a], input=inp, env=env, check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout


def commit(files, parents, clock=None):
    """A commit: PARENTS[0]'s tree with FILES {path: text | None | (mode, text)}."""
    global CLOCK
    CLOCK = clock or CLOCK + 60
    git("read-tree", parents[0] if parents else "--empty")
    for p, v in files.items():
        if v is None: git("update-index", "--force-remove", p); continue
        mode, text = v if isinstance(v, tuple) else ("100644", v)
        oid = git("hash-object", "-w", "--stdin", inp=text.encode()).decode().strip()
        git("update-index", "--add", "--cacheinfo", f"{mode},{oid},{p}")
    args = [x for p in parents for x in ("-p", p)]
    return git("commit-tree", git("write-tree").decode().strip(), *args, "-m", "c").decode().strip()


def group(base, *parts):
    """A group commit: BASE, then one parent for each part, all their files."""
    heads = [commit(f, [base]) for f in parts]
    return commit({k: v for f in parts for k, v in f.items()}, [base, *heads])


subprocess.run(["git", "init", "-q", W], check=True, env=KEPT)
L = "import Mathlib\n/-- a comment -/\ntheorem t : 1 + 1 = 2 := by\n  norm_num\n"
C0 = commit({"README.md": "x\n", "tools/lint.py": "1\n", "content/open_review.json": '{"flagged": {"bad-1": 1}}\n', "content/proposals/a.json": "{}\n",
             "statements/a.lean": L, "proofs/a.lean": L + "-- long\n" * 9, "proofs/old.lean": L, "statements/back.lean": L, "proofs/same.lean": L}, [])
R = commit({"statements/back.lean": None}, [C0])
c1 = group(R, {"statements/b.lean": L + "-- b\n"}, {"proofs/b.lean": L + "theorem é : True := trivial\n"}, {"reductions/b.lean": L, "lib/x.ts": "1\n"})
c2 = commit({"proofs/a.lean": L + "-- shorter\n"}, [c1, commit({"proofs/a.lean": L + "-- shorter\n"}, [R])])
c3 = commit({"proofs/old.lean": None, "proofs/new-name.lean": L}, [c2])           # (GitHub: renamed)
c4 = commit({"statements/back.lean": L + "-- again\n", "statements/gone.lean": "-- g\n"}, [c3])
c5 = commit({"statements/gone.lean": None, "proofs/sub/x.lean": L, "proofs/x.txt": "no\n", ".github/land-audit-stop": ""}, [c4])
TIP = commit({"statements/b.lean": None}, [c5]); TIP = commit({"statements/b.lean": L + "-- b2\n"}, [TIP])
LINK = commit({"proofs/link.lean": ("120000", "../statements/a.lean")}, [TIP])
SUB = commit({"proofs/sm.lean": "x"}, [TIP])
SIDE = commit({"proofs/side.lean": L}, [R])                                       # (not on main)
STATE, SENT, BREAK, MAIN = {}, [], {}, [TIP]


def files_of(c):
    out = []
    raw = git("diff-tree", "-r", "-M", "-z", "--no-commit-id", c + "^1", c).decode().split("\0")
    while len(raw) > 1:
        st = raw.pop(0).split()
        old = raw.pop(0); new = raw.pop(0) if st[4][0] in "RC" else old
        patch = git("diff", "-M", c + "^1", c, "--", *{old, new}).decode()
        patch = patch[patch.index("@@"):].rstrip("\n") if "@@" in patch else None
        a = sum(x.startswith("+") for x in (patch or "").split("\n")); d = sum(x.startswith("-") for x in (patch or "").split("\n"))
        f = {"filename": new, "sha": st[2] if st[4][0] == "D" else st[3], "additions": a, "deletions": d, "changes": a + d,
             "status": {"A": "added", "M": "modified", "D": "removed", "R": "renamed", "T": "changed"}[st[4][0]]}
        if patch: f["patch"] = patch
        if st[4][0] == "R": f["previous_filename"] = old
        out.append(f)
    return out


class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass

    def say(self, code, body):
        b = body if isinstance(body, bytes) else json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)

    def do_GET(self):
        u = urllib.parse.urlsplit(self.path); q = dict(urllib.parse.parse_qsl(u.query)); p = urllib.parse.unquote(u.path)
        if p == "/token": assert q["audience"] == "lefttosolve.com"; return self.say(200, {"value": "tok"})
        for k, n in list(BREAK.items()):
            if k in self.path and n: BREAK[k] -= 1; return self.say(429, b"")
        try:
            if p.startswith("/raw/o/r/"):
                c, path = p[len("/raw/o/r/"):].split("/", 1); return self.say(200, git("cat-file", "blob", f"{c}:{path}"))
            p = p.removeprefix("/repos/o/r")
            if p == "/git/ref/heads/main": return self.say(200, {"object": {"sha": MAIN[0]}})
            if p == "/commits": return self.say(200, [{"sha": x} for x in git("log", "-1", "--format=%H", q["sha"], "--", q["path"]).decode().split()])
            if p.startswith("/commits/"):
                c = p[9:]; fs = files_of(c); at = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(git("log", "-1", "--format=%ct", c))))
                d = {"sha": c, "parents": [{"sha": x} for x in git("log", "-1", "--format=%P", c).decode().split()], "commit": {"committer": {"date": at}},
                     "stats": {"total": sum(f["changes"] for f in fs)}, "files": fs}
                if "cut" in BREAK: fs.pop()
                if "status" in BREAK: fs[0]["status"] = "other"
                if "module" in BREAK: fs[0].update(patch="@@ -0,0 +1 @@\n+Subproject commit " + "a" * 40)
                return self.say(200, d)
            if p.startswith("/git/trees/"):
                ls = [x.split(None, 3) for x in git("ls-tree", p[11:]).decode().splitlines()]
                return self.say(200, {"truncated": False, "tree": [{"mode": a, "type": b, "sha": c, "path": d} for a, b, c, d in ls]})
            if p.startswith("/git/blobs/"): return self.say(200, {"content": base64.encodebytes(git("cat-file", "blob", p[11:])).decode()})
            if p.startswith("/compare/"):
                a, b = p[9:].split("...")
                anc = lambda x, y: subprocess.run(["git", "-C", W, "merge-base", "--is-ancestor", x, y]).returncode == 0
                return self.say(200, {"status": "ahead" if anc(a, b) else "behind" if anc(b, a) else "diverged"})
        except subprocess.CalledProcessError: pass
        self.say(404, b"{}")

    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"]))); assert b.pop("oidc") == "tok"
        if b["action"] == "main_state": return self.say(200, {"ok": True, "state": dict(STATE)})
        SENT.append(b); res = "ok"
        if "moved" in BREAK: res = "base_mismatch"; del BREAK["moved"]
        elif "refused" in BREAK: return self.say(400, {"error": "bad"})
        else: assert b["base"] == STATE["commit"]; STATE.update(commit=b["commit"], observedAt=b["observedAt"])
        self.say(200, {"ok": True, "result": res})


srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H); threading.Thread(target=srv.serve_forever, daemon=True).start()
U = f"http://127.0.0.1:{srv.server_port}"
ENV = {**KEPT, "NO_PROXY": "*", "no_proxy": "*", "REPO": "o/r", "SITE": U, "MAIN_RENEW_API": U, "MAIN_RENEW_RAW": U + "/raw", "MAIN_RENEW_WAIT": "0.01",
       "ACTIONS_ID_TOKEN_REQUEST_URL": U + "/token?x=1", "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "t", "GH_TOKEN": "g"}
iso = lambda t: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def run(want, base=R, main=None, seen=3600, says="", **brk):
    STATE.clear(); STATE.update(commit=base, pending=None, observedAt=iso(time.time() - seen), unknownLens=[]); STATE.update(brk.pop("state", {}))
    SENT.clear(); BREAK.clear(); BREAK.update(brk); MAIN[0] = main or TIP
    p = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/main_renew.py")], env=ENV, text=True, capture_output=True)
    assert p.returncode == want and says in p.stdout and not p.stderr, (want, says, p.returncode, p.stdout, p.stderr)
    assert "tok" not in p.stdout.replace("token", "")
    return list(SENT)


# the same delta as tools/main_sync.py's from the clone: entries, lengths, removals, facts
def from_clone(a, b):
    d = tempfile.mkdtemp(dir=T.name)
    subprocess.run([sys.executable, "-I", str(ROOT / "tools/main_sync.py"), W, b, a, d, "plan0000", iso(time.time())], check=True, stdout=subprocess.DEVNULL)
    return [json.load(open(f)) for f in sorted(Path(d).glob("*.json"))]


def bare(b, at=False):
    b = json.loads(json.dumps(b)); [b.pop(k) for k in ("syncId", "observedAt")]
    for e in b["added"]: e["addedAt"] = None
    return b


got = run(0)
assert [bare(x) for x in got] == [bare(x) for x in from_clone(R, TIP)], (got, from_clone(R, TIP))
one = got[0]; rows = {e["path"]: e for e in one["added"]}
assert set(rows) == {"statements/b.lean", "statements/back.lean", "proofs/b.lean", "reductions/b.lean", "proofs/a.lean", "proofs/new-name.lean"}, set(rows)
assert one["removed"] == ["proofs/old.lean"] and one["facts"]["landStop"] is True and one["facts"]["flagged"] == ["bad-1"]
assert set(one["facts"]["catalogue"]) == {"content/proposals", "content/physics/problems"}
# first additions: the group commit's own time; one on main before, removed and added again: unknown, never a later time
when = lambda c: iso(int(git("log", "-1", "--format=%ct", c)))
assert rows["reductions/b.lean"]["addedAt"] == when(c1) and rows["statements/back.lean"]["addedAt"] is None, rows
assert rows["statements/b.lean"]["addedAt"] == when(c1) and rows["proofs/b.lean"]["addedAt"] is None
# observed a minute before the tip was asked, one call, re-read by the site's own pattern
assert 55 <= time.time() - time.mktime(time.strptime(one["observedAt"], "%Y-%m-%dT%H:%M:%SZ")) + time.timezone <= 120
assert re.match(r"^[A-Za-z0-9_-]{8,64}$", one["syncId"]) and (one["seq"], one["more"], one["reset"]) == (1, False, False)
# main has not moved: the empty confirmation, nothing else
got = run(0, base=TIP); assert len(got) == 1 and got[0]["base"] == got[0]["commit"] == TIP and not got[0]["added"] + got[0]["removed"] and "facts" not in got[0]
# a length the site does not know, its file still there: sent again with it; another blob: not
same = git("rev-parse", TIP + ":proofs/same.lean").decode().strip()
got = run(0, state={"unknownLens": [{"path": "proofs/same.lean", "blob": same}, {"path": "proofs/nowhere.lean", "blob": same}]})
e = [x for x in got[0]["added"] if x["path"] == "proofs/same.lean"]; assert len(e) == 1 and e[0]["normLen"] and not any("nowhere" in x["path"] for x in got[0]["added"])
# refusals of GitHub's that pass; the record moved meanwhile
run(0, **{"/commits/": 2, "/raw/": 3}); assert len(run(0, moved=1)) == 2
# nothing sent
for kw, says in (({"cut": 1}, "not all there"), ({"status": 1}, "a file other"), ({"module": 1}, "a submodule?"), ({"main": LINK}, "a link"), ({"/commits/": 99}, "HTTP 429"),
                 ({"base": SIDE}, "diverged"), ({"base": TIP, "main": c5}, "behind"), ({"state": {"commit": ""}}, "no index"),
                 ({"state": {"pending": TIP, "pendingAt": iso(time.time() - 1200)}}, "half-written"), ({"/git/ref": 99}, "HTTP 429")):
    assert run(1, says=says, **kw) == [], kw
# (an ancestor of main that is not on its first-parent chain)
PART = git("rev-parse", c1 + "^2").decode().strip(); assert run(1, base=PART) == []
assert run(0, state={"pending": TIP, "pendingAt": iso(time.time() - 60)}) == [] and run(0, seen=5) == [] and run(0, base=TIP, seen=5) == []
run(1, refused=1, says="the site")

# the workflow: one run at a time, alone with its lane, its rights; every other run starts it
import yaml
w = yaml.safe_load((ROOT / ".github/workflows/batch-pr.yml").read_text()); J = w["jobs"]; job, up = J["main_sync"], J["main_sync_up"]


def ev(expr, lane, failed=False, **v):
    e = expr.strip()[3:-2]
    for a, b in (("&&", " and "), ("||", " or "), ("!cancelled()", "True"), ("always()", "True"), ("failure()", "False"), ("cancelled()", "False"), ("!inputs.", "not inputs."), ("!(", "not (")): e = e.replace(a, b)
    def val(m):
        k = m[0]
        return repr({"github.repository": "lefttosolve2/open-math-agents", "github.ref": "refs/heads/main", "inputs.lane": lane, "vars.SITE_LANE_SPLIT": "1", "vars.RENTED_RUNNER_LABEL": "x",
                     "vars.SITE_ACCEPT_MIRROR": "1", "needs.main_sync.result": "failure" if failed else "skipped", **v}.get(k, ""))
    return bool(eval(re.sub(r"\b(?:github|inputs|vars|needs)\.[A-Za-z_.]+", val, e), {"format": lambda f, *a: f.format(*a)}))


on = [n for n, j in J.items() if ev(str(j.get("if", "${{ True }}")), "main-sync")]
assert on == ["main_sync"], on
assert w["concurrency"]["group"].startswith("${{ inputs.lane && format('batch-pr-{0}', inputs.lane)") and w["concurrency"]["cancel-in-progress"] is False
assert job["permissions"] == {"contents": "read", "id-token": "write", "actions": "write"} and up["permissions"] == {"actions": "write"}
for lane in ("", "site-3", "gate", "mirror"): assert not ev(job["if"], lane) and ev(up["if"], lane), lane
assert ev(up["if"], "main-sync", failed=True) and not ev(up["if"], "", **{"vars.MAIN_RENEW": "0"}) and not ev(job["if"], "main-sync", **{"vars.MAIN_RENEW": "0"})
assert not any(n in ("main_sync", "main_sync_up") for k, j in J.items() if k != "main_sync_up" for n in ([j["needs"]] if isinstance(j.get("needs"), str) else j.get("needs", [])))

# the job's loop, with a stand-in for gh, sleep, date and the pass: the alarm every 15 minutes, the next run after HOURS_S, asked for again until taken
B = Path(T.name, "bin"); B.mkdir(); (Path(T.name) / "now").write_text("1800000000")
def tool(name, text): (B / name).write_text("#!/usr/bin/env bash\n" + text); (B / name).chmod(0o755)
tool("date", 'cat "$T/now"\n')
tool("sleep", 'echo $(( $(cat "$T/now") + ${1%.*} )) > "$T/now.n"; mv "$T/now.n" "$T/now"\n')
tool("timeout", '[[ $1 != -k ]] || shift 2; shift\nif [[ $1 == python3 && $* != *py_compile* ]]; then echo pass >> "$T/log"; exit 1; fi\nexec "$@"\n')
tool("gh", 'case "$*" in api*) [[ -e $T/noapi ]] && exit 1; echo "x = 1" ;;\n "workflow run main-sync-lag.yml"*) echo alarm >> "$T/log" ;;\n'
           ' "workflow run batch-pr.yml"*"-f lane=main-sync") echo next >> "$T/log"; [[ $(grep -c next "$T/log") -ge ${TAKEN:-2} ]] ;;\n'
           ' "run list"*) [[ -e $T/runs ]] || exit 1; jq -r "${!#}" "$T/runs" ;; *) exit 9 ;; esac\n')
def step(j, **env):
    Path(T.name, "log").write_text("")
    p = subprocess.run(["bash", "-e", "-c", j["steps"][0]["run"]], text=True, capture_output=True,
                       env={**KEPT, "PATH": f"{B}:{KEPT['PATH']}", "T": T.name, "RUNNER_TEMP": T.name, "REPO": "o/r", "AT": TIP, "EVERY": "240", "HOURS_S": "18000", "RUN": "5", **env})
    return p.returncode, Path(T.name, "log").read_text().split(), p.stdout + p.stderr
rc, log, said = step(job); assert rc == 0 and log.count("next") == 2 and 70 <= log.count("pass") <= 80 and 18 <= log.count("alarm") <= 21, (rc, log, said)
rc, log, said = step(job, TAKEN="999"); assert rc == 1 and log.count("next") > 5, (rc, said)
Path(T.name, "noapi").touch(); rc, log, said = step(job); assert rc == 1 and not log and "could not be read" in said, (rc, log, said)
def runs(*r): Path(T.name, "runs").write_text(json.dumps([dict(databaseId=i, status=s, displayTitle=t, createdAt=iso(time.time() - ago)) for i, s, t, ago in r]))
ours = "batch-pr site lane main-sync"
for r, n in (([(5, "in_progress", "batch-pr", 9)], 1), ([(6, "in_progress", ours, 9000)], 0), ([(6, "pending", ours, 9000)], 0), ([(6, "queued", ours, 9000)], 1), ([(6, "completed", ours, 9)], 1), ([(5, "in_progress", ours, 9)], 1)):
    runs(*r); rc, log, said = step(up, LANE="", TAKEN="1"); assert rc == 0 and log.count("next") == n, (r, n, log, said)
Path(T.name, "runs").unlink(); rc, log, said = step(up, LANE=""); assert rc == 0 and not log, (rc, log)
print("test_main_renew: ok")
