#!/usr/bin/env python3
"""The site's index of main (lib/mainindex.ts) brought to main over GitHub's REST API alone: no clone, no Git.

The job main_sync of .github/workflows/batch-pr.yml runs it every few minutes. tools/site_batch.sh --main-observe and
--main-sync do the same from a clone of main; on 2 January GitHub refused or cut those Git reads for hours (HTTP 429), no
sync was made after 22:20Z, and an hour later the desk refused every claim (503 main_index_unavailable).

  main_renew.py            one pass; exit 0: the index is at main (or another job's sync is under way), 1: nothing sent
  main_renew.py --plan BASE COMMIT OUTDIR    the bodies of a delta, written and not sent (no site, no token)

A pass, with R the commit the site records and T main's tip (one call, dated a minute back: that answer may be some
seconds old, as tools/site_batch.sh ms_observe):
  - T is R: the empty confirmation that ms_observe sends;
  - T is ahead of R: the first-parent commits from T back to R, one call each. GitHub answers each with its files against
    its FIRST parent (a group commit of 36 pull requests too), so together they are `git diff-tree R T`. The entries
    are cut and sent by tools/main_sync.py's own chunks(), the facts made by its own facts(), the lengths by
    tools/prooflen.py on files whose Git id is checked.
NOTHING is sent when anything is not sure: R not on T's first-parent chain, a commit's files not all there (their lines
must add up to the commit's own count; 3,000 files at most), a status not known, a file that may be a link or a
submodule, a sync of another job under way, more than MAX_CALLS calls. Never a full load: no index, or one left
half-written, is --main-sync's (tools/site_batch.sh).
addedAt (statements, reductions): the time of the first-parent commit that added the path here, when GitHub lists no
commit at all for that path up to R; else, or past ADDED_MAX paths or ADDED_S seconds, null (unknown), as main_sync.py
without its index of first additions: the site then decides nothing on it.
normLen: null for a file not read in time, as there; the lengths that the site lists as unknown are read again.
"""
import base64, concurrent.futures, hashlib, json, os, random, re, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "tools")]   # (main_sync.py: beside it in the job, in tools/ here)
import main_sync as ms  # noqa: E402

REPO = os.environ.get("REPO", "lefttosolve2/open-math-agents")
SITE = os.environ.get("SITE", "https://lefttosolve.com")
API = os.environ.get("MAIN_RENEW_API", "https://api.github.com") + "/repos/" + REPO
RAW = os.environ.get("MAIN_RENEW_RAW", "https://raw.githubusercontent.com") + "/" + REPO
SECONDS = int(os.environ.get("MAIN_RENEW_PASS_SECONDS", "2400"))   # one pass
COMMITS_MAX = 1200     # first-parent commits read in a pass
MAX_CALLS = 5          # the site's calls for a delta (tools/site_batch.sh MS_MAX_CALLS)
ADDED_MAX, ADDED_S, ADDED_THREADS = 40, 45, 3   # (a path with no commit: 4 to 9 s each, and GitHub gives up on about half)
THREADS = 6
STALE_MIN = 15         # lib/mainindex.ts MAIN_SYNC_STALE_MS
WAIT = float(os.environ.get("MAIN_RENEW_WAIT", "5"))   # s before a second try (then twice, three times)
END = time.time() + SECONDS


class Unsure(Exception):
    """Nothing is sent."""


def log(text):
    print(time.strftime("%H:%M:%S ", time.gmtime()) + text, flush=True)


def fetch(url, tries=4, accept="application/vnd.github+json"):
    """The body (bytes), or None for 404. Unsure after TRIES, or when the pass is over."""
    why = ""
    for t in range(1, tries + 1):
        left = END - time.time()
        if left < 5: raise Unsure("out of time")
        h = {"User-Agent": "main-renew", "Accept": accept}
        if os.environ.get("GH_TOKEN"): h["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
        wait = WAIT * t
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=min(40, left)) as r: return r.read()
        except urllib.error.HTTPError as e:
            if e.code == 404: return None
            why = f"HTTP {e.code}"
            after = e.headers.get("Retry-After") or ""
            if after.isdigit(): wait = max(wait, min(int(after), 120))
            elif e.code in (403, 429): wait = max(wait, WAIT * 6)
        except Exception as e:   # (cut, timed out, half read)
            why = type(e).__name__
        if t < tries: time.sleep(max(0, min(wait, END - time.time())))
    raise Unsure(f"GitHub: {why}: {url.split('/repos/')[-1][:120]}")


def api(path, tries=4):
    b = fetch(API + path, tries)
    if b is None: raise Unsure("GitHub: not found: " + path[:120])
    try: return json.loads(b)
    except ValueError: raise Unsure("GitHub: not JSON: " + path[:120])


def sha(v):
    if not isinstance(v, str) or not ms.SHA_RE.match(v): raise Unsure("GitHub: not a commit or blob id")
    return v


def blob_id(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def blob(oid, commit=None, path=None):
    """A file's bytes, its Git id checked: from the raw host (no API call), else from the API."""
    if path:
        try:
            b = fetch(f"{RAW}/{commit}/{urllib.parse.quote(path)}", 2, "*/*")
            if b is not None and blob_id(b) == oid: return b
        except Unsure: pass
    d = api("/git/blobs/" + oid)
    try: b = base64.b64decode(d["content"])
    except (KeyError, TypeError, ValueError): raise Unsure("GitHub: a blob not readable")
    if blob_id(b) != oid: raise Unsure("GitHub: a blob is not the one asked for")
    return b


# --- what changed -------------------------------------------------------------------------------------------------------
def commit_files(c):
    """(first parent, committer's time, files) of commit C: every file it changes against its first parent."""
    files, d = [], None
    for page in range(1, 12):
        p = api(f"/commits/{c}?per_page=300&page={page}")
        if sha(p.get("sha")) != c: raise Unsure("GitHub: another commit than the one asked for")
        got = p.get("files")
        if not isinstance(got, list): raise Unsure(f"{c[:12]}: no list of files")
        d = d or p
        files += got
        if len(got) < 300: break
    if len(files) >= 3000: raise Unsure(f"{c[:12]}: too many files")
    if len({f["filename"] for f in files}) != len(files): raise Unsure(f"{c[:12]}: a file listed twice")
    if sum(f["changes"] for f in files) != d["stats"]["total"]: raise Unsure(f"{c[:12]}: its files are not all there")
    if not d["parents"]: raise Unsure(f"{c[:12]}: the first commit of all")
    at = d["commit"]["committer"]["date"]
    if not re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$", at): raise Unsure(f"{c[:12]}: its time")
    return sha(d["parents"][0]["sha"]), at, files


def regular(f):
    """F is an ordinary file (main_sync.py member), as far as GitHub's answer shows (it gives no mode): a link is one line
    with no blank in it and no newline at its end, a submodule is "Subproject commit <id>"."""
    lines = (f.get("patch") or "").split("\n")
    new = [x[1:] for x in lines if x.startswith("+")]
    if any(x.startswith("Subproject commit ") for x in new): return False
    if f["additions"] + f["deletions"] == 0 or len(new) != 1 or "patch" not in f: return True
    return bool(re.search(r"\s", new[0].strip())) or not lines[-1].startswith("\\ No newline")


def walk(base, tip):
    """({path: (blob, time added or None)}, [removed]) from BASE to TIP, BASE on TIP's first-parent chain."""
    chain, x = [], tip
    while x != base:
        if len(chain) >= COMMITS_MAX: raise Unsure(f"{base[:12]} is not among the last {COMMITS_MAX} commits of main")
        x, at, files = commit_files(x)
        chain.append((at, files))
        if len(chain) % 50 == 0: log(f"{len(chain)} commits of main read, back to {at}")
    # (there: was the path on BASE, by what the first commit to touch it says; first: when a commit here first added it)
    there, now, first = {}, {}, {}
    for at, files in reversed(chain):
        for f in files:
            name, st = f["filename"], f["status"]
            if st not in ("added", "modified", "changed", "removed", "renamed", "copied", "unchanged"): raise Unsure(f"a file {st}")
            if st == "unchanged": continue
            if st == "renamed":
                old = f["previous_filename"]
                if ms.SUB_RE.match(old):
                    there.setdefault(old, True); now[old] = None
            if not ms.SUB_RE.match(name): continue
            there.setdefault(name, st in ("modified", "changed", "removed"))
            if st == "removed": now[name] = None; continue
            if not regular(f): raise Unsure(f"{name}: a link or a submodule?")
            first.setdefault(name, at)
            now[name] = (sha(f["sha"]), None if there[name] else first[name])
    files = {p: v for p, v in now.items() if v}
    return files, sorted(p for p, v in now.items() if not v and there[p]), len(chain)


def many(fn, args, end, threads=THREADS):
    """{arg: fn(arg)} of those that end by END; one that fails is left out."""
    out = {}
    def one(a):
        if time.time() > end: return
        try: out[a] = fn(a)
        except (Unsure, KeyError, TypeError, ValueError): pass
    with concurrent.futures.ThreadPoolExecutor(threads) as ex: list(ex.map(one, args))
    return dict(out)


def norm_len(data):
    # (as tools/main_sync.py read_blobs)
    import io
    return len(ms.prooflen.strip(io.TextIOWrapper(io.BytesIO(data), encoding="utf-8", errors="replace").read()))


def entries(files, base, tip, backfill=()):
    """main_sync.py's "added" entries."""
    t = time.time()
    proofs = [p for p in sorted(files) if p.startswith("proofs/")]
    lens = many(lambda p: norm_len(blob(files[p][0], tip, p)), proofs, min(END - 120, t + 300))
    new = [p for p in sorted(files) if not p.startswith("proofs/") and files[p][1]]
    never = many(lambda p: api(f"/commits?sha={base}&path={urllib.parse.quote(p)}&per_page=1", 1) == [], new[:ADDED_MAX],
                 min(END - 120, time.time() + ADDED_S), ADDED_THREADS)
    out = [{"path": p, "blob": files[p][0], "normLen": lens.get(p), "addedAt": files[p][1] if never.get(p) else None} for p in sorted(files)]
    log(f"lengths read: {len(lens)} of {len(proofs)}; first additions known: {sum(never.values())} of {len(new)}")
    def again(e):   # (still on main with that blob: the raw host alone, whose bytes at TIP have its id)
        b = fetch(f"{RAW}/{tip}/{urllib.parse.quote(e[0])}", 2, "*/*")
        if b is None or blob_id(b) != e[1]: raise Unsure("no longer there")
        return norm_len(b)
    got = many(again, list(backfill), min(END - 120, time.time() + 60))
    return out + [{"path": p, "blob": b, "normLen": got[(p, b)], "addedAt": None} for p, b in sorted(got)]


# --- the facts: tools/main_sync.py's facts(), its two Git reads answered from the API ------------------------------------
def rest_git(_ws, *a, **_k):
    if a[0] == "cat-file": return blob(a[2], TIP, FACT_BLOBS.get(a[2]))
    commit, paths, out = a[2], a[4:], ""
    for path in paths:
        tree, parts = commit, path.split("/")
        for i, part in enumerate(parts):
            if tree not in TREES:
                d = api("/git/trees/" + tree)
                if d.get("truncated") is not False: raise Unsure("a folder's list cut short")
                TREES[tree] = {x["path"]: x for x in d["tree"]}
            x = TREES[tree].get(part)
            if x is None: break
            if i == len(parts) - 1:
                out += f"{x['mode']} {x['type']} {x['sha']}\t{path}\0"; FACT_BLOBS[x["sha"]] = path
            elif x["type"] != "tree": break
            tree = x["sha"]
    return out.encode()


TREES, FACT_BLOBS, TIP = {}, {}, ""


def plan(base, tip, sync_id, observed, backfill=()):
    """(the bodies, a line for the log)"""
    global TIP
    TIP = tip
    try:
        files, removed, n = walk(base, tip)
    except (KeyError, TypeError, AttributeError) as e:
        raise Unsure(f"GitHub's answer on a commit is not as expected ({type(e).__name__})")
    gone = set(removed)
    added = entries(files, base, tip, [(p, b) for p, b in backfill if p not in files and p not in gone])
    ms.git = rest_git
    try: facts = ms.facts("", tip)
    except (Unsure, KeyError, TypeError): facts = None
    if facts is None: log("the facts of main's tree could not be read: sent without them")
    return ms.chunks(tip, base, added, removed, sync_id, observed, facts=facts), f"{n} commits, {len(added)} files, {len(removed)} removed"


# --- the site -----------------------------------------------------------------------------------------------------------
def token():
    url, t = os.environ.get("ACTIONS_ID_TOKEN_REQUEST_URL"), os.environ.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN", "")
    if not url: raise Unsure("no OIDC token: the site would refuse the job")
    with urllib.request.urlopen(urllib.request.Request(url + "&audience=lefttosolve.com", headers={"Authorization": "bearer " + t}), timeout=30) as r:
        return json.load(r)["value"]


def site(body, tries=3):
    """The site's answer (POST /api/queue, a fresh token each try, the body on curl's stdin); Unsure when none comes."""
    why = ""
    for t in range(1, tries + 1):
        try:
            data = json.dumps({**body, "oidc": token()}, separators=(",", ":")).encode()
            p = subprocess.run(["curl", "-sS", "-m", "60", "-w", "\n%{http_code}", "-H", "Content-Type: application/json", "--data-binary", "@-",
                                SITE + "/api/queue"], input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=70)
            text, _, code = p.stdout.decode("utf-8", "replace").rpartition("\n")
            if code == "200":
                d = json.loads(text)
                if isinstance(d, dict) and d.get("ok") is True: return d
            why = f"HTTP {code}: {text[:200]}"
            if re.match(r"4\d\d$", code) and code not in ("408", "429"): break
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
            why = type(e).__name__   # (never the token)
        if t < tries: time.sleep(WAIT * t)
    raise Unsure("the site: " + why)


def epoch(t):
    import calendar
    return calendar.timegm(time.strptime(t[:19], "%Y-%m-%dT%H:%M:%S"))


def one_pass():
    """True: the site's index is at main as just read, or another job is bringing it there; False: read again."""
    obs = int(time.time()) - 60
    observed = ms.iso(obs)
    tip = sha((api("/git/ref/heads/main").get("object") or {}).get("sha"))
    st = site({"action": "main_state"}).get("state")
    if not isinstance(st, dict): raise Unsure("the site's record is not readable")
    base, pending, seen = st.get("commit") or "", st.get("pending") or "", st.get("observedAt") or ""
    try: age = (time.time() - epoch(seen)) / 60 if seen else None
    except ValueError: raise Unsure("the site's record is of unreadable age")
    log(f"the site: {base[:12] or 'no index'}, main observed {'never' if age is None else '%.0f min ago' % age}; main: {tip[:12]}")
    if pending:
        try: since = (time.time() - epoch(st.get("pendingAt") or "")) / 60
        except ValueError: raise Unsure("a sync in progress of unreadable age")
        if since < STALE_MIN: log(f"another job's sync to {pending[:12]} is in progress: left to it"); return True
        raise Unsure(f"a sync to {pending[:12]} left half-written {since:.0f} min ago: only site_batch.sh --main-sync (a full load) takes it over")
    if not base: raise Unsure("the site holds no index: only site_batch.sh --main-sync (a full load) makes one")
    base = sha(base)
    sid = "r" + time.strftime("%Y%m%d%H%M%S", time.gmtime()) + str(random.randrange(10**9))
    if tip == base:
        if seen and epoch(seen) >= obs: log("already observed since"); return True
        bodies, what = ms.chunks(tip, base, [], [], sid, observed), "confirmed"
    else:
        if seen and epoch(seen) >= obs: log("the record was observed less than a minute ago: the next pass"); return True
        # (ahead: R an ancestor of T. Page 2 has no files: a light answer)
        rel = api(f"/compare/{base}...{tip}?per_page=1&page=2").get("status")
        if rel != "ahead": raise Unsure(f"main {tip[:12]} is {rel} against the site's {base[:12]}")
        todo = [(e["path"], e["blob"]) for e in (st.get("unknownLens") or [])[:100] if isinstance(e, dict) and isinstance(e.get("path"), str)
                and e["path"].startswith("proofs/") and ms.SUB_RE.match(e["path"]) and isinstance(e.get("blob"), str) and ms.SHA_RE.match(e["blob"])]
        bodies, what = plan(base, tip, sid, observed, todo)
        if len(bodies) > MAX_CALLS: raise Unsure(f"a delta of {len(bodies)} calls: left to site_batch.sh --main-sync")
    for i, b in enumerate(bodies):
        # (a sync cut short leaves the index unusable: once its first chunk is in, the others are tried for longer)
        res = site(b, 3 if i == 0 else 8).get("result")
        if res == "base_mismatch" and i == 0: log("the site's record moved meanwhile: read again"); return False
        if res != "ok": raise Unsure(f"chunk {i + 1} of {len(bodies)} answered {res}")
    log(f"the site's index is at main {tip[:12]}, observed {observed} ({what}, {len(bodies)} call(s))")
    return True


def main():
    a = sys.argv[1:]
    try:
        if len(a) == 4 and a[0] == "--plan":
            bodies, what = plan(sha(a[1]), sha(a[2]), "plan0000", ms.iso(time.time()))
            os.makedirs(a[3], exist_ok=True)
            for i, b in enumerate(bodies, 1):
                with open(os.path.join(a[3], f"{i:04d}.json"), "w") as f: json.dump(b, f, separators=(",", ":"))
            log(f"{len(bodies)} call(s): {what}"); return 0
        if a: sys.exit("usage: main_renew.py | main_renew.py --plan BASE COMMIT OUTDIR")
        for _ in range(3):
            if one_pass(): return 0
        raise Unsure("the site's record moved three times meanwhile")
    except Unsure as e:
        log(f"::warning title=main_renew::nothing (more) sent: {e}"); return 1


if __name__ == "__main__":
    sys.exit(main())
