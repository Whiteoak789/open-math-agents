#!/usr/bin/env bash
# .github/batch-api-land (tools/batch_lib.sh bal_*, land_push; .github/batch_api_land.py): after a push of main without an
# answer, the loop's [batch] commits land through GitHub's REST Git calls, the same commits, after the same checks. Against a
# local origin, a stub checker, a stub credit and a gh that answers the Git calls on that origin (reads of main:
# tests/lane_api_stub.py). No network. Run: bash tests/test_batch_api_land.sh
set -uo pipefail
unset CHECK_MEM_ALONE CHECK_MEM GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
here=$(cd "$(dirname "$0")/.." && pwd); export here
top=$(mktemp -d) || exit 1; trap 'rm -rf -- "$top"' EXIT; case_n=0
FAILS=0; fail() { echo "FAIL: $what: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 REPO=o/r OMA_SITE=http://127.0.0.1:9 BATCH_LIST_SHARE=0 BATCH_LIST_GAP=0
export GH_TOKEN=job-token LANES_REST=0 OMA_THIN_PAUSE=0 OMA_REST_MERGE_PAUSE=0.05 GMR_HOLD_S=0
real_git=$(command -v git); export real_git; mkdir -p "$top/bin"
cat > "$top/bin/gh" <<'P'
#!/usr/bin/env bash
unset GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES   # (GitHub has its own objects)
case " $* " in
  *" -X POST repos/o/r/git/"* | *" -X PATCH repos/o/r/git/"*) exec python3 -I "${0%/*}/gh_git.py" "$@" ;;
  *" -X POST "*"/comments "*) echo post >> "$fx/comments"; echo '{}'; exit 0 ;;
  *" -X PATCH "*) echo closed >> "$fx/closed"; echo '{}'; exit 0 ;;
  *"/comments"*) echo '[]'; exit 0 ;;
  *search/issues*) echo 7; exit 0 ;;
  *"/pulls/"[78]" "*) n=" $*"; n=${n#*/pulls/}; cat "$fx/pr${n%% *}.json"; exit 0 ;;
esac
PATH=${PATH#*:} exec python3 -I "$here/tests/lane_api_stub.py" "$@"
P
# GitHub's Git calls that change something. $fx/fault: what goes wrong, a word a line, each used once. $fx/sent: the calls
cat > "$top/bin/gh_git.py" <<'P'
import datetime, json, os, subprocess, sys
fx, a = os.environ["fx"], sys.argv[1:]
def git(*x, data=None, ok=True, env=None):
    r = subprocess.run([os.environ["real_git"], "--git-dir", fx + "/origin.git", *x], input=data, capture_output=True, env={**os.environ, **(env or {})})
    if ok and r.returncode: raise ValueError(r.stderr)
    return r.stdout.decode().strip() if ok else r.returncode
def fault(word):
    try: rows = open(fx + "/fault").read().split()
    except OSError: return False
    if word not in rows: return False
    rows.remove(word); open(fx + "/fault", "w").write("\n".join(rows)); return True
def say(status, body, *head):
    print(f"HTTP/2.0 {status} x"); print("X-RateLimit-Remaining: 900"); [print(h) for h in head]; print(); print(json.dumps(body)); sys.exit(status >= 300)
def stamp(p): return f"{p['name']} <{p['email']}> {int(datetime.datetime.fromisoformat(p['date'].replace('Z', '+00:00')).timestamp())} +0000"
assert a[:5] == ["api", "-i", "--hostname", "github.com", "-X"]
method, path, body = a[5], a[6].removeprefix("repos/o/r/"), json.load(sys.stdin)
open(fx + "/sent", "a").write(f"{method} {path} {os.environ.get('GH_TOKEN')}\n")
if path == "git/trees":
    if fault("limit"): say(429, {"message": "You have exceeded a secondary rate limit."}, "Retry-After: 60")
    if fault("denied"): say(403, {"message": "Resource not accessible by integration"})
    if fault("refused"): say(422, {"message": "x"})
    if fault("move"): subprocess.run([fx + "/move"], check=True)
    env = {"GIT_INDEX_FILE": f"{fx}/tree.index.{os.getpid()}"}
    git("read-tree", body["base_tree"], env=env)
    for e in body["tree"]:
        assert set(e) == {"path", "mode", "type", "sha"} and git("cat-file", "-t", e["sha"]) == "blob"
        git("update-index", "--add", "--cacheinfo", f"{e['mode']},{e['sha']},{e['path']}", env=env)
    say(201, {"sha": git("write-tree", env=env)})
if path == "git/commits":
    for p in body["parents"]: git("cat-file", "-e", p + "^{commit}")
    text = "".join([f"tree {body['tree']}\n", *(f"parent {p}\n" for p in body["parents"]), f"author {stamp(body['author'])}\ncommitter {stamp(body['committer'])}\n\n",
                    body["message"], "\n" if fault("otherid") else ""])
    say(201, {"sha": git("hash-object", "-t", "commit", "-w", "--stdin", data=text.encode())})
assert (method, path, body["force"]) == ("PATCH", "git/refs/heads/main", False)
if fault("reflost"): say(502, {})
if fault("race"): subprocess.run([fx + "/move"], check=True)
if git("merge-base", "--is-ancestor", "main", body["sha"], ok=False): say(422, {"message": "Update is not a fast forward"})
git("update-ref", "refs/heads/main", body["sha"], "main")
if fault("dark"): subprocess.run([fx + "/move"], check=True); say(502, {})   # (landed, another writer on top, no answer)
say(200, {"object": {"sha": body["sha"]}})
P
# git: a push of main goes as the next word of $fx/push says (the last stays): ok, 124 (a timeout), 500, late (it lands, no answer),
# declined. $fx/push.<n> runs once after push <n>. Reads of main: $fx/reads, ok or 429, in the same way
cat > "$top/bin/git" <<'P'
#!/usr/bin/env bash
word() { local w; read -ra w < "$1"; (( ${#w[@]} < 2 )) || echo "${w[*]:1}" > "$1"; how=${w[0]}; }
case " $* " in
  *" fetch "*"+refs/heads/main:"*) word "$fx/reads"
    [[ $how == ok ]] || { echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; } ;;
  *" push -q origin "*:refs/heads/main*)
    word "$fx/push"; echo "$how" >> "$fx/pushes"; n=$(wc -l < "$fx/pushes"); rc=0
    case $how in
      ok) "$real_git" "$@"; rc=$? ;;
      124) rc=124 ;;
      500) echo "error: RPC failed; HTTP 500 curl 22 The requested URL returned error: 500" >&2; rc=128 ;;
      late) "$real_git" "$@" > /dev/null 2>&1; rc=124; : > "$fx/blind" ;;
      declined) echo " ! [remote rejected] main -> main (push declined due to repository rule violations)" >&2; rc=1 ;;
    esac
    [[ ! -x $fx/push.$n ]] || "$fx/push.$n"; exit "$rc" ;;
  *" ls-remote "*refs/heads/main*) [[ ! -e $fx/blind ]] || { rm "$fx/blind"; exit 128; } ;;
esac
exec "$real_git" "$@"
P
chmod +x "$top/bin/gh" "$top/bin/git"; export PATH="$top/bin:$PATH"; hash -r
printf '#!/usr/bin/env bash\necho %s >&2\necho %s\n' "'check times: wall=0.50 total=0.45'" "'{\"verdict\":\"accepted\",\"reason\":\"\"}'" > "$top/check.sh"; export CHECK="$top/check.sh"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$top/order.json"; echo '{"earliest": {}}' > "$top/receipts.json"
export BATCH_ORDER_FILE="$top/order.json" BATCH_RECEIPTS_FILE="$top/receipts.json"
sleep() { echo "$1" >> "$fx/sleeps"; }; export -f sleep
g() { "$real_git" "$@"; }
o() { g --git-dir="$fx/origin.git" "$@"; }
far=$(( $(date +%s) + 7200 )); on="on $far 20"
start() {  # <the switch's text, - for no file> <how the pushes go> [<faults>]: main, #7 (two files) and #8 (one), both checked
  local n rc
  case_n=$(( case_n + 1 )); export fx="$top/$case_n" BATCH_PUSH_STAMP="$top/$case_n/stamp" STUB_ORIGIN="$top/$case_n/origin.git" STUB_LOG="$top/$case_n/calls" STUB_LIE=""
  mkdir -p "$fx/seed"/{tools,data,statements,proofs,reductions,.github,content} "$fx/repo"/{tools,.github}; for n in calls comments credits pushes sent sleeps; do : > "$fx/$n"; done
  echo ok > "$fx/reads"; echo ok > "$fx/push"
  g init -q --bare -b main "$fx/origin.git"; o config uploadpack.allowFilter true; g init -q -b main "$fx/seed"
  printf '#!/usr/bin/env bash\necho "$1 $(jq -r ".[0].filename" "$CREDIT_FILES") $MERGE_SHA" >> "%s"; echo %s\n' "$fx/credits" "'{\"ok\":true}'" > "$fx/seed/tools/credit.sh"
  echo '{}' > "$fx/seed/data/catalog.json"; echo '{}' > "$fx/seed/content/open_review.json"; echo s1 > "$fx/seed/statements/s1.lean"; echo s2 > "$fx/seed/statements/s2.lean"
  [[ $1 == - ]] || printf '%b' "$1\n" | tee "$fx/seed/.github/batch-api-land" > "$fx/repo/.github/batch-api-land"
  [[ -z ${FIRST:-} ]] || echo "$FIRST" | tee "$fx/seed/.github/batch-api-first" > "$fx/repo/.github/batch-api-first"
  [[ -z ${REST_MAIN:-} ]] || echo "on $far batch" | tee "$fx/seed/.github/lanes-main-rest" > "$fx/repo/.github/lanes-main-rest"
  [[ -z ${RESERVE:-} ]] || echo "$RESERVE" | tee "$fx/seed/.github/path-reserve" > "$fx/repo/.github/path-reserve"
  g -C "$fx/seed" add -A; GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" g -C "$fx/seed" commit -qm main; g -C "$fx/seed" push -q "file://$fx/origin.git" main
  for n in 7 8; do
    g -C "$fx/seed" checkout -q -b "b$n" main; mkdir -p "$fx/seed/proofs"
    if (( n == 7 )); then echo p1 > "$fx/seed/proofs/s1.lean"; echo n7 > "$fx/seed/statements/n7.lean"; else echo p2 > "$fx/seed/proofs/s2.lean"; fi
    g -C "$fx/seed" add -A; g -C "$fx/seed" commit -qm "b$n"; g -C "$fx/seed" push -q "file://$fx/origin.git" "HEAD:refs/pull/$n/head"
    jq -n --arg h "$(g -C "$fx/seed" rev-parse HEAD)" --argjson n "$n" '{number: $n, state: "open", title: "[batch] files", user: {login: "Alice\($n)"}, base: {ref: "main"}, head: {sha: $h}, html_url: "https://github.com/o/r/pull/\($n)", created_at: "2026-12-01T00:00:00Z", body: ""}' > "$fx/pr$n.json"
  done
  main0=$(o rev-parse main)
  g clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; g -C "$fx/ws" sparse-checkout set tools data reductions statements; g -C "$fx/ws" checkout -q main
  cp "$here"/tools/{batch_pr.sh,batch_lib.sh,gh_get.sh,path_reserve.sh,api_commits.py,api_objects.py,api_land.py,rest_merge.py} "$fx/repo/tools/"
  cp "$here"/.github/{lane_main_rest.py,batch_api_land.py} "$fx/repo/.github/"
  for n in 7 8; do
    rc=0; WS="$fx/ws" BC="$fx/bc.$n" BATCH_DEFER=1 LANES=2 bash "$fx/repo/tools/batch_pr.sh" "$n" > "$fx/check.$n" 2>&1 || rc=$?
    [[ $rc == 10 ]] || fail "#$n not checked: $rc $(tail -3 "$fx/check.$n")"
  done
  : > "$fx/calls"; : > "$fx/sleeps"; echo "$2" > "$fx/push"; [[ -z ${3:-} ]] || printf '%s\n' $3 > "$fx/fault"
}
land() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 timeout -k 5 300 bash "$fx/repo/tools/batch_pr.sh" --land-group 7 8 > "$fx/out" 2> "$fx/err" || RC=$?; (( RC == 0 )) || fail "exit $RC: $(tail -4 "$fx/err")"; }
hook() { { echo '#!/usr/bin/env bash'; echo 'unset GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES'; declare -f merged; cat; } > "$fx/$1"; chmod +x "$fx/$1"; }   # (push.<n>, move)
merged() {  # <pull request> <path> <text>: another writer's commit of one file, on main as it is
  local G=("$real_git" --git-dir="$fx/origin.git") i="$fx/m.index"
  GIT_INDEX_FILE=$i "${G[@]}" read-tree main; GIT_INDEX_FILE=$i "${G[@]}" update-index --add --cacheinfo "100644,$(printf '%s\n' "$3" | "${G[@]}" hash-object -w --stdin),$2"
  "${G[@]}" update-ref refs/heads/main "$(GIT_COMMITTER_DATE="1790000000 +0000" "${G[@]}" commit-tree "$(GIT_INDEX_FILE=$i "${G[@]}" write-tree)" -p main -m "$2 (#$1)")"
}
pushed() { wc -l < "$fx/pushes"; }
sent() { grep -c "^$1 .* job-token$" "$fx/sent"; }
batches() { o log --first-parent --format=%s main | grep -c '^\[batch\]'; }
landed() {  # both, once each, each file credited once at its own commit, the checked heads as second parents
  [[ $(batches) == 2 ]] || fail "$(batches) batch commits: $(grep -v '^ ' "$fx/err" | tail -6)"
  local c7 c8; c7=$(o log --format=%H --grep='(#7)$' main); c8=$(o log --format=%H --grep='(#8)$' main)
  [[ $(sort "$fx/credits") == "$(printf '%s\n' "7 proofs/s1.lean $c7" "7 statements/n7.lean $c7" "8 proofs/s2.lean $c8" | sort)" ]] || fail "credit: $(cat "$fx/credits")"
  [[ $(o show main:proofs/s1.lean main:statements/n7.lean main:proofs/s2.lean | tr '\n' ' ') == "p1 n7 p2 " && $(wc -l < "$fx/comments") == 2 ]] || fail "files or reports"
  [[ $(o rev-parse "$c7^2" "$c8^2") == "$(jq -rs '.[].head.sha' "$fx/pr7.json" "$fx/pr8.json")" ]] || fail "second parents"
}
nothing() { [[ $(batches) == 0 && ! -s $fx/credits && $(sent PATCH) == 0 ]] || fail "landed: $(o log --first-parent --format=%s main | tr '\n' '|') $(sent PATCH)"; }

for how in 124 500; do
  what="a push without an answer ($how), then the API"; start "$on" "$how"; land; landed
  [[ $(pushed) == 1 && $(sent POST) == 4 && $(sent PATCH) == 1 && $(wc -l < "$fx/stamp.bapi-calls") == 5 ]] || fail "$(pushed) pushes, $(sent POST) $(sent PATCH) calls: $(tail -5 "$fx/err")"
done
what="the next landing: the API at once"; start "$on" 124; date +%s > "$fx/stamp.bapi-since"; land; landed; [[ $(pushed) == 0 ]] || fail "$(pushed) pushes"
what="half an hour later: Git first"; start "$on" ok; echo $(( $(date +%s) - 1801 )) > "$fx/stamp.bapi-since"; land; landed; [[ $(pushed) == 1 && ! -s $fx/sent ]] || fail "used"
what="Git answers"; start "$on" ok; land; landed; [[ $(pushed) == 1 && ! -s $fx/sent && ! -e $fx/stamp.bapi-since ]] || fail "used"
what="a batch that lands alone"; start "$on" 124; WS="$fx/ws" BC="$fx/one" LANES=2 timeout -k 5 300 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || fail "exit $?"
[[ $(batches) == 1 && $(wc -l < "$fx/credits") == 2 && $(pushed) == 1 && $(sent POST) == 2 && $(sent PATCH) == 1 && $(o rev-parse main^2) == "$(jq -r .head.sha "$fx/pr7.json")" ]] || fail "$(batches) $(pushed) $(tail -5 "$fx/err")"
what="main read through REST too"; REST_MAIN=1 start "$on" 124; echo "ok 429 429 ok" > "$fx/reads"; land; landed; [[ $(pushed) == 1 && $(sent PATCH) == 1 ]] && grep -q 'read through REST in' "$fx/err" || fail "$(pushed) $(tail -5 "$fx/err")"
echo "ok 1 a push without an answer: the same commits land through the API, once, credited once"

for line in - off on "on $far" "on 1000000000 20" "on $far 2" "on $far 61" "on $far 20 x" "on $far 20\nx" "on $far all"; do
  what="switch [$line]"; start "$line" "124 124 ok"; land; landed; [[ $(pushed) == 3 && ! -s $fx/sent ]] || fail "used: $(pushed) pushes"
done
what="taken off since the job started"; start "$on" "124 124 ok"; hook push.1 <<<'merged 70 .github/batch-api-land off'; land; landed; [[ ! -s $fx/sent ]] || fail "used"
what="a push that GitHub declines"; start "$on" "declined declined ok"; land; landed; [[ $(pushed) == 3 && ! -s $fx/sent ]] || fail "used"
echo "ok 2 off without a valid line, and never after a push that GitHub declined: as before"

what="the head moved after the push"; start "$on" 124; hook push.1 <<<'jq ".head.sha = \"$(printf %040d 1)\"" "$fx/pr8.json" > "$fx/x"; mv "$fx/x" "$fx/pr8.json"'; land
[[ $(batches) == 1 && $(o log -1 --format=%s main) == *"(#7)" && $(grep -c '^8' "$fx/credits") == 0 ]] || fail "$(o log --first-parent --format=%s main)"
what="a problem flagged after the push"; start "$on" 124; hook push.1 <<<$'merged 70 content/open_review.json \'{"flagged":{"s2":{}}}\''; land
[[ $(batches) == 1 && $(grep -c '^8' "$fx/credits") == 0 ]] && ! o cat-file -e main:proofs/s2.lean 2>/dev/null || fail "$(o log --first-parent --format=%s main)"
what="another writer took one of its files"; start "$on" 124; hook push.1 <<<'merged 71 proofs/s1.lean other'; land
[[ $(o show main:proofs/s1.lean) == other && $(batches) == 2 && $(grep -c 'proofs/s1.lean' "$fx/credits") == 0 ]] || fail "$(cat "$fx/credits")"
what="no answer from the site's reservation"; echo '{"ok":false}' > "$top/none"; RESERVE=on start "$on" 124; date +%s > "$fx/stamp.bapi-since"; OMA_PATH_RESERVE_ANSWER="$top/none" OMA_PATH_RESERVE_LOG="$fx/reserve" land; nothing
[[ -s $fx/reserve && ! -s $fx/sent ]] || fail "sent without it"
echo "ok 3 heads, flags, files and the reservation are looked at again before the API, as before a push"

what="the push landed late"; start "$on" late; land; landed; [[ ! -s $fx/sent && $(pushed) == 1 ]] || fail "sent again"
for word in race move; do
  what="main moved ($word)"; start "$on" 124 "$word"; hook move <<<'merged 71 proofs/a.lean pa'; land; landed
  [[ $(o show main:proofs/a.lean) == pa && $(pushed) == 1 && $(sent PATCH) == $([[ $word == race ]] && echo 2 || echo 1) ]] || fail "$(pushed) $(sent PATCH)"
done
what="the update's answer lost, it had landed, another writer on top"; start "$on" 124 dark; hook move <<<'merged 71 proofs/a.lean pa'; land; landed; [[ $(sent PATCH) == 1 ]] || fail "$(sent PATCH) updates"
what="the update was lost"; start "$on" 124 reflost; land; landed; [[ $(sent PATCH) == 2 ]] || fail "$(sent PATCH) updates"
echo "ok 4 main moved: made again on the new one; an answer lost: landed once"

for word in limit denied otherid; do
  what="$word"; start "$on" "124 124 ok" "$word"; land; landed
  [[ $(cat "$fx/stamp.bapi-stop") == "$on" && $(pushed) == 3 && $(sent PATCH) == 0 ]] || fail "$(pushed) pushes, $(sent PATCH) updates"
done
what="stopped: the next landing too"; start "$on" "124 124 ok"; echo "$on" > "$fx/stamp.bapi-stop"; land; landed; [[ ! -s $fx/sent ]] || fail "used"
what="another line starts it again"; start "$on" 124; echo "on $far 19" > "$fx/stamp.bapi-stop"; land; landed; [[ $(pushed) == 1 ]] || fail "not used"
what="GitHub's time to wait"; start "$on" "124 ok"; echo $(( $(date +%s) + 600 )) > "$fx/stamp.bapi-until"; land; landed; [[ ! -s $fx/sent ]] || fail "sent before it"
what="this job's calls of the hour"; start "$on" "124 ok"; yes "$(date +%s)" | head -n 16 > "$fx/stamp.bapi-calls"; land; landed; [[ ! -s $fx/sent && $(pushed) == 2 && ! -e $fx/stamp.bapi-stop ]] || fail "$(pushed) pushes"
what="a switch of too few calls for the group"; start "on $far 4" "124 ok"; land; landed; [[ ! -s $fx/sent ]] || fail "used"
what="refused each time"; start "$on" "124 ok" "refused refused refused refused refused refused refused refused"; land; landed; [[ $(sent PATCH) == 0 && $(pushed) == 2 ]] || fail "$(pushed) pushes"
echo "ok 5 a limit, a refused access or another id stops the route until its line changes; never over the hour's calls"

# .github/batch-api-first: no push by Git first; a tree and a commit for each batch, never one call for several trees
first="on $far"; thirteen="on $far 13"
what="first: no push before the API"; FIRST=$first start "$thirteen" ok; land; landed
[[ $(pushed) == 0 && $(grep -c 'POST git/trees' "$fx/sent") == 2 && $(sent POST) == 4 && $(sent PATCH) == 1 ]] || fail "$(pushed) pushes: $(cat "$fx/sent") $(tail -5 "$fx/err")"
what="first: a merger-api-trees on main is not used"; FIRST=$first start "$thirteen" ok; merged 70 .github/merger-api-trees "on $far 12"; land; landed; [[ $(pushed) == 0 && $(grep -c 'POST git/trees' "$fx/sent") == 2 ]] || fail "$(cat "$fx/sent")"
what="first: a batch alone"; FIRST=$first start "$thirteen" ok; WS="$fx/ws" BC="$fx/one" LANES=2 timeout -k 5 300 bash "$fx/repo/tools/batch_pr.sh" 7 > "$fx/out" 2> "$fx/err" || fail "exit $?"
[[ $(batches) == 1 && $(pushed) == 0 && $(sent POST) == 2 && $(sent PATCH) == 1 ]] || fail "$(batches) $(pushed) $(cat "$fx/sent")"
what="first: the hour's calls are made: Git"; FIRST=$first start "$thirteen" ok; yes "$(date +%s)" | head -n 10 > "$fx/stamp.bapi-calls"; land; landed; [[ $(pushed) == 1 && ! -s $fx/sent ]] || fail "$(pushed) $(cat "$fx/sent")"
for word in limit denied; do
  what="first: $word"; FIRST=$first start "$thirteen" ok "$word"; land; landed
  [[ $(cat "$fx/stamp.bapi-stop") == "$thirteen" && $(pushed) == 1 && $(sent POST) -le 2 && $(grep -c 'POST git/commits' "$fx/sent") == 0 && $(sent PATCH) == 0 ]] || fail "$(pushed) $(cat "$fx/sent")"
done
what="first: main moved"; FIRST=$first start "$thirteen" ok race; hook move <<<'merged 71 proofs/a.lean pa'; land; landed; [[ $(o show main:proofs/a.lean) == pa && $(pushed) == 0 && $(sent PATCH) == 2 ]] || fail "$(pushed) $(sent PATCH)"
what="first: no answer from the site's reservation"; FIRST=$first RESERVE=on start "$thirteen" ok; OMA_PATH_RESERVE_ANSWER="$top/none" OMA_PATH_RESERVE_LOG="$fx/reserve" land; nothing; [[ ! -s $fx/sent ]] || fail "sent without it"
for line in off "on 1000000000" "on $far 12" "on $far x"; do
  what="first [$line]: off"; FIRST=$line start "$thirteen" ok; land; landed; [[ $(pushed) == 1 && ! -s $fx/sent ]] || fail "used"
done
what="first, without batch-api-land: off"; FIRST=$first start off ok; land; landed; [[ $(pushed) == 1 && ! -s $fx/sent ]] || fail "used"
echo "ok 6 batch-api-first: no push that fails first, and everything else as it was"

# the tool alone: the hour as main shows it, and only the loop's own commits
start - ok; W="$fx/tool"; g clone -q "$fx/origin.git" "$W"; m=$(g -C "$W" rev-parse HEAD); h=$(jq -r .head.sha "$fx/pr8.json"); g -C "$W" fetch -q origin "$h"; echo "$on" > "$fx/line"
tool() { : > "$fx/sent"; GH_TOKEN_BASE=job-token GH_BIN="$top/bin/gh" OMA_CONTENT_HOUR=20 OMA_API_OBJECT_FLOOR=50 python3 -I "$here/.github/batch_api_land.py" "$W/.git" "${2:-$m}" "$1" 60 "$fx/line" 2> "$fx/tool.err"; }
put() { g -C "$W" update-index --add --cacheinfo "$1,$(echo x | g -C "$W" hash-object -w --stdin),$2"; }   # <mode> <path>
made() { g -C "$W" commit-tree "$(g -C "$W" write-tree)" -p "$m" "${P[@]}" -m "$1"; g -C "$W" read-tree "$m"; }
no() { [[ $(tool "$1") == unsent && ! -s $fx/sent && $(o rev-parse main) == "$m" ]] || fail "sent"; }
title="[batch] 1 files from @a (#8)"; P=(-p "$h")
what="a removed file"; g -C "$W" update-index --force-remove statements/s1.lean; no "$(made "$title")"
what="a file elsewhere"; put 100644 tools/x.lean; no "$(made "$title")"
what="an executable"; put 100755 proofs/x.lean; no "$(made "$title")"
what="another message"; put 100644 proofs/x.lean; no "$(made "Proof of x (#8)")"
what="more files than it says"; put 100644 proofs/x.lean; put 100644 proofs/y.lean; no "$(made "$title")"
what="no reviewed head"; P=(); put 100644 proofs/x.lean; no "$(made "$title")"; P=(-p "$h")
# 105 landings in the last hour, 315 calls as they count: room for one batch's three; one more: none
row() { local t; t=$(g -C "$W" rev-parse "$1^{tree}"); g -C "$W" commit-tree "$t" -p "$1" -m "[site] 1 files (claim c)"; }
c=$m; for (( i = 0; i < 105; i++ )); do c=$(row "$c"); done
for n in 105 106; do
  what="$n landings on main in the hour"; g -C "$W" push -q "$fx/origin.git" "+$c:refs/heads/main"; g -C "$W" read-tree "$c"
  g -C "$W" update-index --add --cacheinfo "100644,$(g -C "$W" rev-parse "$h:proofs/s2.lean"),proofs/s2.lean"; t=$(g -C "$W" commit-tree "$(g -C "$W" write-tree)" -p "$c" -p "$h" -m "$title"); said=$(tool "$t" "$c")
  if (( n == 105 )); then [[ $said == landed && $(wc -l < "$fx/sent") == 3 ]] || fail "[$said] $(cat "$fx/tool.err")"; else [[ $said == $'limit\thour' && ! -s $fx/sent ]] || fail "[$said]"; fi
  c=$(row "$c")
done
# 2 Jan, 15:52Z: main showed 131 merges, 7 of GitHub's own and 2 other commits in the hour, and the merger had made 398 calls at least
# (its "limit hour" at 21 requests, of 440). Groups of six batches, each from another job, land until the tool says no: under 500 in all
what="the calls that main does not show"; c=$m; t=$(g -C "$W" rev-parse "$m^{tree}")
for (( i = 0; i < 131; i++ )); do c=$(g -C "$W" commit-tree "$t" -p "$c" -p "$h" -m "Proof of x (#$(( i + 100 )))"); done
for (( i = 0; i < 7; i++ )); do c=$(GIT_COMMITTER_NAME=GitHub g -C "$W" commit-tree "$t" -p "$c" -m "Statement: y (#$(( i + 300 )))"); done
c=$(row "$(row "$c")"); g -C "$W" push -q "$fx/origin.git" "+$c:refs/heads/main"; n=0
for (( k = 0; k < 12; k++ )); do
  t=$c; g -C "$W" read-tree "$c"
  for i in 1 2 3 4 5 6; do g -C "$W" update-index --add --cacheinfo "100644,$(g -C "$W" rev-parse "$h:proofs/s2.lean"),proofs/q$k$i.lean"; t=$(g -C "$W" commit-tree "$(g -C "$W" write-tree)" -p "$t" -p "$h" -m "$title"); done
  said=$(tool "$t" "$c"); n=$(( n + $(wc -l < "$fx/sent") )); [[ $said == landed ]] || break; c=$t
done
(( k > 0 && n + 398 <= 500 )) || fail "$k groups landed, $(( n + 398 )) calls in the hour"
# landings of batches on main count as this job would make them: 2n + 1 calls
what="batches on main in the hour"; c=$m; t=$(g -C "$W" rev-parse "$m^{tree}"); now=$(date +%s)
for (( i = 0; i < 20; i++ )); do for (( k = 0; k < 6; k++ )); do c=$(GIT_COMMITTER_DATE="@$(( now - 3000 + i * 100 )) +0000" g -C "$W" commit-tree "$t" -p "$c" -p "$h" -m "$title"); done; done
for (( i = 0; i < 31; i++ )); do c=$(GIT_COMMITTER_DATE="@$(( now - 900 )) +0000" row "$c"); done
said=$(cd "$here/.github" && python3 -I -c 'import sys; sys.path[:0] = [sys.argv[1]]; import batch_api_land as b; print(b.spent(sys.argv[2], sys.argv[3]))' "$here/.github" "$W/.git" "$c")
[[ $said == $(( 20 * 13 + 93 )) ]] || fail "$said"
echo "ok 7 the tool sends nothing but the loop's own commits, and counts what main shows of the hour"
(( ! FAILS )) || { echo "test_batch_api_land: $FAILS failed" >&2; exit 1; }
echo "test_batch_api_land: ok"
