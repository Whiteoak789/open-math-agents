#!/usr/bin/env bash
# .github/workflows/batch-pr.yml: each of the loop's shards holds a group of its own, whatever the run, so two runs of the
# loop may be alive together. No batch in two jobs, one job that sweeps, the next loop started once. No network.
# Run: bash tests/test_batch_slots.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d) || exit 1; trap 'rm -rf -- "$T"' EXIT
F=0; fail() { echo "FAIL: $*" >&2; F=$(( F + 1 )); }
python3 -I - "$here/.github/workflows/batch-pr.yml" "$T" <<'P' || fail "batch-pr.yml"
import json, re, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]; job = J["batch"]
def ev(text, run, shard=None, slot="", ax="", attempt=1, **inputs):
    """A group's expression, as GitHub works it out: && and || give one of their two values."""
    e = text.strip(); assert e.startswith("${{") and e.endswith("}}")
    e = e[3:-2].replace("&&", " and ").replace("||", " or ").replace("github.run_id", repr(run)).replace("github.run_attempt", str(attempt))
    e = e.replace("needs.turn.outputs.slot", repr(slot)).replace("matrix.shard", "SHARD").replace("vars.SITE_AX_LANE", repr(ax)).replace("inputs.lane", repr(inputs.get("lane", "")))
    return eval(e, {"SHARD": shard, "contains": lambda a, b: b in a, "format": lambda f, *a: f.format(*a)})
W, B = w["concurrency"], job["concurrency"]
assert W["cancel-in-progress"] is False and B["cancel-in-progress"] is False
shards = json.loads(re.search(r"'(\[0, 1.*?\])'", job["strategy"]["matrix"]["shard"])[1]); assert shards == list(range(14)), shards
assert "BATCH_SHARDS=14 BATCH_SHARD=${{ matrix.shard }}" in next(s["run"] for s in job["steps"] if s.get("id") == "work")
# two runs of the loop: neither waits whole for the other; the same shard has the same group in both, two shards never one
assert ev(W["group"], 7) != ev(W["group"], 8)
one, two = ([ev(B["group"], run, n) for n in shards] for run in (7, 8))
assert one == two and len(set(one)) == 14, one
# the run made before these groups: its shard <n> held batch-pr-job-<run>-<attempt>-<n>
turn = J["turn"]; step = turn["steps"][0]
assert one == [f"batch-pr-job-{step['env']['HAND']}-1-{n}" for n in shards], one
# a maintainer's run: the shard that turn says; a lane: its own, as before
assert ev(B["group"], 9, 0, slot="5") == one[5] and ev(B["group"], 9, 0, slot="0") == one[0]
assert ev(W["group"], 9, lane="site-3") == "batch-pr-site-3" and ev(B["group"], 9, "site-3", lane="site-3") == "batch-pr-job-9-1-site-3"
assert ev(B["group"], 9, "site-3", ax="site-3", lane="site-3") == "site-ax-site-3"
# turn before the batch job, for every run but a lane's, and with its slot; old_waiting: nobody waits for it
assert job["needs"] == "turn" and "!cancelled() && (needs.turn.result == 'success' || inputs.lane)" in job["if"], job["if"]
assert turn["if"] == J["old_waiting"]["if"] == "${{ github.repository == 'lefttosolve2/open-math-agents' && !inputs.lane }}"
assert turn["outputs"] == {"slot": "${{ steps.turn.outputs.slot }}"} and turn["permissions"] == {"actions": "read"} and step["id"] == "turn"
assert J["old_waiting"]["concurrency"] == {"group": "batch-pr", "cancel-in-progress": False} and J["old_waiting"]["permissions"] == {}
assert not any("old_waiting" in str(j.get("needs", "")) for j in J.values())
# what shard 0 alone does is asked of the matrix or the loop, so of one job at a time; the share's rule is the same in all
assert next(s for s in job["steps"] if s.get("id") == "work")["env"]["BATCH_SWEEP_ALONE"] == step["env"]["ALONE"] == "${{ vars.BATCH_SWEEP_ALONE || '1' }}"
nxt = next(s for s in job["steps"] if s.get("name") == "Start the next loop")
for name, text in (("turn", step["run"]), ("next", nxt["run"].replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "50"))):
    assert "${{" not in text; open(f"{sys.argv[2]}/{name}.sh", "w").write(text)
P
mkdir -p "$T/bin" "$T/jobs"; printf '#!/usr/bin/env bash\necho "$1" >> "%s"\n' "$T/slept" > "$T/bin/sleep"
cat > "$T/bin/gh" <<'P'
#!/usr/bin/env bash
case "$1 $2" in
  "run list") [[ -r $T/runs.json ]] || exit 1; jq -r "${!#}" "$T/runs.json" ;;
  "workflow run") echo "$*" >> "$T/dispatched" ;;
  "api "*) r=${2#*/runs/}; r=${r%%/*}; [[ -r $T/jobs/$r ]] || exit 1; jq -r "${!#}" "$T/jobs/$r" ;;
  *) exit 1 ;;
esac
P
chmod +x "$T/bin/"*; export T PATH="$T/bin:$PATH"; now=$(date -u +%FT%TZ)
run() { printf '{"databaseId":%s,"status":"%s","displayTitle":"%s","createdAt":"%s"}' "$1" "$2" "${3:-batch-pr}" "${4:-$now}"; }
runs() { printf '[%s]\n' "$(IFS=,; echo "$*")" > "$T/runs.json"; }
turn() { : > "$T/out"; RC=0; env GITHUB_OUTPUT="$T/out" GH_TOKEN=x R=o/r RUN=50 HAND=40 PR= ONE= ALONE=1 "$@" bash -e "$T/turn.sh" > "$T/log" 2>&1 || RC=$?; SLOT=$(sed -n 's/^slot=//p' "$T/out"); }

# a batch's shard: tools/batch_pr.sh's own rule gives each number to one shard, and turn names that one
sed -n '/^    takes() {/,/^    fi$/p' "$here/tools/batch_pr.sh" > "$T/takes.sh"; grep -q 'shards - 1' "$T/takes.sh" || fail "the rule is not where it was"
runs
for alone in 1 0; do
  for n in 1 12 13 14 26 27 253096 441962; do
    who=""; for (( s = 0; s < 14; s++ )); do ( shards=14 shard=$s BATCH_SWEEP_ALONE=$alone; . "$T/takes.sh" 2> /dev/null; takes "$n" ) && who+="$s "; done
    turn PR=$n ONE=1 ALONE=$alone; (( RC == 0 )) && [[ $who == "$SLOT " ]] || fail "#$n (alone $alone): shards [$who], turn says [$SLOT]"
  done
done
turn; [[ $RC == 0 && -z $SLOT ]] || fail "the loop: [$SLOT]"
turn ONE=1; [[ $SLOT == 0 ]] || fail "another run of a maintainer's: [$SLOT]"
turn PR='1;x' ONE=1; (( RC )) || fail "not a number"

# a run made before the shards' groups: none of ours beside it; the one whose groups they took, lanes, newer runs and the ones stranded in the queue do not count
if (( $(date +%s) < 1799107200 )); then
  old='{"jobs":[{"name":"batch (0)"}]}' new='{"jobs":[{"name":"turn"},{"name":"batch (0)"}]}'
  runs "$(run 40 in_progress)" "$(run 41 in_progress "batch-pr site lane site-1")" "$(run 42 queued batch-pr 2020-01-01T00:00:00Z)" "$(run 43 completed)" "$(run 50 in_progress)" "$(run 51 pending)"
  turn; (( RC == 0 )) || fail "stopped: $(cat "$T/log")"
  runs "$(run 45 in_progress)"; echo "$new" > "$T/jobs/45"; turn; (( RC == 0 )) || fail "stopped by a run with groups"
  echo "$old" > "$T/jobs/45"; : > "$T/slept"; turn; (( RC )) && [[ $(wc -l < "$T/slept") == 5 ]] || fail "not stopped by a run without"
  rm "$T/jobs/45"; turn; (( RC )) || fail "its jobs not read: not stopped"
  rm "$T/runs.json"; turn; (( RC )) || fail "the runs not read: not stopped"
fi

# the next loop: started by the first shard to end with no newer run; an older one, or a lane, does not hold it back
mkdir -p "$T/rt"; echo $(( $(date +%s) - 9000 )) | tee "$T/rt/job-start" > "$T/rt/work-start"
next() { rm -f "$T/dispatched"; runs "$@"; env RUNNER_TEMP="$T/rt" GH_TOKEN=x PR= bash -e "$T/next.sh" > "$T/log" 2>&1 || fail "next: $(cat "$T/log")"; N=$(wc -l 2> /dev/null < "$T/dispatched" || echo 0); }
next "$(run 50 in_progress)" "$(run 49 in_progress)" "$(run 60 in_progress "batch-pr site lane site-1")"; [[ $N == 1 ]] || fail "not started beside an older run: $N"
for st in queued pending waiting in_progress; do next "$(run 50 in_progress)" "$(run 51 "$st")"; [[ $N == 0 ]] || fail "started beside a newer one ($st)"; done
next "$(run 50 in_progress)" "$(run 51 completed)"; [[ $N == 1 ]] || fail "a newer one ended: not started"
(( ! F )) || { echo "test_batch_slots: $F failed" >&2; exit 1; }
echo "test_batch_slots: ok"
