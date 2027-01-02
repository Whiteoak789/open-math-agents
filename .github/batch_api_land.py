"""Put the batch loop's chain of "[batch]" commits on main with GitHub's REST Git calls, for tools/batch_lib.sh (bal_send),
after a Git push of main had no answer.

  batch_api_land.py <git dir> <main> <tip> <seconds> <file with the switch's line>
      <main>..<tip>: the commits a landing of tools/batch_pr.sh planned, checked and was about to push. Each has the main
      before it and the pull request's checked head as its parents, and only files of proofs/, reductions/ and statements/,
      new or replaced, as its change, as many as its message says.
The landing itself is tools/api_land.py's, which the merger uses: the same commits are made on GitHub from main's tree and the
heads' files, another id ends it, then main is read again and, when it is still <main>, updated to <tip>, never forced. Only
what a commit may look like (chain) is this file's. Two calls a batch (its tree, on main's as base_tree, and its
commit) and one more. Never a call that makes the trees of several (merger-api-trees). The words printed are api_land.py's.

The hour: this job's own calls are in OMA_CONTENT_CALLS, at most OMA_CONTENT_HOUR of them. The other jobs' (the merger's,
the lanes', the loop's other shards') cannot be counted from here, so main's last hour stands for them, as if each landing on it
had come through the API. What main cannot show is what was asked for landings that were lost: 2 Jan, 15:52Z, the merger had
made 398 calls or more in the hour and main showed 275. So with them and this job's never over 320 (HOUR): 160 of the 480 that
tools/rest_merge.py keeps to are left for those.
"""
import os
import re
import sys
import time

# (kept out of tools/: a new file there makes every review slot copy main again, tools/merger_workers.sh review_tools_rev)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import api_land  # noqa: E402
from api_objects import BAD, OID, ZERO, NoAnswer, git, number, oid_of  # noqa: E402
from rest_merge import PATH  # noqa: E402

HOUR = 320
TITLE = re.compile(r"\[batch\] ([1-9][0-9]*) files from @\S+ \(#[1-9][0-9]*\)\n")


def chain(directory, main, tip):
    """api_land.chain for the loop's commits: [(commit, its tree, what makes it, its files' entries)], the oldest first."""
    found, at = [], tip
    while at != main:
        if len(found) >= 40:
            raise NoAnswer("chain")
        data = git(directory, "cat-file", "commit", at)
        top, _, message = data.decode("utf-8").partition("\n\n")
        lines = [line.split(" ", 1) for line in top.split("\n")]
        title = TITLE.match(message)
        if [line[0] for line in lines] != ["tree", "parent", "parent", "author", "committer"] or not title or oid_of("commit", data) != at:
            raise NoAnswer("commit")
        tree, before, head = (line[1] for line in lines[:3])
        if any(not OID.fullmatch(oid) for oid in (tree, before, head)):
            raise NoAnswer("ids")
        change = git(directory, "diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", before, at).decode("utf-8").split("\0")
        if change.pop() != "" or len(change) != 2 * int(title[1]):
            raise NoAnswer("change")
        entries = []
        for meta, path in zip(change[::2], change[1::2]):
            _, mode, _, blob, status = meta.split()
            if not PATH.fullmatch(path) or mode != "100644" or status not in ("A", "M") or blob == ZERO:
                raise NoAnswer("change")
            entries.append({"path": path, "mode": "100644", "type": "blob", "sha": blob})
        found.append((at, tree, {"message": message, "tree": tree, "parents": [before, head], "author": api_land.person(lines[3][1]),
                                 "committer": api_land.person(lines[4][1])}, entries))
        at = before
    if not found:
        raise NoAnswer("chain")
    return found[::-1]


def spent(directory, main):
    """The calls that main's landings of the last hour took at most: GitHub's own merge one; a merge of one pull request two;
    any other commit (a group's, a lane's, a job's) three. Batches one after the other, within 90 s and 12
    at most, are one landing: two calls each and one for main."""
    since, calls, run, last = int(time.time()) - 3600, 0, 0, 0

    def landing(batches):
        return 2 * batches + 1 if batches else 0

    for row in git(directory, "log", "--first-parent", f"--since={since}", "--format=%ct%x09%cn%x09%P%x09%s", main).decode("utf-8", "replace").splitlines():
        at, name, parents, subject = row.split("\t", 3)
        batch = subject.startswith("[batch] ") and name != "GitHub"
        if run and (not batch or run == 12 or abs(last - int(at)) > 90):
            calls, run = calls + landing(run), 0
        if batch:
            run, last = run + 1, int(at)
            continue
        ours = re.match(r"\[(site|group)\] ", subject)
        calls += 1 if name == "GitHub" else 2 if len(parents.split()) == 2 and not ours else 3
    return calls + landing(run)


if __name__ == "__main__":
    try:
        left = min(number("OMA_CONTENT_HOUR", 0), max(0, HOUR - spent(sys.argv[1], sys.argv[2])))
    except BAD as error:
        print(f"api land: the hour is not known ({type(error).__name__})", file=sys.stderr)
        print("unsent")
        sys.exit(1)
    os.environ["OMA_CONTENT_HOUR"] = os.environ["OMA_API_LAND_HOUR"] = str(left)
    api_land.chain = chain
    sys.exit(api_land.run(sys.argv[1:]))
