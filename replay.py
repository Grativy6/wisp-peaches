"""Build in a temporary directory. No Python package installs or remote calls."""
import argparse
import json
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from checks import page

HERE = Path(__file__).resolve().parent
BASE = "ReceiptRows Capacity Wisp Questions Minimum Packing Winners TwoBits Curtain Refusal Consent Switch"
FILMS = "Films Census Evidence FullHistory"
WINNERS = "[76657, 76766, 79105, 79324]"


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(root, *args, stdin="", status=0, echo=False):
    proc = subprocess.run(args, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                          text=True, encoding="utf-8", input=stdin, capture_output=True)
    if proc.returncode != status or proc.stderr or "sorryAx" in proc.stdout:
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout[-2400:]}\n{proc.stderr[-1400:]}")
    if echo:
        print(proc.stdout.rstrip(), flush=True)
    return proc.stdout


def exports(root, module, names):
    target = root / "proof.ndjson"
    env = dict(os.environ, LEAN_PATH=str(root))
    with target.open("wb") as f:
        subprocess.run(["leanexport", module, "--", *names], cwd=root, env=env,
                       stdout=f, check=True)
    digest = sha256(target.read_bytes()).hexdigest()
    print("Export", module, len(names), digest, flush=True)
    first = run(root, "leanchecker", "--from-export", target)
    require("Lean default kernel accepts" in first, "kernel verdict")
    print(first.strip(), flush=True)
    other = run(root, "lean4lean", "-v", "--import", target)
    added = {s.split("adding thmDecl ", 1)[1].split()[0] for s in other.splitlines()
             if "adding thmDecl " in s}
    require(set(names) <= added, f"Missing in second reader: {set(names)-added}")
    require(digest == sha256(target.read_bytes()).hexdigest(), "export changed")
    print(other.splitlines()[-1], "in the second reader", flush=True)


def proofs(root, films, kernels):
    version = run(root, "lean", "--version", echo=True)
    pin = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + pin + "," in version, "Check the Lean toolchain pin")
    expected = (HERE / "checks" / "theorems.txt").read_text().splitlines()
    require(len(set(expected)) == len(expected) == 80, "Unexpected theorem inventory")
    audit = {}
    for label, group in [("Base", BASE), ("Movies", FILMS)]:
        longer = label == "Movies"
        if longer and not films:
            continue
        names = [n for n in expected if n.startswith("Wisp.Films.") == longer]
        for tag in group.split():
            print("Compiling", tag, flush=True)
            src = tag + ".lean"
            shutil.copyfile(HERE / "lean" / src, root / src)
            output = run(root, "lean", "-j1", "-DwarningAsError=true", "-o", tag + ".olean", src)
            if tag == "Winners":
                require(WINNERS in output.splitlines(), "unexpected Lean list")
            for line in output.splitlines():
                match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
                if match:
                    name, deps = match.groups()
                    used = set(deps.split(", ")) if deps else set()
                    require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
                    require(name not in audit, f"Repeated result {name}")
                    audit[name] = used
                    print(line)
                else:
                    require(line == WINNERS or not line.strip(), line)
        require(set(names) <= set(audit), f"Missing results {set(names)-set(audit)}")
        if kernels:
            module = "Audit" + label
            source = root / (module + ".lean")
            source.write_text("".join("import " + m + "\n" for m in group.split()))
            run(root, "lean", "-o", module + ".olean", source.name)
            exports(root, module, names)
    require(set(audit) == {k for k in expected if films or not k.startswith("Wisp.Films.")},
            "Audit inventory changed")
    print(f"PASS {len(audit)} audited results, {sum(not d for d in audit.values())} with no axioms")
    return WINNERS


def programs(root, records, lean_winners):
    run(root, "rustc", "--version", echo=True)
    for src in (HERE / "vm").glob("*.rs"):
        shutil.copyfile(src, root / src.name)

    def compile_vm(file, name, *flags):
        exe = root / (name + (".exe" if os.name == "nt" else ""))
        run(root, "rustc", "--edition=2021", "-Dwarnings", "-C", "overflow-checks=yes",
            "-O", file, *flags, "-o", exe)
        return exe

    vm = compile_vm("wisp.rs", "wisp")
    result = run(root, vm, echo=True).splitlines()
    require(result == ["00 -> 0", "01 -> 1", "10 -> 1", "11 -> 0",
                       "104976 valid codes, 26096 rejected. Low-bit mutation caught on 01."],
            "Unexpected VM truth table")
    census = compile_vm("wisp.rs", "census", "--test")
    tests = run(root, census, "--nocapture", "--test-threads=1", echo=True)
    expected = lean_winners or WINNERS
    for check in [f"Rust winners {expected} in 419904 runs",
                  "324 fixed pairs collide, 12 adaptive identifications, 11 blind",
                  "17682 histories, 6428 singletons, maximum 729",
                  "Refusal: 16 early stops, 4 winners, 2 of 16 labels per winner recover the answer",
                  "Consent: 16 records, swapped input gave 3 false grants and 1 missed grant",
                  "Switch: 2 losing words, 16 matching frames and destinations, 4 final source mismatches"]:
        require(check in tests, check)
    paired = HERE / "checks/pairs.tsv"
    require(sha256(paired.read_bytes()).hexdigest() ==
            "642a5726f6a8ad8379390a6e4c8f0b7dbddc80088b3289326a6bcdd5e3fda03f",
            "Decision basket 43 fixture differs")
    shutil.copyfile(paired, root / "pairs.tsv")
    review = compile_vm("review.rs", "review", "--test")
    sample = run(root, review, "--exact", "same_score", "--nocapture", echo=True)
    require("720 labeled orders, 48 changes, 24 missed by the control, 0 seen after separate sorting" in sample,
            "Decision basket 43 replay")
    curtain = compile_vm("curtain.rs", "curtain")
    run(root, curtain, "--self-test", echo=True)
    for good in ("76657", "76766", "79105", "79324"):
        require(run(root, curtain, stdin=good+"\n") == "PASS\n", "fixed word")
    for bad in ("229", "76656", "444", "2497", "104976", "131071", "", "?", "76657\n444"):
        require(run(root, curtain, stdin=bad, status=1) == "FAIL\n", "unexpected pass or output")
    print("PASS 13 verdict-only cases")
    ask = compile_vm("ask.rs", "ask")
    run(root, ask, "--test", echo=True)
    run(root, ask, "demo", echo=True)
    for args, reply in [
        ("sum 1 2 1 3", "3"),
        ("pairs 1 2 1 3", "collision [[(1, 1), (2, 3)], [(1, 3), (2, 1)]]"),
        ("pairs 1 1 1 3", "unique [[(1, 1), (1, 3)]]"),
        ("send 76657 1 3 2 1", "piles [1, 2] [1, 3] bit 1 rows [(1, 3), (2, 1)]"),
        ("send 76657 2 1 1 1", "piles [1, 2] [1, 1] bit none rows [(1, 1), (2, 1)]"),
    ]:
        require(run(root, ask, *args.split()).strip() == reply, args)
    for args, why in [("send 76656 1 1 2 3", "fails on 01"),
                      ("trace 104976 11", "outside"), ("trace 76657 02", "use 00"),
                      ("pairs 1 2 3", "demo"), ("sum -1 2 3 4", "unsigned")]:
        proc = subprocess.run([ask, *args.split()], cwd=root, capture_output=True, text=True)
        require(proc.returncode == 1 and not proc.stdout and why in proc.stderr, args)
    for word, inputs in records.items():
        for ab, trace in inputs.items():
            require(json.loads(run(root, ask, "trace", word, ab)) == trace, f"{word} on {ab}")
    print("PASS three questions, invalid inputs and 24 recorded traces against the Rust interpreter")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lean-only", action="store_true", help="skip the Rust checks")
    group.add_argument("--rust-only", action="store_true", help="skip the Lean checks")
    parser.add_argument("--films", action="store_true", help="include the longer full-history proofs")
    parser.add_argument("--kernels", action="store_true", help="also replay exports with two readers")
    args = parser.parse_args()
    if args.rust_only and (args.films or args.kernels):
        parser.error("--films and --kernels need Lean")
    records = page.verify()
    with tempfile.TemporaryDirectory(prefix="wisp-") as tmp:
        root = Path(tmp)
        winners = None if args.rust_only else proofs(root, args.films, args.kernels)
        if not args.lean_only:
            programs(root, records, winners)


if __name__ == "__main__":
    main()
