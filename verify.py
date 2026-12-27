"""Build the project's theorems and compare their transitive axiom dependencies."""
import argparse
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = 483


def parse(data):
    result = {}
    for line in data.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match or match[1] in result:
            raise SystemExit(f"Unexpected or duplicate diagnostic: {line}")
        axioms = set(match[2].split(", ")) if match[2] else set()
        if not axioms <= ALLOWED:
            raise SystemExit(f"Unexpected axiom in {line}")
        result[match[1]] = axioms
    return result


def inventory():
    """Check the project's current plain namespace and theorem naming convention."""
    driver = (ROOT / "Verify.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)", driver, re.M)
    modules = re.findall(r"^import (\w+)$", driver, re.M)
    if set(modules) != {p.stem for p in ROOT.glob("*.lean")} - {"Verify"}:
        raise SystemExit("Module list differs from Verify.lean")
    found = []
    for module in modules:
        stack = []
        source = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        for line in source.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    raise SystemExit(f"Check the namespace structure of {module}")
            elif line.startswith(("theorem ", "lemma ")):
                found.append(".".join(stack + [line.split()[1]]))
        if stack:
            raise SystemExit(f"Unclosed namespace in {module}")
    if sorted(found) != sorted(names) or len(set(names)) != EXPECTED or len(names) != EXPECTED:
        raise SystemExit(f"Review the theorem inventory: {sorted(set(found) ^ set(names))}")
    return modules, set(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serial", action="store_true",
                        help="build project modules one at a time, in dependency order")
    args = parser.parse_args()
    modules, names = inventory()
    env = os.environ.copy()

    def lake(*cmd, capture=False):
        return subprocess.run(["lake", *cmd], cwd=ROOT, check=True, env=env,
                              stdout=subprocess.PIPE if capture else None, encoding="utf-8")

    if args.serial:
        env["LEAN_NUM_THREADS"] = "1"
        for name in modules:
            lake("build", name)
    lake("build")
    observed = parse(lake("env", "lean", "-j1", "Verify.lean", capture=True).stdout)
    baseline = parse((ROOT / "axioms.txt").read_text(encoding="utf-8"))
    if names != set(observed) or observed != baseline:
        raise SystemExit(f"Mismatch with the reviewed list of {EXPECTED} declarations")
    print(f"Verified {len(observed)} declarations and their axiom sets.")


if __name__ == "__main__":
    main()
