"""Audit standalone Lean files and their top-level declarations.

Each file here contains a single namespace with one unindented declaration per
line of the form 'theorem name ...' or 'def name ...'. This is an inventory
check for that convention. Lean itself checks the proofs and reports axioms.
"""
from functools import lru_cache
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
VERSION = "4.37.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(axiom|sorry|admit|native_decide|unsafe|implemented_by|extern|opaque|import|set_option)\b"
)

# Every file in this directory is checked once.
EXPECTED = {
    "Global": 43,
    "HalfRows": 52,
    "Local": 92,
    "Orientation": 129,
    "Transport": 62,
}


@lru_cache(maxsize=1)
def compiler():
    elan = Path.home().joinpath(".elan/bin/lean")
    exe = str(elan) if elan.is_file() else shutil.which("lean")
    if not exe:
        raise RuntimeError("Install Lean " + VERSION + " or elan")
    cmd = [exe, "-j", "1"]
    version = subprocess.check_output([*cmd, "--version"], cwd=HERE, text=True)
    if f"version {VERSION}," not in version:
        raise RuntimeError(f"Expected Lean {VERSION}, found {version.strip()}")
    return cmd


def inventory(namespace, text):
    hit = FORBIDDEN.search(text)
    if hit:
        raise ValueError(f"{namespace} contains {hit[0]!r}")
    for token in ("namespace", "end"):
        if re.findall(rf"^{token} (\w+)$", text, re.M) != [namespace]:
            raise ValueError(f"unexpected {token} in {namespace}")
    names = re.findall(r"^(?:theorem|def) (\w+)(?=\s|:|$)", text, re.M)
    if len(set(names)) != len(names) or len(names) != EXPECTED[namespace]:
        raise ValueError(f"check declaration list in {namespace}")
    return [f"{namespace}.{name}" for name in names]


def check_axioms(names, lines):
    if len(lines) != len(names):
        raise ValueError(f"expected {len(names)} axiom reports, got {len(lines)}")
    for name, line in zip(names, lines, strict=True):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[(.+)\]", line)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            raise ValueError(f"unexpected report for {name} in {line!r}")


def receipt(namespace):
    return f"[LEAN] {namespace} {EXPECTED[namespace]}"


def lean_check(path):
    path = path.resolve()
    if path != HERE.joinpath(path.stem + ".lean"):
        raise ValueError(f"expected standalone file in {HERE}")
    text = path.read_text(encoding="utf-8")
    names = inventory(path.stem, text)
    queries = "".join(f"\n#print axioms {name}" for name in names)
    result = subprocess.run([*compiler(), "-DwarningAsError=true", "--stdin"],
                            cwd=HERE, input=text + queries + "\n",
                            text=True, capture_output=True)
    if result.returncode or result.stderr:
        raise RuntimeError(f"{path.name}\n{result.stderr}{result.stdout}")
    check_axioms(names, result.stdout.splitlines())
    print(receipt(path.stem))
    return len(names)


def main():
    if {p.stem for p in HERE.glob("*.lean")} != EXPECTED.keys():
        raise ValueError("Lean files differ from the inventory")
    for ns in EXPECTED:
        lean_check(HERE.joinpath(ns + ".lean"))
    print(f"[CERTIFIED] Lean {VERSION} checked {sum(EXPECTED.values())} declarations "
          f"in {len(EXPECTED)} files with standard axiom dependencies")


if __name__ == "__main__":
    main()
