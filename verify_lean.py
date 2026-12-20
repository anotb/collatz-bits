"""Replay the all-length two-bit proof using the stock Lean 4.35 toolchain."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

MODULES = ("Small", "Bases", "Lifts", "Upper", "Lower", "TwoBits", "Example",
           "Height", "HighBits", "Long", "Contrast", "Flip", "Perturb", "Unused", "AllLengths")
CHECKS = {"TwoBits": "two_bits_iff", "Example": "deck", "HighBits": "high_bits",
          "Long": "long_deck", "Contrast": "contrast", "Flip": "flip", "AllLengths": "at_every_length"}
ROOT = Path(__file__).resolve().parent


def replay(toolchain):
    with TemporaryDirectory(prefix="collatz-bits-") as work:
        def run(exe, *args):
            cmd = [str(toolchain / exe) if toolchain else exe, *args]
            result = subprocess.run(cmd, cwd=work, capture_output=True, text=True,
                                    encoding="utf-8", env={**os.environ, "LEAN_PATH": work})
            if result.returncode or "warning:" in result.stdout + result.stderr:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout

        print(run("lean", "--version").strip())
        for name in MODULES:
            source = name+".lean"
            shutil.copyfile(ROOT / "lean" / source, Path(work) / source)
            info = run("lean", "-R", ".", "-o", name+".olean", source)
            if name in CHECKS:
                axioms = ("propext, Classical.choice, Quot.sound" if name in ("TwoBits", "HighBits", "AllLengths")
                          else "propext, Quot.sound")
                if f"'Scattered.{CHECKS[name]}' depends on axioms: [{axioms}]" not in info:
                    raise ValueError(info)
                print(info.rstrip())
            if name == "Example":
                values = re.findall(r"\b\d{30,31}\b", (Path(work) / source).read_text(encoding="utf8"))
                rows = (ROOT / "starts.txt").read_text(encoding="utf8").split()
                if len(rows)!=22 or [int(x,16) for x in rows] != list(map(int,values)):
                    raise ValueError("the short paths differ from the Lean example")
            if name == "Long":
                if "'Scattered.one_bit' depends on axioms: [propext, Quot.sound]" not in info:
                    raise ValueError(info)
                values = re.findall(r"\((\d{30,31}), (\d+), (\d+)\)",
                                    (Path(work) / source).read_text(encoding="utf8"))
                rows = (ROOT / "climbs.txt").read_text(encoding="utf8").splitlines()
                converted = [(str(int(x,16)),t,p) for x,t,p in (row.split() for row in rows)]
                if len(rows)!=21 or converted!=values:
                    raise ValueError("the long paths differ from the Lean example")
            if name == "Flip":
                values = re.findall(r"\((\d{30,31}), (\d+), (\d+), (\d+)\)",
                                    (Path(work) / source).read_text(encoding="utf8"))
                rows = (ROOT / "flips.txt").read_text(encoding="utf8").splitlines()
                converted = [(str(int(x,16)),k,t,u) for x,k,t,u in (row.split() for row in rows)]
                if len(rows)!=42 or converted!=values:
                    raise ValueError("the low-bit pairs differ from the Lean example")
            run("leanchecker", "--verbose", name)
            print("Replayed", name)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    replay(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None)
