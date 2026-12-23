"""Test a private copy of the compact release. No original files are changed."""

from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import random
import shutil
import subprocess
import sys
from array import array

HERE = Path(__file__).resolve().parent


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--quick",
        action="store_true",
        help="omit construction and corruption of the expanded tree",
    )
    args = cli.parse_args()
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    with TemporaryDirectory() as sandbox:
        s = Path(sandbox)
        for sub in ("certificates", "formal"):
            shutil.copytree(HERE.parent / sub, s / sub, symlinks=True)
        output = s / "out"
        runner = s / "certificates/restore.py"

        def command(*fields, reason=None):
            result = subprocess.run(
                [sys.executable, "-I", "-B", runner, *fields],
                cwd=s,
                text=True,
                capture_output=True,
            )
            if reason is None:
                assert result.returncode == 0, result.stderr
                print(result.stdout.strip())
            else:
                assert result.returncode != 0 and reason in result.stderr, (
                    result.stderr,
                    reason,
                )
                print("Rejected", reason)

        def flip(path, reason, field="inputs"):
            file = s / path
            original = file.read_bytes()
            try:
                file.write_bytes(original + b" ")
                command(field, *([output] if field == "check" else []), reason=reason)
            finally:
                file.write_bytes(original)

        command("inputs")
        flip("formal/Candidate.lean", "input digest mismatch")
        flip("formal/Candidate/Offers27.lean", "input digest mismatch")
        flip("formal/lakefile.toml", "input digest mismatch")
        flip("certificates/splits.tsv", "changed generator input")
        flip("certificates/sources.json", "invalid expanded manifest")
        flip("certificates/dot16.c", "changed generator input")
        moved = s / "formal/Candidate/MeaningD.lean"
        new = s / "formal/Candidate/Other.lean"
        moved.rename(new)
        command("inputs", reason="missing=")
        new.rename(moved)
        foreign = s / "formal/Candidate.olean"
        foreign.write_text("unlisted")
        command("inputs", reason="extra=")
        foreign.unlink()
        link = s / "formal/Candidate/link.lean"
        link.symlink_to(moved)
        command("inputs", reason="unexpected link")
        link.unlink()
        output.mkdir()
        command("build", output, reason="destination already exists")
        output.rmdir()
        command("inputs")
        sys.path.insert(0, str(s / "certificates"))
        sys.dont_write_bytecode = True
        import compile_rows

        rng = random.Random(219)
        limit = 256 * 10**14

        def vector(n):
            return array(
                "q",
                [
                    rng.choice([0, limit, -limit, rng.randint(-limit, limit)])
                    for _ in range(n * 16)
                ],
            )

        with compile_rows.dot_product(False) as fast:
            for _ in range(80):
                v, w = vector(13), vector(17)
                assert fast(v, w) == compile_rows.plain_dot(v, w)
            a, b = vector(2), vector(5)
            a[0] = limit + 1
            try:
                fast(a, b)
            except ArithmeticError:
                print("Rejected coordinate outside arithmetic bound")
            else:
                raise AssertionError("missing arithmetic guard")
        print("Matched 80 exact matrix comparisons")
        if not args.quick:
            command("build", output)
            command("check", output)
            flip("out/Candidate/RealD27x000.lean", "input digest mismatch", "check")
            (output / "Candidate/CatalogD010.lean").unlink()
            command("check", output, reason="missing=")
        print("All requested tests passed")


if __name__ == "__main__":
    main()
