"""Keep the logs of temporary book builds where CI collects its diagnostics."""
from pathlib import Path
import shutil


KEPT = Path(__file__).resolve().parent.parent / "book/build/regression"


def clear(test):
    """Forget the logs an earlier run of this test kept."""
    shutil.rmtree(KEPT / test, ignore_errors=True)


def keep(test, build, output):
    """Copy the logs in build, and the printed output, to a new numbered folder."""
    number = 1 + len(list((KEPT / test).glob("*")))
    target = KEPT / test / str(number)
    target.mkdir(parents=True)
    (target / "output.log").write_text(output, encoding="utf-8")
    for pattern in ("*.log", "*.blg", "*.aux"):
        for path in build.glob(pattern):
            shutil.copyfile(path, target / path.name)
    return target
