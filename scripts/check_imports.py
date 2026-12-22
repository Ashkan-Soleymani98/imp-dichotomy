"""Check that the root import reaches every source module the audit should see."""

from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "ImpDichotomy"
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(ImpDichotomy(?:\.\w+)+)\s*(?:--.*)?$")


def main() -> int:
    sources = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): path
        for path in (ROOT / LIBRARY).rglob("*.lean")
    }
    if not sources:
        print("No Lean modules found.", file=sys.stderr)
        return 1
    sources[LIBRARY] = ROOT / f"{LIBRARY}.lean"
    pending = [LIBRARY]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        if name not in sources:
            print(f"Missing source for {name}", file=sys.stderr)
            return 1
        seen.add(name)
        for line in sources[name].read_text(encoding="utf-8").splitlines():
            match = IMPORT.match(line)
            if match:
                pending.append(match.group(1))
    missing = set(sources) - seen
    if missing:
        print("Unreachable from the root import", *sorted(missing), sep="\n", file=sys.stderr)
        return 1
    print(f"All {len(seen) - 1} library modules are reachable from {LIBRARY}.lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
