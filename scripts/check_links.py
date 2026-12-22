"""Check relative links and the Lean declarations cited in the paper guide."""

from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r'\]\(([^\s()]+)(?: "([^"]+)")?\)')
DECL = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:noncomputable\s+)?"
    r"(?:theorem|lemma|def|abbrev|inductive|structure)\s+([\w.']+)"
)


def main() -> int:
    errors = []
    links = anchors = 0
    for page in ("README.md", "RESULTS.md"):
        lines = (ROOT / page).read_text(encoding="utf-8").splitlines()
        for number, line in enumerate(lines, 1):
            for target, expected in LINK.findall(line):
                if target.startswith(("https://", "http://", "#")):
                    continue
                links += 1
                path, _, anchor = target.partition("#")
                source = ROOT / path
                location = f"{page}:{number} ({target})"
                if not source.is_file():
                    errors.append(f"{location} missing file")
                elif path.endswith(".lean") and anchor:
                    anchors += 1
                    code = source.read_text(encoding="utf-8").splitlines()
                    if not re.fullmatch(r"L[1-9]\d*", anchor) or int(anchor[1:]) > len(code):
                        errors.append(f"{location} invalid line number")
                        continue
                    decl = DECL.match(code[int(anchor[1:]) - 1])
                    if not decl or not expected or decl[1] != expected:
                        actual = decl[1] if decl else "no declaration"
                        errors.append(f"{location} expected {expected!r}, found {actual}")
    if errors:
        print(*errors, sep="\n", file=sys.stderr)
        return 1
    print(f"Checked {links} local links, including {anchors} Lean declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
