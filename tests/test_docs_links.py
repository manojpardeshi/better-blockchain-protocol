"""Every relative link and anchor in the Markdown documents resolves; no document repeats a section number.

Anchors follow GitHub's slug rule (lower-case, punctuation dropped, spaces to hyphens, a numeric suffix for
repeats). Links into the repository's code (``../sigil/x.py``) are checked as paths; external links are not
fetched.
"""

import os
import re
import subprocess
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP_DIRS = {".git", ".claude", "target", "node_modules", ".venv", "venv", "__pycache__", "corpus", "artifacts"}
LINK = re.compile(r"(?<!\!)\[(?:[^\]]|\][^(])*?\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
INLINE_CODE = re.compile(r"`[^`\n]*`")
HEADING = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")


def markdown_files(root: str = ROOT) -> list:
    """Markdown files of the tree: those git tracks or would track (so ignored directories are skipped),
    else every ``.md`` under ``root``; never anything under ``.claude`` (agent worktree copies) or build output."""
    try:
        out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.md"],
                             cwd=root, capture_output=True, check=True).stdout.decode().split("\0")
        files = [os.path.join(root, f) for f in out if f]
        if files:
            return sorted(f for f in files if not SKIP_DIRS & set(os.path.relpath(f, root).split(os.sep))
                          and os.path.exists(f))
    except (OSError, subprocess.CalledProcessError):
        pass
    found = []
    for base, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if d not in SKIP_DIRS]
        found += [os.path.join(base, f) for f in names if f.endswith(".md")]
    return sorted(found)


def slug(heading: str) -> str:
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)       # a link keeps its text
    text = text.replace("`", "").replace("*", "").lower().strip()
    text = re.sub(r"[^\w\- ]", "", text)
    return text.replace(" ", "-")


def prose_lines(text: str):
    """(line number, line) outside fenced code blocks."""
    fenced = False
    for n, line in enumerate(text.split("\n"), 1):
        if line.lstrip().startswith(("```", "~~~")):
            fenced = not fenced
            continue
        if not fenced:
            yield n, line


def anchors(path: str) -> set:
    seen, out = {}, set()
    with open(path, encoding="utf-8") as f:
        for _, line in prose_lines(f.read()):
            m = HEADING.match(line)
            if m:
                s = slug(m.group(2))
                out.add(s if s not in seen else f"{s}-{seen[s]}")
                seen[s] = seen.get(s, 0) + 1
    return out


def problems(root: str = ROOT) -> list:
    cache, bad = {}, []
    for path in markdown_files(root):
        rel = os.path.relpath(path, root)
        with open(path, encoding="utf-8") as f:
            text = f.read()
        for n, line in prose_lines(text):
            for target in LINK.findall(INLINE_CODE.sub("", line)):
                if re.match(r"[a-z][a-z0-9+.-]*:", target):                   # http:, mailto:
                    continue
                dest, _, frag = target.partition("#")
                full = path if not dest else os.path.normpath(os.path.join(os.path.dirname(path), dest))
                if not os.path.exists(full):
                    bad.append(f"{rel}:{n}: {target}: no such file")
                elif frag and full.endswith(".md"):
                    if full not in cache:
                        cache[full] = anchors(full)
                    if frag.lower() not in cache[full]:
                        bad.append(f"{rel}:{n}: {target}: no such heading")
    return bad


def duplicate_numbers() -> list:
    """Two headings of one document that start with the same section number at the same level."""
    bad = []
    for path in markdown_files():
        seen = {}
        with open(path, encoding="utf-8") as f:
            for n, line in prose_lines(f.read()):
                m = HEADING.match(line)
                num = m and re.match(r"(?:§\s*)?(\d+(?:\.\d+)*)\.?\s", m.group(2))
                if num:
                    key = (len(m.group(1)), num.group(1))
                    if key in seen:
                        bad.append(f"{os.path.relpath(path, ROOT)}:{n}: section {num.group(1)} also at line {seen[key]}")
                    seen.setdefault(key, n)
    return bad


class DocumentLinks(unittest.TestCase):
    def test_slug_rule(self):
        self.assertEqual(slug("1b. Safety under charter rotation (unbounded, `formal/SigilRotProofs.tla`)"),
                         "1b-safety-under-charter-rotation-unbounded-formalsigilrotproofstla")

    def test_a_broken_link_and_a_broken_anchor_are_caught(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "a.md"), "w") as f:
                f.write("# Title\n\n[ok](b.md#second) [gone](missing.md) [bad](b.md#nope) [self](#title)\n")
            with open(os.path.join(d, "b.md"), "w") as f:
                f.write("# B\n\n## Second\n")
            os.makedirs(os.path.join(d, ".claude", "x"))
            with open(os.path.join(d, ".claude", "x", "c.md"), "w") as f:
                f.write("[skipped](nowhere.md)\n")
            self.assertEqual(sorted(problems(d)), ["a.md:3: b.md#nope: no such heading",
                                                   "a.md:3: missing.md: no such file"])

    def test_relative_links_and_anchors_resolve(self):
        self.assertEqual(problems(), [])

    def test_no_repeated_section_numbers(self):
        self.assertEqual(duplicate_numbers(), [])


if __name__ == "__main__":
    unittest.main()
