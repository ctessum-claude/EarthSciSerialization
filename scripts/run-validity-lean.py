#!/usr/bin/env python3
"""The Lean model owns which documents are valid, and the error codes of the others.

Compares what `esm-lean validate` finds in

- every document of `tests/invalid` whose entry in `expected_errors.json` says
  `"reference": "lean"`: the pinned findings (code, path, `names`, and the details
  that both give), and those of `lean_also`, which a binding need not report;
- every document of `tests/valid` and `lib`: nothing;
- every document of `tests/conformance`: the codes that
  `tests/conformance/refused_documents.json` lists, or nothing.

Without options it exits 1 on any difference (`scripts/formal-audit.py fixtures` runs
it). `--write` rewrites `refused_documents.json` and the two Lean fields of
`expected_errors.json`. It never changes a pinned finding: an entry whose pins are not
what Lean finds stays unmarked, or fails if it is marked.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
ADAPTER = ROOT / "formal/.lake/build/bin/esm-lean"
INVALID = ROOT / "tests/invalid"
EXPECTED = INVALID / "expected_errors.json"
REFUSED = ROOT / "tests/conformance/refused_documents.json"
LEAN_FIELDS = re.compile(r'^    "(?:reference|lean_also)": .*\n', re.M)


def documents(*directories: str) -> list[str]:
    """The documents of some directories, as paths from the root of the repository."""
    found = (p for d in directories for p in (ROOT / d).rglob("*.esm"))
    return sorted(str(p.relative_to(ROOT)) for p in found)


def validate(adapter: Path, paths: list[str]) -> dict[str, list[dict]]:
    """What the model finds in each document, all of them in one process."""
    done = subprocess.run(
        [adapter, "validate", "-"], input="\n".join(paths), capture_output=True, text=True, cwd=ROOT
    )
    reports = [json.loads(line) for line in done.stdout.splitlines()]
    if [r["path"] for r in reports] != paths:
        raise SystemExit(f"esm-lean validate did not answer every document: {done.stderr}")
    return {r["path"]: r["errors"] for r in reports}


def fits(pin: dict, finding: dict) -> bool:
    """Whether a finding is the pinned one, as far as the pin says."""
    return (
        (pin["code"], pin["path"]) == (finding["code"], finding["path"])
        and set(pin.get("names", ())) <= set(finding["names"])
        and all(pin.get("details", {}).get(k, v) == v for k, v in finding["details"].items())
    )


def compare(entry: dict, findings: list[dict]) -> tuple[str | None, list[dict[str, Any]]]:
    """Why the pins of an entry are not what the model finds, if so, and the findings
    that no pin has."""
    shown = [f"{f['code']} at {f['path'] or '/'}" for f in findings]
    if code := entry.get("resolver_error_code"):
        return (
            None if [f["code"] for f in findings] == [code] else f"pins {code}, Lean {shown}"
        ), []
    pins = entry.get("structural_errors", [])
    missing = [f"{p['code']} at {p['path']}" for p in pins if not any(fits(p, f) for f in findings)]
    if missing or not findings:
        return f"pins {missing}, Lean {shown}", []
    extra = {(f["code"], f["path"]): None for f in findings if not any(fits(p, f) for p in pins)}
    return None, [{"code": code, "path": path} for code, path in extra]


def mark(text: str, name: str, fields: dict[str, Any]) -> str:
    """Put fields at the start of an entry of `expected_errors.json`, one on each line."""
    opening = f"  {json.dumps(name)}: {{\n"
    assert text.count(opening) == 1, name
    lines = "".join(f"    {json.dumps(k)}: {json.dumps(v)},\n" for k, v in fields.items())
    return text.replace(opening, opening + lines)


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--adapter", type=Path, default=ADAPTER)
    parser.add_argument("--write", action="store_true", help="record what Lean owns")
    args = parser.parse_args()

    text = EXPECTED.read_text(encoding="utf-8")
    expected = json.loads(text)
    places = {Path(p).name: p for p in documents("tests/invalid")}
    valid, conformance = documents("tests/valid", "lib"), documents("tests/conformance")
    found = validate(args.adapter, [*places.values(), *valid, *conformance])

    wrong: list[str] = []
    owned = 0
    marked = LEAN_FIELDS.sub("", text)
    for name, entry in expected.items():
        # JSON Schema decides these, not the model.
        if entry.get("schema_errors"):
            if "reference" in entry:
                wrong.append(f"{name}: esm-schema.json refuses it, so Lean cannot own it")
            continue
        fault, extra = compare(entry, found[places[name]])
        if fault:
            if "reference" in entry:
                wrong.append(f"{name}: {fault}")
            continue
        owned += 1
        fields = {"reference": "lean", **({"lean_also": extra} if extra else {})}
        marked = mark(marked, name, fields)
        if {k: entry.get(k) for k in ("reference", "lean_also")} != {
            "reference": "lean",
            "lean_also": extra or None,
        } and not args.write:
            wrong.append(f"{name}: should say {json.dumps(fields)} (--write)")

    wrong += [f"{p}: valid, but Lean finds {found[p]}" for p in valid if found[p]]

    refused = {p: sorted({f["code"] for f in found[p]}) for p in conformance if found[p]}
    if args.write:
        EXPECTED.write_text(marked, encoding="utf-8")
        REFUSED.write_text(json.dumps(refused, indent=1) + "\n", encoding="utf-8")
    else:
        recorded = json.loads(REFUSED.read_text(encoding="utf-8"))
        wrong += [
            f"{p}: recorded {recorded.get(p, 'valid')}, Lean finds {refused.get(p, 'nothing')}"
            for p in sorted(recorded.keys() | refused.keys())
            if recorded.get(p) != refused.get(p)
        ]
    print("\n".join(wrong), end="\n" if wrong else "")
    print(
        f"{owned} of {len(expected)} invalid documents, {len(valid)} valid ones and "
        f"{len(conformance)} conformance fixtures, {len(wrong)} difference(s)"
    )
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
