#!/usr/bin/env python3
"""Check the document `esm-lean save` writes on the shared round-trip fixtures.

The contract is tests/conformance/README.md, "Round-trip": the saved document equals the
authored one, or the document `saves_as` names, except for the rewrites the fixture's
`load_transforms` lists, and saving it again changes nothing.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
DEFAULT_ADAPTER = ROOT / "formal/.lake/build/bin/esm-lean"


def run(adapter, path):
    return subprocess.run([adapter, "save", path], capture_output=True, check=False, timeout=60)


def normalize(tree):
    """`tree` without what the contract lets a binding leave out."""
    if isinstance(tree, list):
        return [normalize(item) for item in tree]
    if not isinstance(tree, dict):
        return tree
    out = {key: normalize(value) for key, value in tree.items() if key != "expect_cadence"}
    defaults = {"independent_variable": "t", "initial_offset": 0}
    return {
        key: value
        for key, value in out.items()
        if value not in ([], {}) and not (key in defaults and value == defaults[key])
    }


def differences(want, got, path=""):
    """Where two JSON values differ, a path each."""
    if isinstance(want, dict) and isinstance(got, dict):
        for key in sorted(want.keys() | got.keys()):
            if key not in want or key not in got:
                yield f"{path}/{key}: {'added' if key in got else 'dropped'}"
            else:
                yield from differences(want[key], got[key], f"{path}/{key}")
    elif isinstance(want, list) and isinstance(got, list) and len(want) == len(got):
        for i, (a, b) in enumerate(zip(want, got, strict=True)):
            yield from differences(a, b, f"{path}/{i}")
    elif isinstance(want, bool) != isinstance(got, bool) or want != got:
        yield f"{path}: {json.dumps(want)[:80]} became {json.dumps(got)[:80]}"


def key_counts(tree, keys, counts):
    if isinstance(tree, dict):
        for key, value in tree.items():
            if key in keys and value not in ([], {}):
                counts[key] = counts.get(key, 0) + 1
            key_counts(value, keys, counts)
    elif isinstance(tree, list):
        for item in tree:
            key_counts(item, keys, counts)
    return counts


def check_fixture(adapter, fixture, preserved):
    path = TESTS / fixture["path"]
    result = run(adapter, path)
    if result.returncode:
        return [result.stderr.decode().strip()]
    saved = json.loads(result.stdout)
    faults = []
    if "saves_as" in fixture:
        want = json.loads((TESTS / fixture["saves_as"]).read_bytes())
        faults += differences(normalize(want), normalize(saved))
    elif not fixture.get("load_transforms"):
        faults += differences(
            normalize(json.loads(path.read_bytes())), normalize(saved)
        )
    if saved["esm"] != fixture.get("saved_esm", saved["esm"]):
        faults.append(f"saved as {saved['esm']}, not {fixture['saved_esm']}")
    before = key_counts(json.loads(path.read_bytes()), preserved, {})
    after = key_counts(saved, preserved, {})
    faults += [f"lost {key}" for key in before if after.get(key, 0) < before[key]]
    # A relative location in the saved document is read from the fixture's directory.
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix=".esm") as again:
        again.write(result.stdout)
        again.flush()
        second = run(adapter, again.name)
    if second.returncode:
        faults.append(f"the saved document does not load: {second.stderr.decode().strip()}")
    elif second.stdout != result.stdout:
        faults += ["saving twice differs", *differences(saved, json.loads(second.stdout))]
    return faults


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--adapter", type=Path, default=DEFAULT_ADAPTER)
    args = parser.parse_args()
    manifest = json.loads((TESTS / "conformance/round_trip/manifest.json").read_bytes())
    preserved = set(manifest["preserved_keys"])
    fixtures = manifest["fixtures"]
    with ThreadPoolExecutor(8) as pool:
        faults = pool.map(lambda fixture: check_fixture(args.adapter, fixture, preserved), fixtures)
        failures = {f["id"]: found for f, found in zip(fixtures, faults, strict=True) if found}
    for name, faults in failures.items():
        print(f"{name}:", *faults[:12], sep="\n  ")
    if failures:
        raise SystemExit(f"{len(failures)} of {len(fixtures)} fixtures differ")
    print(f"Lean save conformance passed: {len(fixtures)} fixtures")


if __name__ == "__main__":
    main()
