#!/usr/bin/env bash
# Optional external replay using the kernels bundled with the pinned toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
cfg=$(mktemp)
trap 'rm -f -- "$cfg"' EXIT
python3 - "$(lean --print-prefix)" "${1:-nanoda}" >"$cfg" <<'PY'
import json
from pathlib import Path
import sys
binary = Path(sys.argv[1]) / "bin"
data = json.loads(Path("comparator.json").read_text())
kernels = {
    "con-ron": [str(binary / "con-ron"), "--jobs=2", "--progress=10000"],
    "nanoda": [str(binary / "nanoda_bin")],
}
key = sys.argv[2]
data["external_kernels"] = kernels if key == "both" else {key: kernels[key]}
json.dump(data, sys.stdout)
PY
lake comparator --config "$cfg"
