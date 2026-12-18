#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if command -v sha256sum >/dev/null; then
  sha256sum --check evidence/lean.sha256
else
  shasum -a 256 -c evidence/lean.sha256
fi
lake env bash lean/uniform-lean/check.sh "$@"
