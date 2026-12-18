#!/usr/bin/env bash
# Compatibility entry point for the algebra and combinatorics modules.
set -euo pipefail
exec bash "$(dirname "$0")/uniform-lean/check.sh" base
