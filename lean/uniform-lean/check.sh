#!/usr/bin/env bash
# Run from the project root as described in VERIFY.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
src="$(cd "$here/.." && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/uniform-rank.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
python3 "$src/../scripts/module_order.py" "$@" > "$out/order"
check_module() {
  local folder="$1" name="$2" log="$out/$2.log"
  printf '\nChecking %s\n' "$name"
  if ! lean -R "$folder" -o "$out/$name.olean" "$folder/$name.lean" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  if grep -Eq '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$folder/$name.lean"; then
    echo "Review $name.lean for unchecked constructs" >&2
    exit 1
  fi
  if ! grep -Eq '(depends on axioms:|does not depend on any axioms)' "$log" ||
     grep -q 'sorryAx' "$log" ||
     grep 'depends on axioms:' "$log" | grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "Review the printed axioms of $name.lean" >&2
    exit 1
  fi
}
while IFS= read -r file; do
  check_module "$(dirname "$file")" "$(basename "$file" .lean)"
done < "$out/order"
