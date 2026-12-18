#!/usr/bin/env bash
# Run from the project root as described in VERIFY.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
src="$(cd "$here/.." && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/uniform-rank.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
# Read the dependency order without executing or changing the earlier checker.
base="$(sed -n '/^modules=(/,$ { /^)/q; /^modules=(/!p; }' "$src/check_lean.sh")"
case " $base " in *Unpacked*) ;; *) echo 'Missing earlier module order' >&2; exit 1 ;; esac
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
for name in $base; do check_module "$src" "$name"; done
for name in UBits UTime ULoop UNat USearch UQuant UTable UClaim UApply UScale UProblem UField UFixed UDigits UOrbit UCompanion UFindCycle UMatrix UTransfer UElim UProject UCompact UKernel UPrint UDistance UOrder UParity UCheckTable UDeck UFinish UCoord UStore USerialize URounds ULast URun UPrime UMain USolve UCanSolve UInverse UCompare USeparate UFactor UFactorCan UTrim UObserve UBlueprint URule UCases UWires UWireEnd UWireVal UMeasure UAdvance UFrame UAccumulate UVisible UFrameTag UFrameRead UFlat UFour UFilter UAddress USeedFrame USeed UGrid USiteRead UShift UShape UFetch UEnumerate UBook UEvaluate UBlankCan UExpr UWeight UEntry UOriginal UNamed UNameRead UNameBits UListGap UStack UMove URegister UScan UPrimitive UControl URepeat UCompile UStacks UController UJoin USimulate UMachine
do
  check_module "$here" "$name"
done
for file in "$here"/U*.lean; do
  [ -f "$out/$(basename "$file" .lean).olean" ] || { echo "Module omitted from check $file" >&2; exit 1; }
done
