#!/usr/bin/env bash
# Run from the project root as described in VERIFY.md.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/rank-lean.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
modules=(
  FoldedRank DistanceRank RankEquations RankExponent WeightedTables TableCode
  GluePair Reconstruction
  JetOrder JetCircuit JetExpansion PrefixSelection JetPacking
  PolarTrim PolarDual PolarCover PolarCounts ShortBlock ShortActions ShortStep
  AxisVariance AxisPatch AxisTensor AxisPolynomial
  SampleGrid GridDensity ReadAssignment GridDecode
  PartialMoves Prescription RouteDecode RankRoutes
  MatchedMoves PlaneSquare PointSupply CircuitClean SourceDistance
  GridExchange BubbleOrder Trails LastLine
  GridIncidences IncidenceBudget
  WireMatching SliceSpec SliceBudget SliceDigits
  SliceDecode RankSlices
  LinearUpdates
  LinearOverlap TrimMap ObservedLabels
  Network NetworkLayout
  UpdatePlan PlanLayout
  ShortStage
  Schedule
  Recode LiftField
  LiftSystem
  LiftDecode
  Substitute
  BlockIndex
  Selectors
  MakeReader
  Witness
  CoefficientRows
  ArrayProjection
  ArrayDigits
  Sites
  LocalTests
  PointChecks
  OuterSystem
  ConcreteSlices
  PolynomialSlice
  WriteLabels
  LabelAgreement
  SiteRecode
  RunningSums
  IndependentFields
  CompiledStage
  OuterStage
  InitialDecode
  FiniteReduction
  BaseBounds
  ProgramBounds
  ReadyBounds
  GeometricSteps
  FieldScales
  RoundRoom
  RoundCost
  AchievedGap
  DyadicChoice
  UniformSize
  PolynomialGap
  ClauseQueries
  CommonTests
  Templates
  TemplateRecode
  TemplateOuter
  CommonRound
  CommonSchedule
  CommonConstruction
  ColumnMasks
  OneSpace
  SumPath
  LinearPaths
  PathRank
  LiteralMask
  ScaleSearch ScaleDegree
  GapSlack
  MaskSize
  ProjectionGap
  Linearized
  RankPenalty
  SystematicBlock
  Violation
  BasisSelection
  DirectBasis
  BitProjection
  RoundSide DyadicBasis
  TowerSteps
  SignedCircuit RankCircuits
  ClauseList BasisPrinter
  Unpacked
)
for name in "${modules[@]}"
do
  printf '\nChecking %s\n' "$name"
  lean -R "$src" -o "$out/$name.olean" "$src/$name.lean" > "$out/$name.log" 2>&1 || {
    cat "$out/$name.log"
    exit 1
  }
  cat "$out/$name.log"
  if grep -Eq '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe)([^[:alnum:]_]|$)' "$src/$name.lean"; then
    echo "Review the forbidden declaration or placeholder in $name.lean" >&2
    exit 1
  fi
  if ! grep -q 'depends on axioms:' "$out/$name.log" ||
      grep -q 'sorryAx' "$out/$name.log" ||
      grep 'depends on axioms:' "$out/$name.log" |
        grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "Review the printed axioms in $name.lean" >&2
    exit 1
  fi
done
