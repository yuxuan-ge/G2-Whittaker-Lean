#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
run() {
  printf '\n$'
  printf ' %q' "$@"
  printf '\n'
  if "$@"; then printf 'exit 0\n'; else rc=$?; printf 'exit %s\n' "$rc"; exit "$rc"; fi
}
printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
run lean --version
run lake --version
run python3 --version
if [[ ${1:-} == --clean ]]; then run lake clean; shift; fi
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --index ) ]]; then
  printf 'Usage: bash verify.sh [--clean] [--index]\n' >&2
  exit 2
fi
run lake build G2.Frame G2.Quad
run lake build G2.Graph G2.Orbit G2.Slice G2.Quaternion G2.ExteriorDet
run lake build G2.Roots
run lake build G2.Bridge G2.Scalar G2.BlockPf G2.Compatibility
run lake build G2.Spin
run lake build G2.Orientation
run lake build G2.RootClosure G2.AlbertLevi
run lake build G2.Dictionary
run lake build G2.Albert G2.AlbertOrth
run lake build G2.Orthogonal
run lake build G2.Exchange G2.Frequency
run lake build G2.PureResult G2.Pencil
run lake build G2.Shared G2.Relative
run lake build G2.Complete
run lake build G2.TransportFrame G2.TransportPf G2.TransportRatio
run lake build G2.RegularChains G2.RegularCentralizer
run lake build G2.RootGroup G2.RootGroupData G2.RootGroupAction
run lake build G2.RootGroupChecks G2.RootGroupClosure G2.RootGroupSpin
run lake build G2.RootGroupRelations G2.RootGroupCenter
run lake build G2.RootDivided G2.OctGroup G2.AlbertShear
run lake build G2.AlbertPackets G2.SpinPacketGroup
run lake build G2.AlbertPacketsFull G2.ModelAction
run lake build G2.FiniteRootAction G2.RootMixed G2.CommonRootAngles
run lake build G2.RootNonnegative G2.ExchangeComposite G2.WeylConjugation
run lake build G2.AbelianWord G2.CommonGroup G2.HeisenbergProduct
run lake build G2.GraphCoordinates G2.AlbertCoordinates G2.ChartNormalization
run lake build G2.ScalingNormalization G2.GraphBridge
run lake build
run python3 audit.py "$@"
