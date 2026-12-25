import G2.Frequency
import G2.Exchange
import G2.PureResult

/-! A3/B1. The action on the dual and the six degree-five tests. -/
namespace G2.Pin
open G2.Spin
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
/-- On graph forms, a *negative e-pair* acts by minus ordered wedge.
The plus root on the module and the minus root on the frequency are
compared at the Lie algebra level on every basis vector. -/
theorem graphPairs :
    (pairs.all fun p => evens.all fun b =>
      act (U p) (eImage b) == eImage (up p b) &&
      act (opp (U p)) (eImage b) == eImage (down p b) &&
      act (opp (U p)) (dual b) == dual (scale (-1) (up p b)) &&
      act (U p) (dual b) == dual (scale (-1) (down p b))) = true := by
  decide +kernel

theorem frequencyBasis :
    (evens.all fun b => evens.all fun c =>
      pair (eImage b) (dual c) ==
        (if b.2 == c.2 then (-1 : Int) else 0)) = true ∧
    (pairs.all fun p => pairs.all fun q =>
      pair (G p) (dual (up q vac)) == (if p = q then -1 else 0)) = true := by
  decide +kernel


def pinnedRows := Switch.rows.map fun b =>
  Switch.degreeOne.map fun c => pair (image b) (dual c)
theorem degreeFiveTest :
    pinnedRows = Chart.table ∧
    (Switch.evenBasis.all fun c => Switch.degreeOne.contains c ||
      Switch.rows.all fun b => pair (image b) (dual c) == 0) = true := by
  decide +kernel

theorem pinnedSlice {K : Type} [Lean.Grind.Field K] (F : Entry.Even K)
    (h : Rank.pure F) (ha : ∀ u, Entry.f2 F u u = 0) :
    (Chart.applyRows pinnedRows (Line.columns F) = (Entry.z,Entry.z) ∧
      Chart.vacuum F ∧ Chart.tests (Line.first F)) ↔
    (∃ r, Entry.readX F = Entry.standard (Coord.sliceP 1 r 1) (Line.top F) Entry.z) := by
  rw [degreeFiveTest.1]
  exact Chart.finalSlice F h ha
end G2.Pin
