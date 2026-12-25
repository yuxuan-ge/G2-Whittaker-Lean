import G2.Pencil
import G2.Relative
import G2.Shared
import G2.PinLaws

/-! A4/B. Eliminate the handwritten vacuum coefficients from the input
by evaluating the raw brackets for the actual three positive powers.
Keep algebraic purity and the stabilizer tests explicit. -/
namespace G2.Pin
open Lean.Grind
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

variable {R : Type} [CommRing R]
theorem pinnedCoefficients (P : Coord.M R) (b c : Coord.V R) :
    let a := Pencil.read direct P b c
    (a 0,a 1,a 2,a 3) = (-1,Pure.traceP P,-Pure.quad P b c,Pure.cubic P b c) := by
  have hp := adjointToGraph.2
  rw [Pencil.expand] at hp
  dsimp only
  rw [Pencil.permRead _ _ hp P b c 0,Pencil.permRead _ _ hp P b c 1,
      Pencil.permRead _ _ hp P b c 2,Pencil.permRead _ _ hp P b c 3,
      Pencil.degree0,Pencil.degree1,Pencil.degree2,Pencil.degree3]

def vacuumAt (P : Coord.M R) (b c : Coord.V R) :=
  let a := Pencil.read direct P b c
  (a 0,a 1,a 2,a 3) = (-1,0,0,0)
theorem vacuumAtIff (P : Coord.M R) (b c : Coord.V R) :
    vacuumAt P b c ↔ Pure.moments P b c := by
  unfold vacuumAt
  have h := pinnedCoefficients P b c
  dsimp only at *
  rw [h]
  simp only [Pure.moments,Prod.mk.injEq]
  grind

theorem cubeFromBrackets (P : Coord.M R) (b c : Coord.V R) (h : vacuumAt P b c)
    (x : Pure.W R) :
    Pure.act P b c (Pure.act P b c (Pure.act P b c x)) = Pure.zeroW :=
  Pure.cubeZero P b c ((vacuumAtIff P b c).mp h) x

variable {K : Type} [Field K]
def rawRows (F : Entry.Even K) :=
  Chart.applyRows pinnedRows (Line.columns F) = (Entry.z,Entry.z)
def rawMoments (F : Entry.Even K) :=
  vacuumAt (Line.first F) (Line.top F) (Line.bottom F)

theorem exactRestrictions (F : Entry.Even K) (h : Rank.pure F) (ha : ∀ u, Entry.f2 F u u = 0) :
    (rawRows F ∧ rawMoments F) ↔
    (Entry.readX F = Entry.standard (Line.first F) (Line.top F) Entry.z ∧ Pure.nil (Line.first F)) := by
  unfold rawRows rawMoments
  rw [degreeFiveTest.1,vacuumAtIff]
  exact Chart.restrictions F h ha

theorem exactSlice (F : Entry.Even K) (h : Rank.pure F) (ha : ∀ u, Entry.f2 F u u = 0) :
    (rawRows F ∧ rawMoments F ∧ Chart.tests (Line.first F)) ↔
    (∃ r, Entry.readX F = Entry.standard (Coord.sliceP 1 r 1) (Line.top F) Entry.z) := by
  unfold rawRows rawMoments
  rw [vacuumAtIff]
  exact pinnedSlice F h ha

/-- Linear extension of the direct raw mixed brackets *and* the
independent contraction computation to the same octonion entries. -/
theorem rawMixedLinear (z : Int → R) (u : Nat → R) (v : Spin.Pair × Bool → R)
    (pos : Bool) (r : Spin.Pair) (hr : r ∈ Spin.Q.rows) :
    let o := Albert.total z u v (fun l j =>
      Albert.entry j.1 (Albert.deriv pos l (Albert.elem (!pos) j.2)) r)
    Albert.total z u v (fun l j => rawMixed pos l j.1 j.2 r) = o ∧
    o = Albert.total z u v (fun l j =>
      Albert.oppositeCoeff pos l (Albert.blade j.1 (!pos) j.2) r) := by
  refine ⟨?_,Albert.mixedLinear z u v pos r hr⟩
  have h : mixedCheck pos = true := by
    cases pos
    · exact mixedToAlbert.2
    · exact mixedToAlbert.1
  unfold Albert.total
  refine congrArg (fun xs : List R => xs.foldr (· + ·) 0) (List.map_congr_left ?_)
  intro l hl
  refine congrArg (fun xs : List R => xs.foldr (· + ·) 0) (List.map_congr_left ?_)
  rintro ⟨p,s⟩ hj
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h l hl) (p,s) hj
  exact congrArg (fun i => u l * v (p,s) * z i) (eq_of_beq (List.all_eq_true.mp hc r hr))

end G2.Pin
