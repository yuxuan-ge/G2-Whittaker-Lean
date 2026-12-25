import G2.RootGroupAction
namespace G2.Pin.RootGroup
open G2.Pin
open G2.Spin (Blade Pair p4 pairs)
open Lean.Grind
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

-- Compare integral exponentials on all monomial vectors in the actual
-- e-polarization, not merely on its lowest vector.
def spinMonomial (b : Blade) (i : Nat) : Poly :=
  let x := eImage b
  if x.1 = 0 then [] else [mono (.root x.2) i 0 x.1]

def spinGroupTest (p : Pair) (b : Blade) : Bool :=
  equalPoly (rootOp (U p) t (spinMonomial b 0))
     (spinMonomial b 0 ++ spinMonomial (G2.Spin.up p b) 1) &&
  equalPoly (rootOp (opp (U p)) t (spinMonomial b 0))
     (spinMonomial b 0 ++ spinMonomial (G2.Spin.down p b) 1)

theorem spinRootGroups : (p4.all fun p => evens.all (spinGroupTest p)) = true := by
  decide +kernel

section Action
variable {R : Type} [CommRing R]
theorem spinGroupCompatibility (v : Slot → R) (x y : R) (p : Pair) (hp : p ∈ p4)
    (b : Blade) (hb : b ∈ evens) :
    eval v x y (rootOp (U p) t (spinMonomial b 0)) =
      eval v x y (spinMonomial b 0 ++ spinMonomial (G2.Spin.up p b) 1) ∧
    eval v x y (rootOp (opp (U p)) t (spinMonomial b 0)) =
      eval v x y (spinMonomial b 0 ++ spinMonomial (G2.Spin.down p b) 1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp spinRootGroups p hp) b hb
  simp only [spinGroupTest,Bool.and_eq_true] at h
  exact ⟨sound v x y _ _ h.1,sound v x y _ _ h.2⟩
end Action
end G2.Pin.RootGroup
