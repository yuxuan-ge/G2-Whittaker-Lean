import G2.GraphCoordinates
import G2.ScalingNormalization
import G2.RootGroupSpin

/-! Connect the actual graph character to the finite coordinate module,
and recover the fifteen independent graph entries from the root word. -/
namespace G2.Pin.GraphBridge
open G2.Pin G2.Spin G2.Pin.RootGroup G2.Pin.GraphCoordinates Lean.Grind
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem graphRoots : (pairs.all fun p => decide
    (dot (opp (U p)).2 (opp (U p)).2 = 2)) = true := by decide +kernel

theorem graphTestRoots : (evens.all fun b => decide
    (dot (eImage b).2 (eImage b).2 = 2)) = true := by decide +kernel

theorem degreeTwoBasis : (pairs.all fun p => evens.contains (up p vac)) = true := by decide +kernel

noncomputable section
variable {R : Type} [CommRing R]
local instance graphBridgeCast : IntCast R := Ring.intCast

def actedF (z : Nat → R) (L : List Pair) (v : Coord R) :=
  L.foldl (fun f p => actF (opp (U p)) (-z (label p)) f) v

theorem actedRestrict (z : Nat → R) (L : List Pair) (v : Slot → R)
    (h : ∀ p ∈ L, p ∈ pairs) :
    actedF z L (restrict v) = restrict (acted z L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hr := _root_.of_decide_eq_true (List.all_eq_true.mp graphRoots p (h p (by simp)))
    change actedF z ps (actF (opp (U p)) (-z (label p)) (restrict v)) = _
    rw [actRestrictNorm _ hr,ih _ (fun q hq => h q (by simp [hq]))]
    rfl

def slotOf (b : Blade) (hb : b ∈ evens) : ValidSlot :=
  ⟨.root (eImage b).2,(rootSlot _).mpr ((normTwo _).mp
      (of_decide_eq_true (List.all_eq_true.mp graphTestRoots b hb)))⟩

theorem evaluatedRaw (z : Nat → R) (b : Blade) :
    (Int.cast (eImage b).1 : R) *
      acted z pairs (vacuumFunctional R) (.root (eImage b).2) =
      evalPoly z (rawFrequency b) := by
  have h := vacuumProjection z (rootWord pairs (initial b))
  change _ = evalPoly z (rawFrequency b) at h
  rw [wordEval] at h
  simp only [initial,evaluate,List.foldr_cons,List.foldr_nil,GraphCoordinates.weight,monVal] at h
  grind

theorem graphOnActualSlots (z : Nat → R) (b : Blade) (hb : b ∈ evens) :
    (Int.cast (eImage b).1 : R) *
      actedF z pairs (restrict (vacuumFunctional R)) (slotOf b hb) =
      evalPoly z (exteriorFrequency b) := by
  rw [actedRestrict z pairs _ (fun _ h => h)]
  exact graphCharacter z b hb

theorem graphLeading (z : Nat → R) :
    (Int.cast (eImage vac).1 : R) *
      acted z pairs (vacuumFunctional R) (.root (eImage vac).2) = -1 := by
  rw [evaluatedRaw,vacuumAndDegreeTwo.1]
  simp [evalPoly,evalMono,Ring.intCast_neg]
  grind

theorem graphEntry (z : Nat → R) (p : Pair) (hp : p ∈ pairs) :
    (Int.cast (G p).1 : R) *
      acted z pairs (vacuumFunctional R) (.root (G p).2) = z (label p) := by
  have hc : (pairs.all fun q => decide (G q = eImage (up q vac))) = true := by decide +kernel
  have hr : G p = eImage (up p vac) := of_decide_eq_true (List.all_eq_true.mp hc p hp)
  rw [hr,evaluatedRaw,eq_of_beq (List.all_eq_true.mp vacuumAndDegreeTwo.2 p hp)]
  simp [evalPoly,evalMono]
  grind

end
end G2.Pin.GraphBridge
