import G2.RootGroupRelations
import G2.Frequency
/-! Full parameter comparison for the three commuting roots in the
frequency packet, on the entire even half-spin basis. -/
namespace G2.Pin.SpinPacket
open G2.Pin G2.Spin G2.Pin.RootGroup Lean.Grind
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def spinWord : List (X × Param) := (List.range 3).map fun i => (G2.Pin.A i,t)
def dualTerm (b : Blade) (i : Nat) : RootGroup.Poly :=
  let q := dual b
  if q.1 = 0 then [] else [mono (.root q.2) i 0 q.1]
def oppWord : List (X × Param) := (List.range 3).map fun i => (opp (G2.Pin.A i),t)
def contract (i : Nat) (b : Blade) := iota i (iota (i+3) b)
def exterior (i : Nat) (b : Blade) := G2.Spin.eps (i+3) (G2.Spin.eps i b)
def spinExp (op : Nat → Blade → Blade) (b : Blade) : RootGroup.Poly :=
  (List.range 8).flatMap fun m => dualTerm ((bits m).foldr op b) (bits m).length
def check (b : Blade) := equalPoly (wordN spinWord (dualTerm b 0)) (spinExp contract b)
  && equalPoly (wordN oppWord (dualTerm b 0)) (spinExp exterior b)
theorem allSpinColumns : (Switch.evenBasis.all check) = true := by decide +kernel

theorem spinPacketCompatibility {R : Type} [CommRing R] (v : Slot → R) (x y : R)
    (b : Blade) (hb : b ∈ Switch.evenBasis) :
    eval v x y (wordN spinWord (dualTerm b 0)) = eval v x y (spinExp contract b) ∧
    eval v x y (wordN oppWord (dualTerm b 0)) = eval v x y (spinExp exterior b) := by
  have h := List.all_eq_true.mp allSpinColumns b hb
  simp only [check,Bool.and_eq_true] at h
  exact ⟨sound v x y _ _ h.1,sound v x y _ _ h.2⟩
end G2.Pin.SpinPacket
