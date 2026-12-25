import G2.AlbertPacketsFull
import G2.OctGroup
import G2.SpinPacketGroup
/-! Compatibility of the explicitly pinned transformations, on arbitrary
Albert vectors and arbitrary finite linear combinations of spin basis
vectors. This is not a construction of the analytic minimal representation. -/
namespace G2.Pin.ModelAction
open Lean.Grind G2.Pin G2.Pin.RootGroup
open G2.Pin.AlbertPackets G2.Pin.SpinPacket
set_option maxHeartbeats 10000000
variable {R : Type} [CommRing R]

theorem samePacket : packetWord 1 = spinWord := by rfl

theorem albertAdd (l : Nat) (x y : R) (j : J27 R) :
    packetAction l x (packetAction l y j) = packetAction l (x+y) j := by
  cases j
  simp only [packetAction,G2.Oct.expAdditiveAll]
theorem albertUnit (l : Nat) (j : J27 R) : packetAction l 0 j = j := by
  cases j
  simp only [packetAction,G2.Oct.expUnit]
theorem albertInverse (l : Nat) (x : R) (j : J27 R) :
    packetAction l (-x) (packetAction l x j) = j := by
  rw [albertAdd,show (-x)+x=0 from by grind,albertUnit]

def spinSum (v : Slot → R) (x y : R)
    (L : List (G2.Spin.Blade × R)) (P : G2.Spin.Blade → RootGroup.Poly) : R :=
  L.foldr (fun (b,c) a => c * eval v x y (P b) + a) 0

theorem spinLinearCombination (v : Slot → R) (x y : R)
    (L : List (G2.Spin.Blade × R)) (h : ∀ p ∈ L, p.1 ∈ G2.Switch.evenBasis) :
    spinSum v x y L (fun b => wordN spinWord (dualTerm b 0)) =
      spinSum v x y L (spinExp contract) ∧
    spinSum v x y L (fun b => wordN oppWord (dualTerm b 0)) =
      spinSum v x y L (spinExp exterior) := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rcases p with ⟨b,c⟩
    have hb := h (b,c) (by simp)
    have ht : ∀ p ∈ ps, p.1 ∈ G2.Switch.evenBasis := fun p hp => h p (by simp [hp])
    have hh := spinPacketCompatibility v x y b hb
    have hi := ih ht
    simp only [spinSum,List.foldr_cons] at *
    rw [hh.1,hh.2,hi.1,hi.2]
    exact ⟨rfl,rfl⟩

/-- The same pinned word acts in the Albert coordinate model and in
the switched exterior model. Both identities use one arbitrary adjoint
coordinate functional and one scalar parameter. -/
theorem simultaneousCompatibility (v : Slot → R) (x : R) (j : J27 R)
    (L : List (G2.Spin.Blade × R)) (h : ∀ p ∈ L, p.1 ∈ G2.Switch.evenBasis) :
    value27 (actOnFunctional v 1 x) j = value27 v (packetAction 1 x j) ∧
    spinSum v x 0 L (fun b => wordN (packetWord 1) (dualTerm b 0)) =
      spinSum v x 0 L (spinExp contract) := by
  constructor
  · exact full27Compatibility v x 1 (by decide) j
  · rw [samePacket]
    exact (spinLinearCombination v x 0 L h).1

/-- Transport through arbitrary finite words in the six named packet
families; the order on the right is the contravariant evaluation order. -/
theorem albertWord (v : Slot → R) (j : J27 R) (L : List (Nat × R))
    (h : ∀ p ∈ L, p.1 ∈ G2.Oct.ys) :
    value27 (L.foldl (fun f p => actOnFunctional f p.1 p.2) v) j =
      value27 v (L.foldr (fun p a => packetAction p.1 p.2 a) j) := by
  induction L generalizing v j with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ∈ G2.Oct.ys := fun q hq => h q (by simp [hq])
    simp only [List.foldl_cons,List.foldr_cons]
    rw [ih _ _ ht,full27Compatibility _ _ _ hp]
end G2.Pin.ModelAction
