import G2.AlbertPackets
/-! Extend the entry comparison to the full 27-dimensional module. -/
namespace G2.Pin.AlbertPackets
open Lean.Grind G2.Pin G2.Pin.RootGroup
set_option maxHeartbeats 12000000
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

theorem diagEval (v : Slot → R) (x y : R) (i : Nat) :
    eval v x y (encodeDiag i) = rootValue v (diagRoot i) := by
  simp [encodeDiag,encodeRoot,mono,eval,evalTerm,weight,rootValue,Semiring.pow_zero]
  grind

theorem diagCompatibility (v : Slot → R) (x : R) (l : Nat) (hl : l ∈ G2.Oct.ys)
    (i : Nat) (hi : i ∈ List.range 3) :
    rootValue (actOnFunctional v l x) (diagRoot i) = rootValue v (diagRoot i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp diagonalColumns l hl) i hi
  have e := sound v x 0 _ _ h
  change eval v x 0 (wordN (packetWord l) (encodeDiag i)) =
    eval v x 0 (encodeDiag i) at e
  rw [wordFold,diagEval,diagEval] at e
  exact e

structure J27 (R : Type) where
  d₀ : R
  d₁ : R
  d₂ : R
  b₀₁ : G2.Oct.O R
  b₀₂ : G2.Oct.O R
  b₁₂ : G2.Oct.O R

def value27 (v : Slot → R) (j : J27 R) : R :=
  j.d₀ * rootValue v (diagRoot 0) +
  j.d₁ * rootValue v (diagRoot 1) +
  j.d₂ * rootValue v (diagRoot 2) +
  value v (0,1) j.b₀₁ + value v (0,2) j.b₀₂ + value v (1,2) j.b₁₂
def packetAction (l : Nat) (x : R) (j : J27 R) : J27 R :=
  ⟨j.d₀,j.d₁,j.d₂,G2.Oct.expY l x j.b₀₁,G2.Oct.expY l x j.b₀₂,G2.Oct.expY l x j.b₁₂⟩

/-- Equality on every vector of the full Albert translation module,
tested against an arbitrary functional on the adjoint root slots. -/
theorem full27Compatibility (v : Slot → R) (x : R) (l : Nat) (hl : l ∈ G2.Oct.ys)
    (j : J27 R) :
    value27 (actOnFunctional v l x) j = value27 v (packetAction l x j) := by
  unfold value27 packetAction
  rw [diagCompatibility v x l hl 0 (by decide),
      diagCompatibility v x l hl 1 (by decide),
      diagCompatibility v x l hl 2 (by decide),
      fullEntryCompatibility v x l hl (0,1) (by decide),
      fullEntryCompatibility v x l hl (0,2) (by decide),
      fullEntryCompatibility v x l hl (1,2) (by decide)]
end G2.Pin.AlbertPackets
