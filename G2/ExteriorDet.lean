import Std

/-!
§10.3. The graph basis of v(L) ⊕ w′(L) and its exterior square.
Indices start at 0. A size n matrix is read on the square [0,n)².
-/
namespace G2.ExteriorDet
open Lean.Grind
set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R]
abbrev Mat (R : Type) := Nat → Nat → R
def addTerms : Nat → (Nat → R) → R
  | 0, _ => 0
  | n+1, f => addTerms n f + f n

theorem sum_zero (n : Nat) (f : Nat → R) (hf : ∀ i, i < n → f i = 0) :
    addTerms n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [addTerms, ih (fun i hi => hf i (by omega)), hf n (by omega), Semiring.add_zero]

/-- Remove row 0 and column k. -/
def minor (A : Mat R) (k : Nat) : Mat R :=
  fun i j => A (i+1) (if j < k then j else j+1)

/-- Expansion along row 0. The first summand is split off explicitly. -/
def determinant : Nat → Mat R → R
  | 0, _ => 1
  | n+1, A =>
    A 0 0 * determinant n (minor A 0) +
    addTerms n (fun j => (-1 : R)^(j+1) * A 0 (j+1) * determinant n (minor A (j+1)))

def unitLower (n : Nat) (A : Mat R) :=
  (∀ i, i < n → A i i = 1) ∧ (∀ i j, i < j → j < n → A i j = 0)

theorem det_lower (n : Nat) (A : Mat R) (h : unitLower n A) :
    determinant n A = 1 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have low : unitLower n (minor A 0) := by
      constructor
      · intro i hi
        simpa [minor] using h.1 (i+1) (by omega)
      · intro i j hij hj
        simpa [minor] using h.2 (i+1) (j+1) (by omega) (by omega)
    rw [determinant, h.1 0 (by omega), ih _ low, Semiring.one_mul, sum_zero, Semiring.add_zero]
    intro j hj
    rw [h.2 0 (j+1) (by omega) (by omega), Semiring.mul_zero, Semiring.zero_mul]

abbrev Plane (R : Type) := Fin 3 → Fin 3 → R

def graph (P : Plane R) : Mat R := fun i j =>
  if i = j then 1 else
  if h : 3 ≤ i ∧ i < 6 ∧ j < 3 then P ⟨i-3,by omega⟩ ⟨j,h.2.2⟩ else 0

theorem graph_lower (P : Plane R) : unitLower 6 (graph P) := by
  constructor
  · intro i _
    simp [graph]
  · intro i j hij _
    simp [graph, Nat.ne_of_lt hij]
    intro h
    omega

theorem graph_det (P : Plane R) : determinant 6 (graph P) = 1 :=
  det_lower 6 _ (graph_lower P)

def pairs := (List.range 6).flatMap fun i =>
  ((List.range 6).filter (fun j => i < j)).map fun j => (i,j)
def ix (i : Nat) := pairs.getD i (0,0)
theorem positions :
    pairs.length = 15 ∧ (pairs.take 12).all (fun p => p.1 < 3) = true ∧
    pairs.drop 12 = [(3,4),(3,5),(4,5)] ∧
    (∀ i : Fin 15, (ix i).1 < (ix i).2 ∧ (ix i).2 < 6) ∧
    (∀ i j : Fin 15, i < j →
      (ix i).1 < (ix j).1 ∨ ((ix i).1 = (ix j).1 ∧ (ix i).2 < (ix j).2)) := by
  decide +kernel

/-- Each entry is the coefficient of the indicated row pair in the
    exterior product of the two columns, including the alternating sign. -/
def wedgeMatrix (A : Mat R) : Mat R := fun i j =>
  A (ix i).1 (ix j).1 * A (ix i).2 (ix j).2 -
  A (ix i).1 (ix j).2 * A (ix i).2 (ix j).1

theorem wedge_lower (A : Mat R) (h : unitLower 6 A) :
    unitLower 15 (wedgeMatrix A) := by
  obtain ⟨_,_,_,valid,ordered⟩ := positions
  constructor
  · intro i hi
    have vi : (ix i).1 < (ix i).2 ∧ (ix i).2 < 6 := valid ⟨i,hi⟩
    unfold wedgeMatrix
    rw [h.1 (ix i).1 (by omega), h.1 _ vi.2, h.2 _ _ vi.1 vi.2]
    grind
  · intro i j hij hj
    have vj : (ix j).1 < (ix j).2 ∧ (ix j).2 < 6 := valid ⟨j,hj⟩
    have lex : (ix i).1 < (ix j).1 ∨ ((ix i).1 = (ix j).1 ∧ (ix i).2 < (ix j).2) :=
      ordered ⟨i,by omega⟩ ⟨j,hj⟩ hij
    unfold wedgeMatrix
    rw [h.2 (ix i).1 (ix j).2 (by omega) vj.2]
    cases lex with
    | inl hlt => rw [h.2 _ _ hlt (by omega)]; grind
    | inr heq => rw [h.2 _ _ heq.2 vj.2]; grind

theorem exterior_det (P : Plane R) : determinant 15 (wedgeMatrix (graph P)) = 1 :=
  det_lower 15 _ (wedge_lower _ (graph_lower P))

end G2.ExteriorDet
