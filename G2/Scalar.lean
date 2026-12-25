import Std

/-! The finite scalar argument at the end of §10.4.
The first n indices enumerate the finite set of places. Test types can vary
with the index. No topology, linearity or nontriviality of the tests is built in.
-/
namespace G2.Scalar
open Lean.Grind
variable {K : Type} [Field K] {X : Nat → Type}

def prod (f : Nat → K) : Nat → K
  | 0 => 1
  | n+1 => prod f n * f n

def values (F : (i : Nat) → X i → K) (a : ∀ i, X i) (i : Nat) := F i (a i)

def vary (a : ∀ i, X i) (j : Nat) (x : X j) (i : Nat) : X i :=
  if h : j = i then h ▸ x else a i

theorem productExt (n : Nat) (f g : Nat → K) (h : ∀ i, i < n → f i = g i) :
    prod f n = prod g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod, prod, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem productMul (n : Nat) (f g : Nat → K) :
    prod (fun i => f i * g i) n = prod f n * prod g n := by
  induction n with
  | zero => exact (Semiring.one_mul (1:K)).symm
  | succ n ih =>
    simp only [prod, ih]
    grind only

theorem factorNe (n : Nat) (f : Nat → K) (h : prod f n ≠ 0)
    (j : Nat) (hj : j < n) : f j ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod] at h
    by_cases h' : j = n
    · subst j
      intro e
      exact h (by rw [e, Semiring.mul_zero])
    · exact ih (fun e => h (by rw [e, Semiring.zero_mul])) (by omega)

theorem changeOne (n : Nat) (F : (i : Nat) → X i → K) (a : ∀ i, X i)
    (j : Nat) (x : X j) (hj : j < n) :
    prod (values F (vary a j x)) n * F j (a j) = prod (values F a) n * F j x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod, prod]
    by_cases h : j = n
    · subst j
      have he : prod (values F (vary a n x)) n = prod (values F a) n := by
        apply productExt
        intro i hi
        simp [values, vary, show n ≠ i by omega]
      rw [he]
      simp only [values, vary]
      grind only
    · have he : values F (vary a j x) n = values F a n := by simp [values, vary, h]
      rw [he]
      have hs := ih (by omega)
      grind only

theorem cancelLeft (p a b : K) (hp : p ≠ 0) (he : p*a = p*b) : a = b := by
  have hh := congrArg (fun x => p⁻¹*x) he
  simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hp, Semiring.one_mul] using hh

def ratio (F G : (i : Nat) → X i → K) (a : ∀ i, X i) (j : Nat) :=
  F j (a j) / G j (a j)

/-- The common nonzero scalar has already been cancelled. -/
theorem localRatio (n : Nat) (F G : (i : Nat) → X i → K)
    (h : ∀ b, prod (values F b) n = prod (values G b) n)
    (a : ∀ i, X i) (ha : prod (values F a) n ≠ 0)
    (j : Nat) (hj : j < n) (x : X j) :
    F j x = ratio F G a j * G j x := by
  have hv : G j (a j) ≠ 0 := factorNe n (values G a) (by rw [← h a]; exact ha) j hj
  have u := changeOne n F a j x hj
  rw [h (vary a j x)] at u
  have v := changeOne n G a j x hj
  rw [← h a] at v
  have he : F j x * G j (a j) = G j x * F j (a j) := by
    apply cancelLeft (prod (values F a) n) _ _ ha
    rw [← Semiring.mul_assoc, ← u, ← Semiring.mul_assoc (prod (values F a) n), ← v]
    grind only
  apply cancelLeft (G j (a j)) _ _ hv
  unfold ratio
  rw [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hv
  grind only

/-- Both sides have one common scalar c. The premise on a implies c ≠ 0.
    The last implication in the local conclusions handles a common
    spherical value, in particular Fⱼ(aⱼ) = Gⱼ(aⱼ) = 1. -/
theorem finiteTensor (n : Nat) (F G : (i : Nat) → X i → K) (c : K)
    (h : ∀ b, c * prod (values F b) n = c * prod (values G b) n)
    (a : ∀ i, X i) (ha : c * prod (values F a) n ≠ 0) :
    (∀ j, j < n → F j (a j) ≠ 0 ∧ G j (a j) ≠ 0 ∧
       (∀ x, F j x = ratio F G a j * G j x) ∧
       (F j (a j) = G j (a j) → ratio F G a j = 1)) ∧
    prod (ratio F G a) n = 1 := by
  have hc : c ≠ 0 := fun e => ha (by rw [e, Semiring.zero_mul])
  have hp : prod (values F a) n ≠ 0 := fun e => ha (by rw [e, Semiring.mul_zero])
  have he : ∀ b, prod (values F b) n = prod (values G b) n :=
    fun b => cancelLeft c _ _ hc (h b)
  have hq : prod (values G a) n ≠ 0 := by rw [← he a]; exact hp
  have hl := localRatio n F G he a hp
  constructor
  · intro j hj
    have hv : G j (a j) ≠ 0 := factorNe n (values G a) hq j hj
    refine ⟨factorNe n (values F a) hp j hj, hv, hl j hj, ?_⟩
    intro hsame
    unfold ratio
    rw [hsame, Field.div_eq_mul_inv, Field.mul_inv_cancel hv]
  · have hh : prod (fun i => ratio F G a i * values G a i) n = prod (values F a) n :=
      productExt _ _ _ (fun i hi => (hl i hi (a i)).symm)
    rw [productMul, he a] at hh
    apply cancelLeft (prod (values G a) n) _ _ hq
    rw [CommSemiring.mul_comm, hh, Semiring.mul_one]

end G2.Scalar
