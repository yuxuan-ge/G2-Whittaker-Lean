import G2.PureCubic

/-! Reverse implication of the exact block criterion. Arbitrary vanishing
power, no Jordan form, no extraction of roots of the characteristic
polynomial, and no assumption that a chosen vector is cyclic. -/
namespace G2.Pure
open Lean.Grind G2.Coord
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable {K : Type} [Field K]

def nil (P : M K) : Prop := ∃ N, ∀ x, actionPow P N x = zeroV

theorem tailZero (P : M K) (h : nil P) (x : V K) :
    ∃ N, ∀ n, N ≤ n → actionPow P n x = zeroV := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk]
  clear hk hn n
  induction k with
  | zero => exact hN x
  | succ k ih =>
    change mv P (actionPow P (N+k) x) = zeroV
    rw [ih]
    simp only [zeroV,mv,dot,Prod.mk.injEq]
    grind

theorem backwards (f : Nat → V K) (hf : ∃ N, ∀ n, N ≤ n → f n = zeroV)
    (s : Nat) (step : ∀ k, s ≤ k → (∀ n, k < n → f n = zeroV) → f k = zeroV) :
    f s = zeroV := by
  obtain ⟨N,hN⟩ := hf
  induction N with
  | zero => exact hN s (Nat.zero_le _)
  | succ N ih =>
    by_cases he : s ≤ N
    · have h := step N he (fun n hn => hN n hn)
      exact ih (fun n hn => if he' : n = N then he' ▸ h else hN n (by omega))
    · exact hN s (by omega)

theorem recurrence (P : M K) (x : V K) (k : Nat) :
    actionPow P (k+3) x = combine (traceP P) (minors P) (det3 P)
      (actionPow P (k+2) x) (actionPow P (k+1) x) (actionPow P k x) :=
  cayley3 P (actionPow P k x)

theorem nilDet (P : M K) (h : nil P) : det3 P = 0 := by
  apply Classical.byContradiction
  intro hd
  have hi := Field.mul_inv_cancel hd
  let x : V K := (1,0,0)
  have he : actionPow P 0 x = zeroV := by
    apply backwards (fun k => actionPow P k x) (tailZero P h x) 0
    intro k _ hk
    have ht := recurrence P x k
    rw [hk (k+1) (by omega),hk (k+2) (by omega),hk (k+3) (by omega)] at ht
    generalize actionPow P k x = y at ht ⊢
    rcases y with ⟨a,b,c⟩
    simp only [combine,sub,smul,add,zeroV,Prod.mk.injEq] at ht ⊢
    grind
  exact Field.zero_ne_one (α := K) (congrArg Prod.fst he.symm)

theorem nilMinors (P : M K) (h : nil P) : minors P = 0 := by
  apply Classical.byContradiction
  intro hm
  have hi := Field.mul_inv_cancel hm
  have he (x : V K) : actionPow P 1 x = zeroV := by
    apply backwards (fun k => actionPow P k x) (tailZero P h x) 1
    intro k h1 hk
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    subst k
    have ht := recurrence P x j
    rw [hk (j+2) (by omega),hk (j+3) (by omega),nilDet P h] at ht
    generalize actionPow P (j+1) x = y at ht ⊢
    rcases y with ⟨a,b,c⟩
    simp only [combine,sub,smul,add,zeroV,Prod.mk.injEq] at ht ⊢
    grind
  have h1 := he (1,0,0)
  have h2 := he (0,1,0)
  have h3 := he (0,0,1)
  simp only [actionPow,mv,dot,zeroV,Prod.mk.injEq,minors] at h1 h2 h3 hm
  grind

theorem nilTrace (P : M K) (h : nil P) : traceP P = 0 := by
  apply Classical.byContradiction
  intro ht
  have hi := Field.mul_inv_cancel ht
  have he (x : V K) : actionPow P 2 x = zeroV := by
    apply backwards (fun k => actionPow P k x) (tailZero P h x) 2
    intro k h2 hk
    let j := k-2
    have hj : k = j+2 := by unfold j; omega
    have hv := recurrence P x j
    rw [hk (j+3) (by omega),nilDet P h,nilMinors P h,← hj] at hv
    generalize actionPow P k x = y at hv ⊢
    rcases y with ⟨a,b,c⟩
    simp only [combine,sub,smul,add,zeroV,Prod.mk.injEq] at hv ⊢
    grind
  have h1 := congrArg Prod.fst (he (1,0,0))
  have h2 := congrArg (fun v => v.2.1) (he (0,1,0))
  have h3 := congrArg (fun v => v.2.2) (he (0,0,1))
  have he2 := nilMinors P h
  have ht2 : (traceP P)^2 = 0 := by
    simp only [actionPow,mv,dot,zeroV,minors,traceP] at h1 h2 h3 he2 ⊢
    grind
  exact ht (Field.of_pow_eq_zero _ _ ht2)

theorem blockIffNil (P : M K) (b : V K) : moments P b zeroV ↔ nil P := by
  constructor
  · intro hm
    exact ⟨3,blockCube P b hm⟩
  · intro h
    obtain ⟨_,_,h₂,h₃,_⟩ := blockCoefficients P b 0
    exact ⟨nilTrace P h,h₂.trans (nilMinors P h),h₃.trans (nilDet P h)⟩

end G2.Pure
