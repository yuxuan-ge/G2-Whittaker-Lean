import G2.TransportRadical

/-! Signed algebraic density at the standard plane. We keep the two
invariance assumptions explicit and deduce the ratio for every unit
determinant, using the actual action and its computed determinants. -/
namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

def flagJac (g h : M R) (s t : R) :=
  (jac4 (leftRight h (invM g t)) * jac3 (symAction (invM (adj g) t) (det h))) *
    (jac4 (leftRight g (invM h s)) * (det g*s))

theorem identity_flag (A : M R) :
    leftRight A (invM (sc 1) 1) (sc 1) = A ∧ (1:R) * det (sc 1) = 1 := by
  cases A
  simp [leftRight,mul,invM,sc,sm,adj,det,AddCommGroup.sub_eq_add_neg]

theorem flag_origin_transport (A : M R) (t : R) (ht : t * det A = 1) :
    (det A)^2 * flagJac A (sc 1) 1 t = 1 := by
  obtain ⟨ha,hi⟩ := identity_flag A
  have h := (flag_density_transport A (sc 1) (sc 1) 1 t hi ht).2.2.1
  rw [ha] at h
  unfold flagJac
  rw [h]
  have hu : det (sc (1:R)) = 1 := by simpa using hi
  rw [hu]
  grind only

theorem flag_ratio (ρ : M R → R → R) (hn : ρ (sc 1) 0 = 1)
    (hu : ∀ A V C c, tr C = -det V → ρ A (c + tr (mul V (adj A))) = ρ A c)
    (hl : ∀ g h A c s t, s * det h = 1 → t * det g = 1 →
       ρ (leftRight g (invM h s) A) (det g*s*c) * flagJac g h s t = ρ A c)
    (A : M R) (c t : R) (ht : t * det A = 1) :
    ρ A c = det A^2 := by
  obtain ⟨_,hi⟩ := identity_flag A
  have hp := hl A (sc 1) (sc 1) 0 1 t hi ht
  rw [(identity_flag A).1,Semiring.mul_zero,hn] at hp
  let V := mul (traceLift (t*c)) A
  obtain ⟨hv,hc⟩ := translate_onto A t c ht
  have he := hu A V (traceLift (-det V)) 0 hc
  dsimp only [V] at he
  rw [hv,AddCommMonoid.zero_add] at he
  rw [he]
  have hq := flag_origin_transport A t ht
  calc
    ρ A 0 = ρ A 0 * 1 := (Semiring.mul_one _).symm
    _ = ρ A 0 * (det A^2 * flagJac A (sc 1) 1 t) := by rw [hq]
    _ = det A^2 * (ρ A 0 * flagJac A (sc 1) 1 t) := by grind only
    _ = det A^2 := by rw [hp,Semiring.mul_one]

end G2.Density
