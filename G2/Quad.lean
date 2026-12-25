import G2.Density

namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

/- Lemma 12.4, first at the standard two-plane. -/
def fiber (A : M R) (c : R) := sym (sc 0) A c (sc 0) 0 0
def topCorner (d : R) := fiber (sc 0) d
def unip (V C : M R) : B R :=
  ⟨sc 1,V,C, sc 0,sc 1,neg (adj V), sc 0,sc 0,sc 1⟩
def diag (A H D : M R) : B R :=
  ⟨A,sc 0,sc 0, sc 0,H,sc 0, sc 0,sc 0,D⟩

theorem square (A : M R) (c : R) :
    mm (fiber A c) (fiber A c) = topCorner (det A) := by
  simp [mm,fiber,sym,topCorner,det,sc,dot,add,mul,adj]
  all_goals repeat' apply And.intro
  all_goals grind

theorem translate (A V C : M R) (c : R) :
    mm (unip V C) (fiber A c) =
    mm (fiber A (c + tr (mul V (adj A)))) (unip V C) := by
  simp [mm,unip,fiber,sym,sc,dot,add,mul,adj,tr,neg]
  all_goals repeat' apply And.intro
  all_goals grind

theorem unip_symplectic (V C : M R) (h : tr C = -det V) :
    mm (mm (trans (unip V C)) gram) (unip V C) = gram := by
  simp [mm,trans,unip,gram,J₂,sc,dot,add,mul,tp,adj,neg,det,tr] at *
  all_goals repeat' apply And.intro
  all_goals grind

theorem translate_onto (A : M R) (s t : R) (h : s * det A = 1) :
    let V := mul (traceLift (s*t)) A
    tr (mul V (adj A)) = t ∧ tr (traceLift (-det V)) = -det V := by
  simp [traceLift,tr,mul,adj,det] at *
  all_goals grind

/-- Cramer's rule with an explicit inverse determinant. -/
def invM (A : M R) (s : R) := sm s (adj A)
theorem invM_works (A : M R) (s : R) (h : s * det A = 1) :
    mul A (invM A s) = sc 1 ∧ mul (invM A s) A = sc 1 := by
  simp [invM,det,sc,adj,sm,mul] at *
  all_goals repeat' apply And.intro
  all_goals grind

/-- Ordered triples are columns. -/
def vol (u v w : R × R × R) :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1)
  - u.2.1 * (v.1*w.2.2 - v.2.2*w.1)
  + u.2.2 * (v.1*w.2.1 - v.2.1*w.1)
def abc (A : M R) := (A.a,A.b,A.c)
def abd (A : M R) := (A.a,A.b,A.d)
def acd (A : M R) := (A.a,A.c,A.d)
def bcd (A : M R) := (A.b,A.c,A.d)
def vol4 (p q u v : M R) :=
  p.a * vol (bcd q) (bcd u) (bcd v)
  - p.b * vol (acd q) (acd u) (acd v)
  + p.c * vol (abd q) (abd u) (abd v)
  - p.d * vol (abc q) (abc u) (abc v)
def jac4 (F : M R → M R) :=
  vol4 (F ⟨1,0,0,0⟩) (F ⟨0,1,0,0⟩) (F ⟨0,0,1,0⟩) (F ⟨0,0,0,1⟩)
def leftRight (g k A : M R) := mul (mul g A) k

theorem matrix_det (g k : M R) :
    jac4 (leftRight g k) = (det g * det k)^2 := by
  simp [jac4,leftRight,mul,det,vol4,vol,abc,abd,acd,bcd]
  grind

/-- Independent entries 11,12,22 of a symmetric block.
    The middle basis vector is E12+E21, without a factor of 1/2. -/
def symAction (g : M R) (s x y z : R) :=
  abd (sm s (mul (mul g ⟨x,y,y,z⟩) (tp g)))
def jac3 (F : R → R → R → R × R × R) :=
  vol (F 1 0 0) (F 0 1 0) (F 0 0 1)
theorem symmetric_det (g : M R) (s : R) :
    jac3 (symAction g s) = (det g * s)^3 := by
  simp [jac3,symAction,mul,abd,sm,tp,vol,det]
  grind

def switchSide (x y z : R) := (z,-y,x)
theorem side_change (x y z : R) :
    abd (mul J₂ (tl x y z)) = (z,-x,-y) ∧
    abd (mul (tl x y z) J₂) = (-y,x,z) ∧
    switchSide z (-x) (-y) = (-y,x,z) ∧
    switchSide (-y) x z = (z,-x,-y) ∧
    jac3 (switchSide (R := R)) = 1 := by
  simp [jac3,switchSide,abd,mul,tl,J₂,vol]
  all_goals grind

/-- Conjugation on the top corner in symmetric coordinates C J₂. -/
theorem symmetric_action (g : M R) (s x y z : R) :
    let C := tl x y z
    let D := sm s (leftRight g (adj g) C)
    tr D = 0 ∧ abd (mul D J₂) = symAction g s (-y) x z := by
  simp [tr,tl,abd,J₂,leftRight,mul,adj,symAction,sm,tp]
  all_goals repeat' apply And.intro
  all_goals grind

theorem det_action (g k A : M R) :
    det (leftRight g k A) = (det g * det k) * det A := by
  simp [det,leftRight,mul]
  grind

theorem det_inv (h : M R) (s : R) (hs : s * det h = 1) :
    det (invM h s) = s := by
  simp [invM,sm,adj,det] at *
  grind

/-- s = (det h)⁻¹, r = (det g) s. The center acts on c by c ↦ rc. -/
theorem levi_jacobians (g h A : M R) (s : R) (hs : s * det h = 1) :
    let r := det g * s
    let F := leftRight g (invM h s)
    det (F A) = r * det A ∧ jac4 F = r^2 ∧ jac3 (symAction g s) = r^3 ∧
      jac4 F * r = r^3 ∧ jac4 F * jac3 (symAction g s) = r^5 := by
  simp [matrix_det,det_action,det_inv h s hs,symmetric_det]
  all_goals grind

/-- The algebraic balance of determinant powers, assuming the reciprocal
    base determinant u^5 supplied by duality. -/
theorem density_balance (r u d : R) (hu : r*u = 1) :
    (r*d)^2 * (u^5 * r^3) = d^2 ∧ d^2*d = d^3 := by
  grind

theorem levi_action (g h A : M R) (s t c : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    let D := diag g h (sm (det h) (invM (adj g) t))
    mm D (fiber A c) =
     mm (fiber (leftRight g (invM h s) A) (det g * s * c)) D := by
  simp [mm,diag,fiber,sym,leftRight,invM,sc,dot,add,mul,adj,sm,det] at *
  all_goals repeat' apply And.intro
  all_goals grind

/-- The particular conjugation in (12.3) with k_F suppressed.
    The right-hand matrices are inverse to the left-hand matrices. -/
theorem line_conjugation (A : M R) (s r : R) (hs : s * det A = 1) :
    let G := diag A (sc 1) (invM (adj A) s)
    let H := diag (invM A s) (sc 1) (adj A)
    let I := diag (sc 1) (sc 1) (sc 1)
    mm G H = I ∧ mm H G = I ∧
    mm (mm G (plus x0 (topCorner r))) H = fiber A (r * det A) := by
  simp [mm,diag,fiber,sym,x0,topCorner,plus,invM,sc,dot,add,mul,adj,sm,det] at *
  all_goals repeat' apply And.intro
  all_goals grind

/-- Difference quotient, inverse line substitution and Fourier sign:
    u = -s in ψ(-uc), with s = d⁻¹. -/
theorem line_change (d s r δ c : R) (h : s*d = 1) :
    (r+δ)*d - r*d = δ*d ∧
    (c*s)*d = c ∧ (r*d)*s = r ∧
    -(-s)*(r*d) = r ∧ d^2*d = d^3 := by
  grind

end G2.Density
