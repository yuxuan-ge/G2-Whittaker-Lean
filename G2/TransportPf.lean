import G2.TransportNil

/-! Pfaffian transport by Newton identities and the actual conjugation.
The raw polynomial identities are integral. Recovering the coefficients
from traces here uses invertibility of 2 and 3. -/
namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

def eOne (X : B R) := tr X.aa + X.bb.a
def eTwo (X : B R) := det X.aa + X.bb.a*tr X.aa - X.ac.a * X.ca.a - tr (mul X.ab X.ba)
def eThree (X : B R) := -pf6 (mm gram X)

theorem pf_coefficients (A V : M R) (c : R) (D : M R) (e f T : R) :
    let X := sym A V c D e f
    pf6 (pencil T X) = pf6 (gram : B R) *
      (T^3 - eOne X * T^2 + eTwo X * T - eThree X) := by
  rw [pf_unit]
  simp [pf6,pf4,pencil,eOne,eTwo,eThree,gram,J₂,sym,mm,dot,diff,det,
    adj,sub,neg,mul,sc,add,tr]
  grind only

theorem newton_three (A V : M R) (c : R) (D : M R) (e f : R) :
    let X := sym A V c D e f
    rawTrace X X =
      (2*eOne X, 2*(eOne X^2-2*eTwo X), 2*(eOne X^3-3*eOne X*eTwo X+3*eThree X)) := by
  simp [rawTrace,tr6,tr,sym,eOne,eTwo,eThree,add,sc,adj,mm,mul,dot,det,pf6,pf4,gram,J₂]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem recover_unit (r u x y : R) (hu : u*r = 1) (h : r*x = r*y) : x = y := by
  have hh := congrArg (fun a => u*a) h
  dsimp only at hh
  rwa [← Semiring.mul_assoc,← Semiring.mul_assoc,hu,Semiring.one_mul,Semiring.one_mul] at hh

theorem sym_shape (X : B R) (k : R) (hk : k*2 = 1)
    (h : mm gram X = mm (trans X) gram) :
    sym X.aa X.ab X.ac.a X.ba X.bb.a X.ca.a = X := by
  rcases X with ⟨A,V,⟨_,_,_,_⟩,D,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [mm,trans,gram,J₂,sc,tp,mul,add,dot] at h
  simp [sym,sc,adj]
  all_goals repeat' apply And.intro
  all_goals first | grind only | apply recover_unit 2 k _ _ hk; grind only

theorem adjoint_transport (g k X : B R) (ν : R)
    (hg : mm g k = scalar6 1) (hh : mm (mm (trans g) gram) g = mm gram (scalar6 ν))
    (h : mm gram X = mm (trans X) gram) :
    mm gram (conj6 g k X) = mm (trans (conj6 g k X)) gram := by
  have H : mm (trans g) gram = mm (mm gram k) (scalar6 ν) := by
    have t := congrArg (fun T => mm T k) hh
    dsimp only at t
    rw [mm_assoc (mm (trans g) gram), hg, mm_right_unit,
      mm_assoc gram, ← mm_scalar k ν, ← mm_assoc] at t
    exact t
  rw [alternating_transport _ _ _ _ hg hh, h, ← mm_scalar]
  simp only [conj6,mm_trans,mm_assoc,H]

theorem trace_recovers (a b c a' b' c' u v : R) (hu : u*2 = 1) (hv : v*3 = 1)
    (h : (2*a,2*(a^2-2*b),2*(a^3-3*a*b+3*c)) =
         (2*a',2*(a'^2-2*b'),2*(a'^3-3*a'*b'+3*c'))) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [Prod.mk.injEq] at h
  have hx : a = a' := recover_unit 2 u _ _ hu h.1
  subst a'
  have hy : b = b' := by
    apply recover_unit 2 u _ _ hu
    apply recover_unit 2 u _ _ hu
    grind only
  subst b'
  refine ⟨rfl,rfl,?_⟩
  apply recover_unit 3 v _ _ hv
  apply recover_unit 2 u _ _ hu
  grind only

theorem pf_transport (g k X : B R) (ν u v T : R) (hu : u*2 = 1) (hv : v*3 = 1)
    (hg : mm g k = scalar6 1) (hk : mm k g = scalar6 1)
    (hh : mm (mm (trans g) gram) g = mm gram (scalar6 ν))
    (h : mm gram X = mm (trans X) gram) :
    pf6 (pencil T (conj6 g k X)) = pf6 (pencil T X) := by
  let Y := conj6 g k X
  have hX := sym_shape X u hu h
  have hY := sym_shape Y u hu (adjoint_transport g k X ν hg hh h)
  have nX := newton_three X.aa X.ab X.ac.a X.ba X.bb.a X.ca.a
  have nY := newton_three Y.aa Y.ab Y.ac.a Y.ba Y.bb.a Y.ca.a
  have pX := pf_coefficients X.aa X.ab X.ac.a X.ba X.bb.a X.ca.a T
  have pY := pf_coefficients Y.aa Y.ab Y.ac.a Y.ba Y.bb.a Y.ca.a T
  dsimp only at nX nY pX pY
  rw [hX] at nX pX
  rw [hY] at nY pY
  have ti : rawTrace Y Y = rawTrace X X := trace_differential g k X X hk
  rw [nX,nY] at ti
  obtain ⟨h1,h2,h3⟩ := trace_recovers _ _ _ _ _ _ _ _ hu hv ti
  change pf6 (pencil T Y) = _
  rw [pY,pX,h1,h2,h3]

theorem perturbed_adjoint (A V : M R) (c : R) (D : M R) (e f ε : R) :
    mm gram (perturb A V c D e f ε) = mm (trans (perturb A V c D e f ε)) gram := by
  simp [perturb,x0,sym,trans,tp,mm,dot,gram,J₂,adj,sc,mul,sm,add,plus]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem pf_jet_transport (g k : B R) (ν u v : R) (hu : u*2 = 1) (hv : v*3 = 1)
    (hg : mm g k = scalar6 1) (hk : mm k g = scalar6 1)
    (hh : mm (mm (trans g) gram) g = mm gram (scalar6 ν))
    (A V : M R) (c : R) (D : M R) (e f ε T : R) (hε : ε*ε = 0) :
    pf6 (pencil T (conj6 g k (perturb A V c D e f ε))) =
    pf6 (gram : B R) * (T^3 - ε*((tr A+e)*T^2 + tr D*T + f)) := by
  rw [pf_transport g k _ ν u v T hu hv hg hk hh (perturbed_adjoint _ _ _ _ _ _ _),
      pf_variation _ _ _ _ _ _ _ _ hε]

end G2.Density
