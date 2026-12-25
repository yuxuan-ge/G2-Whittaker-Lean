import G2.Density

/-! Equivariance and splitting in the actual anti-diagonal block model
for nil:density.  No computation of a Pfaffian of a generic conjugate is
required for the doubled trace differential. -/
namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

def scalar6 (a : R) : B R :=
  ⟨sc a,sc 0,sc 0,sc 0,sc a,sc 0,sc 0,sc 0,sc a⟩
def conj6 (g k X : B R) := mm (mm g X) k

theorem dot_assoc (a b c d e f g h i j k l m n p : M R) :
    dot (dot a b c d g j) (dot a b c e h k) (dot a b c f i l) m n p =
    dot a b c (dot d e f m n p) (dot g h i m n p) (dot j k l m n p) := by
  simp [dot,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem mm_assoc (L M N : B R) :
    mm (mm L M) N = mm L (mm M N) := by
  simp only [mm,B.mk.injEq]
  repeat' apply And.intro
  all_goals apply dot_assoc

theorem mm_left_unit (L : B R) : mm (scalar6 1) L = L := by
  rcases L with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,
     ⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [mm,scalar6,dot,mul,add,sc]

theorem mm_right_unit (L : B R) : mm L (scalar6 1) = L := by
  rcases L with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,
     ⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [mm,scalar6,dot,mul,add,sc]

theorem mm_scalar (L : B R) (a : R) : mm L (scalar6 a) = mm (scalar6 a) L := by
  simp [mm,scalar6,dot,mul,add,sc]
  repeat' apply And.intro
  all_goals grind only

theorem mm_trans (L M : B R) : trans (mm L M) = mm (trans M) (trans L) := by
  simp [mm,trans,tp,dot,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem tr6_cyclic (L M : B R) : tr6 (mm L M) = tr6 (mm M L) := by
  simp [mm,tr6,tr,dot,mul,add]
  grind only

theorem left_diff (L M N : B R) : mm L (diff M N) = diff (mm L M) (mm L N) := by
  simp [mm,dot,diff,sub,neg,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem right_diff (L M N : B R) : mm (diff M N) L = diff (mm M L) (mm N L) := by
  simp [mm,dot,diff,sub,neg,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem untransport (g k X : B R) (hg : mm k g = scalar6 1) :
    conj6 k g (conj6 g k X) = X := by
  simp only [conj6,mm_assoc,hg,mm_right_unit]
  rw [← mm_assoc, hg, mm_left_unit]

theorem conj_product (g k X Y : B R) (hg : mm k g = scalar6 1) :
    mm (conj6 g k X) (conj6 g k Y) = conj6 g k (mm X Y) := by
  simp only [conj6,mm_assoc]
  rw [← mm_assoc k g, hg, mm_left_unit]

theorem tangent_transport (g k L X : B R) (hg : mm k g = scalar6 1) :
    bracket (conj6 g k L) (conj6 g k X) = conj6 g k (bracket L X) := by
  rw [bracket,conj_product _ _ _ _ hg,conj_product _ _ _ _ hg,bracket]
  simp only [conj6,left_diff,right_diff]

theorem stabilizer_transport (g k L X : B R) (hg : mm k g = scalar6 1) :
    mm (conj6 g k L) (conj6 g k X) = mm (conj6 g k X) (conj6 g k L) ↔
    mm L X = mm X L := by
  rw [conj_product _ _ _ _ hg,conj_product _ _ _ _ hg]
  constructor
  · intro e
    have h := congrArg (conj6 k g) e
    rwa [untransport _ _ _ hg,untransport _ _ _ hg] at h
  · exact congrArg (conj6 g k)

theorem trace_transport (g k X : B R) (hg : mm k g = scalar6 1) :
    tr6 (conj6 g k X) = tr6 X := by
  rw [conj6,tr6_cyclic,← mm_assoc,hg,mm_left_unit]

/-- The actual conjugation action on self-adjoint coordinates after
multiplication by J. This determines the exterior-square determinant. -/
theorem alternating_transport (g k Z : B R) (ν : R)
    (hg : mm g k = scalar6 1) (hh : mm (mm (trans g) gram) g = mm gram (scalar6 ν)) :
    mm gram (conj6 g k Z) =
      mm (scalar6 ν) (mm (mm (trans k) (mm gram Z)) k) := by
  have h : mm (trans k) (trans g) = scalar6 1 := by
    rw [← mm_trans,hg]
    rfl
  have hj : mm gram g = mm (scalar6 ν) (mm (trans k) gram) := by
    have t := congrArg (mm (trans k)) hh
    rw [← mm_assoc, ← mm_assoc, h, mm_left_unit, ← mm_assoc, mm_scalar] at t
    exact t
  simp only [conj6,mm_assoc]
  rw [← mm_assoc gram g, hj]
  simp only [mm_assoc]

/-- Minus twice the three coefficients at a regular nilpotent. -/
def rawTrace (X Z : B R) := (tr6 Z, tr6 (mm X Z), tr6 (mm (mm X X) Z))
def coeff0 (Z : B R) := (-(tr Z.aa + Z.bb.a), -tr Z.ba, -Z.ca.a)
def section0 (w : R × R × R) :=
  sym (sc 0) (sc 0) 0 (traceLift (-w.2.1)) (-w.1) (-w.2.2)
def liftOrbit (A V : M R) (c : R) (D : M R) :=
  lie V (traceLift c) (sc 0) (neg A) (sc 0) (tl D.d (-D.b) (-D.c))

theorem trace_differential (g k X Z : B R) (hg : mm k g = scalar6 1) :
    rawTrace (conj6 g k X) (conj6 g k Z) = rawTrace X Z := by
  simp only [rawTrace,conj_product _ _ _ _ hg,trace_transport _ _ _ hg]

theorem integral_coefficients (g k : B R) (hg : mm k g = scalar6 1)
    (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    let w := coeff0 Z
    rawTrace (conj6 g k x0) (conj6 g k Z) = (-(2*w.1),-(2*w.2.1),-(2*w.2.2)) := by
  dsimp only
  rw [trace_differential _ _ _ _ hg,rawTrace,trace_cancellation]
  simp [coeff0,sym,sc]
  repeat' apply And.intro
  all_goals grind only

theorem split_section (w : R × R × R) : coeff0 (section0 w) = w := by
  simp [coeff0,section0,sym,tr,sc,traceLift]

theorem split_tangent (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    Z = plus (bracket (liftOrbit A V c D) x0) (section0 (coeff0 Z)) := by
  dsimp only [liftOrbit]
  rw [commutator]
  cases A; cases V; cases D
  simp [section0,coeff0,sym,tl,sc,tr,plus,traceLift,sub,neg,adj,add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem split_orbit (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    coeff0 Z = (0,0,0) ↔ Z = bracket (liftOrbit A V c D) x0 := by
  dsimp only [liftOrbit]
  rw [commutator]
  cases A; cases V; cases D
  simp [coeff0,sym,tl,sc,tr,traceLift,sub,neg,adj,add]
  constructor
  · intro h
    repeat' apply And.intro
    all_goals grind only
  · intro h
    repeat' apply And.intro
    all_goals grind only

theorem transported_section (g k : B R) (hg : mm k g = scalar6 1)
    (w : R × R × R) :
    coeff0 (conj6 k g (conj6 g k (section0 w))) = w := by
  rw [untransport _ _ _ hg,split_section]

theorem transported_orbit (g k : B R) (hg : mm k g = scalar6 1)
    (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    coeff0 (conj6 k g (conj6 g k Z)) = (0,0,0) ↔
      conj6 g k Z = bracket (conj6 g k (liftOrbit A V c D)) (conj6 g k x0) := by
  dsimp only
  have hs := split_orbit A V c D e f
  dsimp only at hs
  rw [untransport _ _ _ hg,hs,tangent_transport _ _ _ _ hg]
  constructor
  · exact congrArg (conj6 g k)
  · intro h
    have j := congrArg (conj6 k g) h
    rwa [untransport _ _ _ hg,untransport _ _ _ hg] at j

/-- Once det(g)=ν³ and det(k)det(g)=1, the character on JZ is
ν^15 det(k)^5 by the ordinary exterior-square determinant formula. -/
theorem alternating_volume (ν dg dk : R) (h : dg = ν^3) (i : dk*dg = 1) :
    ν^15 * dk^5 = 1 := by
  grind only

end G2.Density
