import G2.TransportRadical
import G2.TransportNil

/-! Algebraic stabilizer of the standard regular nilpotent orbit and its
affine line in the exact three-block coordinates of §12.1. -/
namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add AddCommMonoid.add_zero AddCommGroup.add_neg_cancel AddCommGroup.neg_zero AddCommGroup.neg_neg

def lineX (r : R) : B R := sym (sc 0) (sc 1) r (sc 0) 0 0

def toeplitz (a b c : M R) : B R :=
  ⟨a,b,c,sc 0,a,b,sc 0,sc 0,a⟩

theorem centralizerShape (g : B R) :
    mm g x0 = mm x0 g ↔ g = toeplitz g.aa g.ab g.ac := by
  rcases g with ⟨⟨a1,a2,a3,a4⟩,⟨b1,b2,b3,b4⟩,⟨c1,c2,c3,c4⟩,⟨d1,d2,d3,d4⟩,⟨e1,e2,e3,e4⟩,⟨f1,f2,f3,f4⟩,⟨g1,g2,g3,g4⟩,⟨h1,h2,h3,h4⟩,⟨i1,i2,i3,i4⟩⟩
  simp [mm,x0,sym,dot,mul,add,sc,adj,toeplitz] 
  all_goals grind only

/-- An intertwiner from X₀+rX₀² to X₀+sX₀². Derive the flag and
the repeated diagonal blocks; the two adjacent blocks differ by (s-r)a. -/
def lineMatrix (a b c : M R) (r s : R) : B R :=
  ⟨a,b,c,sc 0,a,add b (sm (r-s) a),sc 0,sc 0,a⟩

theorem lineShape (g : B R) (r s : R) :
    mm g (lineX r) = mm (lineX s) g ↔ g = lineMatrix g.aa g.ab g.ac r s := by
  rcases g with ⟨⟨a1,a2,a3,a4⟩,⟨b1,b2,b3,b4⟩,⟨c1,c2,c3,c4⟩,⟨d1,d2,d3,d4⟩,⟨e1,e2,e3,e4⟩,⟨f1,f2,f3,f4⟩,⟨g1,g2,g3,g4⟩,⟨h1,h2,h3,h4⟩,⟨i1,i2,i3,i4⟩⟩
  simp [mm,lineX,lineMatrix,sym,dot,mul,add,sc,sm,adj]
  all_goals grind only

/-- Multiplicative symplectic conditions on the actual normalized
upper triangular unipotent. -/
theorem unipLineCriteria (b c : M R) (r s : R) :
    (mm (unip b c) (lineX r) = mm (lineX s) (unip b c)) ↔ s = r + tr b := by
  simp [mm,unip,lineX,sym,dot,mul,add,sc,adj,neg,tr]
  all_goals grind only

/-- Exact stabilizer of X₀ on the radical. -/
theorem unipCentralizer (b c : M R) :
    mm (unip b c) x0 = mm x0 (unip b c) ↔ tr b = 0 := by
  change mm (unip b c) (lineX 0) = mm (lineX 0) (unip b c) ↔ tr b = 0
  rw [unipLineCriteria]
  simp [eq_comm]

theorem lineSquare (r : R) : mm (lineX r) (lineX r) = mm (x0 : B R) x0 := by
  simp [mm,lineX,x0,sym,dot,mul,add,sc,adj]

/-- The line translation character adds under multiplication. -/
theorem radicalTranslation (a b c d : M R) (r : R) :
    mm (mm (unip a b) (unip c d)) (lineX r) =
      mm (lineX (r + tr c + tr a)) (mm (unip a b) (unip c d)) := by
  have h1 := (unipLineCriteria c d r (r+tr c)).2 rfl
  have h2 := (unipLineCriteria a b (r+tr c) (r+tr c+tr a)).2 rfl
  rw [mm_assoc,h1,← mm_assoc,h2,mm_assoc]


/-- Similitude equality forces the multiplier to be the determinant of
the repeated diagonal block. -/
theorem lineDet (a b c : M R) (r s nu : R)
    (h : mm (mm (trans (lineMatrix a b c r s)) gram) (lineMatrix a b c r s) = mm gram (scalar6 nu)) :
    det a = nu := by
  have t := congrArg (fun X : B R => X.ac.b) h
  simp [mm,trans,gram,scalar6,lineMatrix,J₂,sc,dot,add,mul,tp,sm] at t
  unfold det
  grind only

/-- Exact normalized flag stabilizer, including necessity of the trace
condition on the top corner. -/
theorem normalizedLine (b c : M R) (r s : R) :
    mm (mm (trans (lineMatrix (sc 1) b c r s)) gram) (lineMatrix (sc 1) b c r s) = gram ↔
      s = r + tr b ∧ tr c = -det b := by
  cases b; cases c
  simp [mm,trans,gram,lineMatrix,J₂,sc,dot,add,mul,tp,sm,tr,det]
  all_goals grind only

theorem normalized_unip (b c : M R) (r : R) :
    lineMatrix (sc 1) b c r (r+tr b) = unip b c := by
  simp [lineMatrix,unip,sc,tr,add,sm,neg,adj]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem unip_criterion (b c : M R) :
    mm (mm (trans (unip b c)) gram) (unip b c) = gram ↔ tr c = -det b := by
  rw [← normalized_unip b c 0, normalizedLine]
  simp

def repeated (a : M R) : B R := diag a a a

theorem repeated_form (a : M R) :
    mm (mm (trans (repeated a)) gram) (repeated a) = mm gram (scalar6 (det a)) := by
  simp [mm,trans,gram,repeated,diag,scalar6,J₂,sc,dot,add,mul,tp,det]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem repeated_commutes (a : M R) (r : R) :
    mm (repeated a) (lineX r) = mm (lineX r) (repeated a) := by
  simp [mm,repeated,lineX,sym,diag,sc,dot,add,mul,adj]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem mulAssoc2 (a b c : M R) : mul (mul a b) c = mul a (mul b c) := by
  simp [mul]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem mulUnit2 (a : M R) : mul (sc 1) a = a := by cases a; simp [mul,sc]


theorem repeated_mulLine (a b c : M R) (r s : R) :
    mm (repeated a) (lineMatrix (sc 1) b c r s) = lineMatrix a (mul a b) (mul a c) r s := by
  cases a; cases b; cases c
  simp [mm,repeated,diag,lineMatrix,dot,add,mul,sc,sm]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem repeat_factor (a b c : M R) (r s inv : R) (h : inv * det a = 1) :
    lineMatrix a b c r s =
      mm (repeated a) (lineMatrix (sc 1) (mul (invM a inv) b) (mul (invM a inv) c) r s) := by
  rw [repeated_mulLine,← mulAssoc2,← mulAssoc2,(invM_works a inv h).1,mulUnit2,mulUnit2]

theorem mult_form (a : M R) (Q : B R) :
    mm (mm (trans (mm (repeated a) Q)) gram) (mm (repeated a) Q) =
    mm (mm (mm (trans Q) gram) Q) (scalar6 (det a)) := by
  rw [mm_trans]
  calc
    _ = mm (trans Q) (mm (mm (mm (trans (repeated a)) gram) (repeated a)) Q) := by simp only [mm_assoc]
    _ = mm (trans Q) (mm (mm gram (scalar6 (det a))) Q) := by rw [repeated_form]
    _ = mm (trans Q) (mm gram (mm Q (scalar6 (det a)))) := by rw [mm_assoc, ← mm_scalar Q (det a)]
    _ = _ := by simp only [mm_assoc]

/-- Multiplication by a scalar matrix is injective with a unit witness. -/
theorem scalar_cancel (X Y : B R) (a b : R) (h : a*b=1)
    (eqn : mm X (scalar6 a) = mm Y (scalar6 a)) : X = Y := by
  have hs : mm (scalar6 a) (scalar6 b) = (scalar6 1 : B R) := by
    simp [scalar6,mm,dot,add,mul,sc,h]
  have t := congrArg (fun Z => mm Z (scalar6 b)) eqn
  dsimp only at t
  rw [mm_assoc,mm_assoc,hs,mm_right_unit,mm_right_unit] at t
  exact t

/-- Complete field-valued stabilizer of the affine line:
The multiplier is det(a), and the remaining coordinates are exactly
the unipotent radical with trace translation s-r. -/
theorem full_line {K : Type} [Field K] (G : B K) (r s nu : K) (hn : nu ≠ 0) :
    (mm G (lineX r) = mm (lineX s) G ∧
     mm (mm (trans G) gram) G = mm gram (scalar6 nu)) ↔
    ∃ a b c : M K, G = mm (repeated a) (unip b c) ∧ det a = nu ∧
      s = r + tr b ∧ tr c = -det b := by
  constructor
  · intro ⟨hi,hg⟩
    have hs := (lineShape G r s).1 hi
    have hdet := lineDet G.aa G.ab G.ac r s nu (by rw [← hs]; exact hg)
    let k := nu⁻¹
    have hk : k * det G.aa = 1 := by rw [hdet, CommRing.mul_comm]; exact Field.mul_inv_cancel hn
    let b := mul (invM G.aa k) G.ab
    let c := mul (invM G.aa k) G.ac
    let Q := lineMatrix (sc 1) b c r s
    have hf : G = mm (repeated G.aa) Q :=
      hs.trans (repeat_factor _ _ _ r s k hk)
    have hp := hg
    rw [hf,mult_form,hdet] at hp
    have hq := scalar_cancel _ _ nu k (by change nu * nu⁻¹ = 1; exact Field.mul_inv_cancel hn) hp
    have ht := (normalizedLine b c r s).1 hq
    refine ⟨G.aa,b,c,?_,hdet,ht.1,ht.2⟩
    exact hf.trans (congrArg (mm (repeated G.aa)) (show Q = unip b c from by dsimp [Q]; rw [ht.1,normalized_unip]))
  · rintro ⟨a,b,c,hg,hdet,hs,hc⟩
    rw [hg]
    constructor
    · rw [mm_assoc,(unipLineCriteria b c r s).2 hs,← mm_assoc,repeated_commutes,mm_assoc]
    · rw [mult_form,(unip_criterion b c).2 hc,hdet]

/-- The stabilizer of the point is the trace-zero subgroup. -/
theorem full_point {K : Type} [Field K] (G : B K) (nu : K) (hn : nu ≠ 0) :
    (mm G x0 = mm x0 G ∧ mm (mm (trans G) gram) G = mm gram (scalar6 nu)) ↔
    ∃ a b c : M K, G = mm (repeated a) (unip b c) ∧ det a = nu ∧
      tr b = 0 ∧ tr c = -det b := by
  change (_ ∧ _) ↔ _
  have h := full_line G 0 0 nu hn
  change (_ ∧ _) ↔ _ at h
  simpa [lineX,x0,eq_comm] using h

end G2.Density
