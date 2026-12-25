import G2.PureRank

/-! D⁺ and the intersection T in the odd polarization, §10.3.
The six odd degree-one coordinates come from the even columns
12,13,23,1234,1235,1236, in one-based notation. -/
namespace G2.Line
open Lean.Grind G2.Entry G2.Coord
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {K : Type} [Field K]

def columns (F : Even K) : Col K :=
  let i := (e₁,z)
  let j := (e₂,z)
  let k := (e₃,z)
  ((f2 F i j,f2 F i k,f2 F j k),
   (F.f4 i j k (z,e₁),F.f4 i j k (z,e₂),F.f4 i j k (z,e₃)))
def signedRows (x : Col K) : Col K :=
  ((-x.1.2.2,-x.1.2.1,-x.1.1),(-x.2.1,x.2.2.1,-x.2.2.2))
def dplus (F : Even K) : Prop := signedRows (columns F) = (z,z)

theorem signedPerfect (F : Even K) : dplus F ↔ columns F = (z,z) := by
  unfold dplus
  generalize columns F = x
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp only [signedRows,z,Prod.mk.injEq]
  grind

theorem mixed (F : Even K) (h : divided F) :
    dplus F ↔ (columns F).1 = z := by
  rw [signedPerfect]
  constructor
  · exact fun he => congrArg Prod.fst he
  · intro he
    simp only [columns,h.1,pfFour,Prod.mk.injEq,z] at he ⊢
    grind

def bottom (F : Even K) := upper (readX F).c
def top (F : Even K) := upper (readX F).b
def first (F : Even K) := (readX F).p
theorem bottomRead (F : Even K) (ha : ∀ u, f2 F u u = 0) :
    (columns F).1 = smul (-1) (bottom F) := by
  have hh := (graphShape F ha).2.2
  have h2 (s t : Col K) :
      f2 F s t = sympl t (app (standard (first F) (top F) (bottom F)) s) := by
    rw [(readTwo F s t).2]
    exact congrArg (fun A => sympl t (app A s)) hh
  simp only [columns,h2,standard,sympl,app,add,mv,dot,alt,skew,e₁,e₂,e₃,z,smul,Prod.mk.injEq]
  grind

theorem dplusBlock (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0) :
    dplus F ↔ bottom F = z := by
  rw [mixed F ((Rank.pureNormalForm F h ha).1),bottomRead F ha]
  generalize bottom F = v
  rcases v with ⟨a,b,c⟩
  simp only [z,smul,Prod.mk.injEq]
  grind

/-- Membership in U' ∩ M, with no stability hypothesis. -/
def inT (F : Even K) (u w : V K) : Prop := ann F (u,z) (w,z)
def stable (F : Even K) : Prop := ∀ u : V K, (app (readX F) (u,z)).2 = z

theorem intersection (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0)
    (u w : V K) :
    inT F u w ↔ w = mv (first F) u ∧ mv (alt (bottom F)) u = z := by
  have hh : readX F = standard (first F) (top F) (bottom F) := (graphShape F ha).2.2
  unfold inT
  rw [exactGraph F (Rank.projects F h),hh]
  simp only [standard,app,add,mv,dot,z,Prod.mk.injEq]
  grind

theorem stability (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0) :
    stable F ↔ dplus F := by
  rw [dplusBlock F h ha]
  have hh : readX F = standard (first F) (top F) (bottom F) := (graphShape F ha).2.2
  unfold stable
  rw [hh]
  generalize bottom F = v
  rcases v with ⟨a,b,c⟩
  constructor
  · intro hs
    have h1 := hs e₁
    have h2 := hs e₂
    simp only [standard,app,add,mv,dot,z,alt,skew,e₁,e₂,Prod.mk.injEq] at h1 h2 ⊢
    grind
  · intro he u
    rw [he]
    simp only [standard,app,add,mv,dot,z,alt,skew,Prod.mk.injEq]
    grind

def unpack (x : Rank.Arr 3 K) : V K := (x 0,x 1,x 2)
def pack3 (x : V K) : Rank.Arr 3 K := fun i =>
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | _ => x.2.2

/-- The horizontal projection is injective on T. Dimension three means
    there are three independent horizontal columns in its image. -/
def dimThree (F : Even K) : Prop :=
  ∃ A : Rank.Arr 3 K → Rank.Arr 3 K, Rank.linear A ∧
    (∀ x, (∀ i, A x i = 0) → ∀ j, x j = 0) ∧
    ∀ x, ∃ w, inT F (unpack (A x)) w

theorem dimension (F : Even K) (h : Rank.pure F) :
    dimThree F ↔ stable F := by
  constructor
  · rintro ⟨A,hl,hk,hi⟩ u
    obtain ⟨x,hx⟩ := Rank.onto A hl hk (pack3 u)
    obtain ⟨w,hw⟩ := hi x
    have he : unpack (A x) = u := by
      rw [funext hx]
      rfl
    rw [he] at hw
    exact congrArg Prod.snd (((exactGraph F (Rank.projects F h) _ _).mp hw).symm)
  · intro hs
    refine ⟨fun x => x,fun _ _ _ _ => rfl,fun _ hx => hx,?_⟩
    intro x
    refine ⟨(app (readX F) (unpack x,z)).1,?_⟩
    apply (exactGraph F (Rank.projects F h) _ _).mpr
    exact Prod.ext rfl (hs (unpack x)).symm

def axis (c : V K) : V K := (c.2.2,-c.2.1,c.1)
theorem kerLine (c : V K) (hc : c ≠ z) (u : V K) :
    mv (alt c) u = z ↔ ∃ t, u = smul t (axis c) := by
  rcases c with ⟨a,b,d⟩
  rcases u with ⟨x,y,w⟩
  constructor
  · intro hu
    simp only [mv,alt,skew,dot,z,Prod.mk.injEq] at hu hc
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hd : d ≠ 0 := by grind
        have hi := Field.mul_inv_cancel hd
        refine ⟨x * d⁻¹,?_⟩
        simp only [axis,smul,Prod.mk.injEq]
        grind
      · have hi := Field.mul_inv_cancel hb
        refine ⟨-y * b⁻¹,?_⟩
        simp only [axis,smul,Prod.mk.injEq]
        grind
    · have hi := Field.mul_inv_cancel ha
      refine ⟨w * a⁻¹,?_⟩
      simp only [axis,smul,Prod.mk.injEq]
      grind
  · rintro ⟨t,ht⟩
    rw [ht]
    simp only [mv,alt,skew,dot,z,axis,smul,Prod.mk.injEq]
    grind

theorem axisInjective (c : V K) (hc : c ≠ z) (s t : K)
    (he : smul s (axis c) = smul t (axis c)) : s = t := by
  rcases c with ⟨a,b,d⟩
  simp only [axis,smul,z,Prod.mk.injEq] at he hc
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hd : d ≠ 0 := by grind
      have hi := Field.mul_inv_cancel hd
      grind
    · have hi := Field.mul_inv_cancel hb
      grind
  · have hi := Field.mul_inv_cancel ha
    grind

/-- In the other case T is the line spanned by (axis c, P(axis c)).
    Its first projection has a unique scalar by axisInjective. -/
theorem oneDimensional (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0)
    (hD : ¬dplus F) (u w : V K) :
    inT F u w ↔ ∃ t, u = smul t (axis (bottom F)) ∧ w = mv (first F) u := by
  have hc : bottom F ≠ z := fun he => hD ((dplusBlock F h ha).mpr he)
  rw [intersection F h ha,kerLine _ hc]
  constructor
  · rintro ⟨hw,t,ht⟩
    exact ⟨t,ht,hw⟩
  · rintro ⟨t,ht,hw⟩
    exact ⟨hw,t,ht⟩

theorem gradeCriterion (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0) :
    (columns F = (z,z) ↔ dimThree F) ∧
    (dplus F ↔ stable F) ∧
    (dplus F ↔ readX F = standard (first F) (top F) z) := by
  have he := stability F h ha
  refine ⟨(signedPerfect F).symm.trans (he.symm.trans (dimension F h).symm),he.symm,?_⟩
  constructor
  · intro hd
    have hh : readX F = standard (first F) (top F) (bottom F) := (graphShape F ha).2.2
    rw [(dplusBlock F h ha).mp hd] at hh
    exact hh
  · intro hh
    apply he.mp
    intro u
    rw [hh]
    simp only [standard,app,add,mv,dot,z,alt,skew,Prod.mk.injEq]
    grind
end G2.Line
