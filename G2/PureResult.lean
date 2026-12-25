import G2.PureConstruction
import G2.PureNil
import G2.PureLine
import G2.PureSwitch

/-! The exact algebraic restriction, from the normalized Clifford kernel
through the signed D⁺ rows and the Pfaffian polynomial to the two tests. -/
namespace G2.Chart
open Lean.Grind G2.Coord G2.Entry G2.Line
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def rowProduct (r : List Int) (x : Col R) :=
  (Int.cast (r[0]?.getD 0) : R)*x.1.1 + (Int.cast (r[1]?.getD 0) : R)*x.1.2.1 +
  (Int.cast (r[2]?.getD 0) : R)*x.1.2.2 + (Int.cast (r[3]?.getD 0) : R)*x.2.1 +
  (Int.cast (r[4]?.getD 0) : R)*x.2.2.1 + (Int.cast (r[5]?.getD 0) : R)*x.2.2.2
def table := Switch.rows.map fun r => Switch.degreeOne.map (fun b => Spin.topPair r (Switch.change b))
def applyRows (a : List (List Int)) (x : Col R) : Col R :=
  let r (i : Nat) := rowProduct (a[i]?.getD []) x
  ((r 0,r 1,r 2),(r 3,r 4,r 5))

/-- The entries are read from topPair after the Clifford change and
    extended linearly to arbitrary field coefficients. -/
theorem rowBridge {K : Type} [Field K] (F : Even K) :
    applyRows table (columns F) = signedRows (columns F) := by
  unfold table
  rw [Switch.rowsDplus.2.2.2.1]
  generalize columns F = x
  simp [applyRows,rowProduct,signedRows]
  all_goals repeat' apply And.intro
  all_goals grind

def scale3 (t : R) (P : M R) : M R := (smul t P.1,smul t P.2.1,smul t P.2.2)
/-- Bihomogeneous pencil S J - t J X. -/
def bi (P : M R) (b c : V R) (S t : R) :=
  Pure.pencil (scale3 t P) (smul t b) (smul t c) S

theorem homogeneous (P : M R) (b c : V R) (S t : R) :
    Density.pf6 (bi P b c S t) = Density.pf6 (BlockPf.J : Density.B R) *
     (S^3 - Pure.traceP P*S^2*t + Pure.quad P b c*S*t^2 - Pure.cubic P b c*t^3) := by
  have hu : Pure.traceP (scale3 t P) = t*Pure.traceP P := by
    simp only [Pure.traceP,scale3,smul]
    grind
  have hv : Pure.quad (scale3 t P) (smul t b) (smul t c) = t^2*Pure.quad P b c := by
    simp only [Pure.quad,Pure.minors,scale3,smul,dot]
    grind
  have hw : Pure.cubic (scale3 t P) (smul t b) (smul t c) = t^3*Pure.cubic P b c := by
    simp only [Pure.cubic,scale3,smul,BlockPf.regroup,BlockPf.scalar,tr3,alt,skew,minus,sub,
      Density.pf6,Density.pf4]
    grind
  unfold bi
  rw [Pure.pfPencil,hu,hv,hw]
  unfold Pure.charPoly
  grind

variable {K : Type} [Field K]
/-- The formal moment condition, using the three coefficients after the
    constant term in (A.6). -/
def vacuum (F : Even K) : Prop := Pure.moments (first F) (top F) (bottom F)
def paired (F : Even K) : Prop := applyRows table (columns F) = (z,z)
def allowed (F : Even K) : Prop :=
  readX F = standard (first F) (top F) z ∧ Pure.nil (first F)
def tests (P : M K) : Prop :=
  killsKernel P ∧ (∀ a b t, orbitShift P.1.2.1 1 a b t = 0 → linearChi a b t = 0)

theorem pairedIff (F : Even K) : paired F ↔ dplus F := by
  unfold paired dplus
  rw [rowBridge]

theorem fullCube (F : Even K) (ha : ∀ u, f2 F u u = 0)
    (hm : vacuum F) (x : Col K) :
    app (readX F) (app (readX F) (app (readX F) x)) = (z,z) := by
  have hh : readX F = standard (first F) (top F) (bottom F) := (graphShape F ha).2.2
  rw [hh]
  exact Pure.cubeZero _ _ _ hm x

theorem restrictions (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0) :
    (paired F ∧ vacuum F) ↔ allowed F := by
  rw [pairedIff]
  have he := (gradeCriterion F h ha).2.2
  constructor
  · rintro ⟨hd,hm⟩
    unfold vacuum at hm
    rw [(dplusBlock F h ha).mp hd] at hm
    exact ⟨he.mp hd,(Pure.blockIffNil _ _).mp hm⟩
  · rintro ⟨hx,hn⟩
    have hd := he.mpr hx
    refine ⟨hd,?_⟩
    unfold vacuum
    rw [(dplusBlock F h ha).mp hd]
    exact (Pure.blockIffNil _ _).mpr hn

theorem finalSlice (F : Even K) (h : Rank.pure F) (ha : ∀ u, f2 F u u = 0) :
    (paired F ∧ vacuum F ∧ tests (first F)) ↔
    (∃ r, readX F = standard (sliceP 1 r 1) (top F) z) := by
  constructor
  · rintro ⟨hd,hm,ht⟩
    obtain ⟨hx,hn⟩ := (restrictions F h ha).mp ⟨hd,hm⟩
    obtain ⟨r,hr⟩ := (twoTests (first F) hn).mp ht
    rw [hr] at hx
    exact ⟨r,hx⟩
  · rintro ⟨r,hx⟩
    have hr : first F = sliceP 1 r 1 := congrArg Mat.p hx
    have hn : Pure.nil (first F) := by
      rw [hr]
      refine ⟨3,?_⟩
      intro x
      simp only [actionPow,sliceP,mv,dot,Pure.zeroV,Prod.mk.injEq]
      grind
    have hgood := (restrictions F h ha).mpr ⟨hx.trans (by rw [hr]),hn⟩
    exact ⟨hgood.1,hgood.2,(twoTests _ hn).mpr ⟨r,hr⟩⟩

/-- All upper skew blocks actually occur on the algebraic chart.
    In particular this direction includes P=0. -/
theorem realize (P : M K) (b : V K) :
    let A := standard P b z
    let F := Build.formOf A
    Rank.pure F ∧ (∀ u, f2 F u u = 0) ∧ readX F = A ∧
      ((paired F ∧ vacuum F) ↔ Pure.nil P) := by
  let A := standard P b z
  let F := Build.formOf A
  have hp : Rank.pure F := Build.formPure A
  have ha : ∀ u, f2 F u u = 0 := by
    apply (Build.formAlternating A).mpr
    apply (blocks A).mpr
    rfl
  have hx : readX F = A := Build.readForm A
  refine ⟨hp,ha,hx,?_⟩
  change (paired F ∧ vacuum F) ↔ Pure.nil P
  rw [restrictions F hp ha]
  unfold allowed top first
  rw [hx]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

end G2.Chart
