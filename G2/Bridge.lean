import G2.Graph
import G2.Slice

/-! Connect the two stabilizer tests and the final three coordinates to q_P. -/
namespace G2.Coord
open Lean.Grind
set_option maxHeartbeats 2500000
variable {R : Type u} [CommRing R]

/-- Under (A.4), p reads the 33 entry of D minus the 23 entry of W. -/
def onZ (D : M R) (w : V R) := D.2.2.2.2 - w.2.2
def killsKernel (P : M R) : Prop :=
  ∀ (u : V R) (D : M R) (w : V R), quotient3 P D u w = (0,0,0) → onZ D w = 0

theorem throughQuotient (P : M R)
    (hr : P.2.1 = (0,0,1) ∧ P.2.2 = (0,0,0)) (u : V R) (D : M R) (w : V R) :
    onZ D w = -(quotient3 P D u w).2.2 := by
  rcases P with ⟨v,a,b⟩
  change a = _ ∧ b = _ at hr
  rcases hr with ⟨rfl,rfl⟩
  simp only [onZ,quotient3,qP,alt,upper,skew,plus,minus,add,sub,mm,tr3,mv,dot]
  grind

/-- Use a graph vector wedged with a vector in the second copy of L.
Its U block vanishes. -/
def tensor (x y : V R) : M R := (smul x.1 y,smul x.2.1 y,smul x.2.2 y)
def wedge3 (x y : V R) : V R :=
  (x.1*y.2.1-y.1*x.2.1,x.1*y.2.2-y.1*x.2.2,x.2.1*y.2.2-y.2.1*x.2.2)
theorem testWedge (P : M R) (x w : V R) :
    quotient3 P (tensor x w) (0,0,0) (wedge3 (mv P x) w) = (0,0,0) ∧
    onZ (tensor x w) (wedge3 (mv P x) w) = pWedge P x (0,0,0) w := by
  simp only [tensor,smul,wedge3,pWedge,onZ,quotient3,qP,alt,upper,skew,
    plus,minus,add,sub,mm,tr3,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

theorem firstTest (P : M R) :
    killsKernel P ↔ P.2.1 = (0,0,1) ∧ P.2.2 = (0,0,0) := by
  constructor
  · intro hk
    apply (radicalRows P).mp
    intro x v w
    let z := (w.1,w.2.1-v.2.2,w.2.2)
    have ht := testWedge P x z
    have hp := hk _ _ _ ht.1
    rw [ht.2] at hp
    simp only [z,pWedge] at hp ⊢
    grind
  · intro hr u D w hq
    rw [throughQuotient P hr, hq]
    exact AddCommGroup.neg_zero

theorem twoTests {K : Type u} [Field K] (P : M K)
    (hn : ∃ n, ∀ x, actionPow P n x = (0,0,0)) :
    (killsKernel P ∧ (∀ a b t, orbitShift P.1.2.1 1 a b t = 0 → linearChi a b t = 0))
      ↔ ∃ r, P = sliceP 1 r 1 := by
  constructor
  · rintro ⟨hk,hs⟩
    obtain ⟨s,r,hP⟩ := nilShape P ((radicalRows P).mpr ((firstTest P).mp hk)) hn
    subst P
    have he : s = 1 := (kernelCriterion s).mp hs
    subst s
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨(firstTest _).mpr ⟨rfl,rfl⟩, (kernelCriterion 1).mpr rfl⟩

theorem inverseTranslation (r a b c : R) :
    let D := trailing a b c
    let y := quotient3 (sliceP 1 r 1) D (0,0,0) (0,0,0)
    smul (-1) y = cMap r (a,b,c) ∧ onZ D (0,0,0) = c := by
  simp only [quotient3,qP,sliceP,alt,upper,skew,trailing,plus,minus,add,sub,
             smul,mm,tr3,mv,dot,cMap,onZ,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

end G2.Coord
