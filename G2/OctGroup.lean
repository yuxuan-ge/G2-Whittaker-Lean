import G2.Deriv

/-! The six octonionic exponentials are genuine additive one-parameter
automorphisms of the split octonion algebra, in the integral chart. -/
namespace G2.Oct
open Lean.Grind
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
variable {R : Type} [CommRing R]

theorem dividedIntegral (l : Nat) (b : O R) :
    Y l (Y l b) = sc 2 (divTwo l b) ∧
    Y l (divTwo l b) = zO ∧
    divTwo l (Y l b) = zO ∧
    divTwo l (divTwo l b) = zO := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [Y,D,D',E,sComp,tComp,swapST,divTwo,sc,neg,zO,S₁,T₂,T₃,O.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem expAdditiveAll (l : Nat) (x y : R) (b : O R) :
    expY l x (expY l y b) = expY l (x+y) b := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [expY,Y,D,D',E,sComp,tComp,swapST,divTwo,sc,add,neg,zO,S₁,T₂,T₃,O.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem expUnit (l : Nat) (b : O R) : expY l 0 b = b := by
  cases b; simp [expY,sc,add,O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem expInverseAll (l : Nat) (x : R) (b : O R) :
    expY l (-x) (expY l x b) = b ∧ expY l x (expY l (-x) b) = b := by
  rw [expAdditiveAll,expAdditiveAll,show (-x)+x=0 from by grind only,
    show x+(-x)=0 from by grind only,expUnit]
  exact ⟨rfl,rfl⟩

theorem expMulAll (l : Nat) (x : R) (a b : O R) :
    expY l x (mul a b) = mul (expY l x a) (expY l x b) := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [expY,Y,D,D',E,sComp,tComp,swapST,divTwo,sc,add,neg,zO,S₁,T₂,T₃,mul,O.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem expConjAll (l : Nat) (x : R) (b : O R) :
    expY l x (cj b) = cj (expY l x b) := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [expY,Y,D,D',E,sComp,tComp,swapST,divTwo,sc,add,neg,zO,S₁,T₂,T₃,cj,O.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem expNormAll (l : Nat) (x : R) (b : O R) :
    norm (expY l x b) = norm b := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [expY,Y,D,D',E,sComp,tComp,swapST,divTwo,sc,add,neg,zO,S₁,T₂,T₃,norm]
  all_goals grind only

theorem expOneAll (l : Nat) (x : R) :
    expY l x oneO = (oneO : O R) := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [expY,Y,D,D',E,sComp,tComp,swapST,divTwo,sc,add,neg,zO,S₁,T₂,T₃,oneO,O.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals grind only

end G2.Oct
