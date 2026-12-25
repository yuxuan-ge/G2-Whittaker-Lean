import G2.Quaternion
namespace G2.Spin.Q
open Lean.Grind
variable {R : Type} [CommRing R]
def addQ : Quat R → Quat R → Quat R
  | (a,b,c,d),(e,f,g,h) => (a+e,b+f,c+g,d+h)
def addM : Mat R → Mat R → Mat R := addQ
def shearCorner (q x y z w : Quat R) :=
  addQ (addQ x (times q y)) (addQ (times z (bar q)) (times (times q w) (bar q)))
theorem blockAdd (x y : Quat R) : block (addQ x y) = addM (block x) (block y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp [addQ,addM,block,phi,jay,mm,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
theorem blockLeft (q b : Quat R) :
    block (times q b) = mm (phi q) (block b) := by
  rcases q with ⟨a,b0,c,d⟩
  rcases b with ⟨e,f,g,h⟩
  simp [times,block,phi,jay,mm,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
theorem blockRight (b q : Quat R) :
    block (times b (bar q)) = mm (block b) (tr (phi q)) := by
  rcases q with ⟨a,b0,c,d⟩
  rcases b with ⟨e,f,g,h⟩
  simp [times,bar,tr,block,phi,jay,mm,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
/-- Exact corner transformed by the quaternionic elementary congruence,
including the quadratic term, not just the infinitesimal action. -/
theorem shearCornerCompatibility (q x y z w : Quat R) :
    block (shearCorner q x y z w) =
      addM (addM (block x) (mm (phi q) (block y)))
        (addM (mm (block z) (tr (phi q))) (mm (mm (phi q) (block w)) (tr (phi q)))) := by
  unfold shearCorner
  rw [blockAdd,blockAdd,blockAdd,blockRight,congruence,blockLeft]

end G2.Spin.Q
