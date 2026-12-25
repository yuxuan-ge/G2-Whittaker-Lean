import Std
namespace G2.Coord
set_option maxHeartbeats 1200000
open Lean.Grind
abbrev V (R : Type u) := R × R × R
abbrev M (R : Type u) := V (V R)
variable {R : Type u} [CommRing R]
def dot (a b : V R) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def mv (A : M R) (v : V R) : V R := (dot A.1 v,dot A.2.1 v,dot A.2.2 v)
def tr3 (A : M R) : M R :=
 ((A.1.1,A.2.1.1,A.2.2.1),(A.1.2.1,A.2.1.2.1,A.2.2.2.1),(A.1.2.2,A.2.1.2.2,A.2.2.2.2))
def mm (A B : M R) : M R := (mv (tr3 B) A.1,mv (tr3 B) A.2.1,mv (tr3 B) A.2.2)
def h (a b c : R) : M R := ((1,a,c),(0,1,b),(0,0,1))

/-- Row matrices. The three coordinates of an alternating matrix are 12,13,23. -/
def skew (x y z : R) : M R := ((0,x,y),(-x,0,z),(-y,-z,0))
def add (a b : V R) : V R := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def smul (s : R) (a : V R) : V R := (s*a.1,s*a.2.1,s*a.2.2)
def sub (a b : V R) : V R := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def plus (a b : M R) : M R := (add a.1 b.1,add a.2.1 b.2.1,add a.2.2 b.2.2)
def minus (a b : M R) : M R := (sub a.1 b.1,sub a.2.1 b.2.1,sub a.2.2 b.2.2)
def invH (a b c : R) := h (-a) (-b) (a*b-c)
def det3 (A : M R) : R :=
  let (a,b,c) := A.1
  let (d,e,f) := A.2.1
  let (g,i,j) := A.2.2
  a*(e*j-f*i)-b*(d*j-f*g)+c*(d*i-e*g)
theorem uniProduct (a b c p q r : R) :
    mm (h a b c) (h p q r) = h (a+p) (b+q) (c+r+a*q) := by
  simp only [mm,mv,tr3,h,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
theorem uniInverse (a b c : R) :
    mm (h a b c) (invH a b c) = h 0 0 0 ∧
    mm (invH a b c) (h a b c) = h 0 0 0 := by
  simp only [invH, uniProduct]
  simp only [h,Prod.mk.injEq]
  grind
theorem mvProduct (A B : M R) (v : V R) : mv (mm A B) v = mv A (mv B v) := by
  simp only [mm,mv,tr3,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
theorem detH (a b c : R) : det3 (h a b c) = 1 := by
  simp only [det3,h]
  grind
end G2.Coord
