import G2.Deriv
import G2.Quaternion
import G2.Density
import G2.Bridge
/-! Explicit comparisons between the independently encoded charts.
No identification of abstract groups enters these statements. -/
namespace G2.Compat
open Lean.Grind
open G2.Spin.Q
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2200000

def embedQ (q : Quat R) : Oct.O R :=
  ⟨q.1,q.2.1,0,0,q.2.2.1,0,0,q.2.2.2⟩

theorem quaternionInOct (q r : Quat R) :
    embedQ (times q r) = Oct.mul (embedQ q) (embedQ r) ∧
    embedQ (bar q) = Oct.cj (embedQ q) ∧
    embedQ (primed q) = Oct.D' 3 (embedQ q) ∧
    embedQ (negD q) = Oct.neg (Oct.D 3 (embedQ q)) := by
  rcases q with ⟨a,b,u,v⟩
  rcases r with ⟨c,d,w,l⟩
  simp only [embedQ,times,bar,primed,negD,Oct.mul,Oct.cj,Oct.D,Oct.D',
      Oct.swapST,Oct.neg,Oct.sc,Oct.O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem quadraticOct (q : Oct.O R) (x : R) :
    Oct.mul (Oct.mul q (Oct.sc x Oct.oneO)) (Oct.cj q) =
      Oct.sc (Oct.norm q*x) Oct.oneO := by
  simp only [Oct.mul,Oct.oneO,Oct.cj,Oct.sc,Oct.norm,Oct.O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem sameWedge (P : Coord.M R) (x v w : Coord.V R) :
    p (x,Coord.mv P x) (v,w) = Coord.pWedge P x v w := by rfl

/-- Coroot of the long matrix units, in the §9.1 basis order. -/
theorem octWeights : (Oct.basis.map (fun x =>
    Oct.add (Oct.E 1 1 x) (Oct.neg (Oct.E 2 2 x)))) =
    [Oct.zO,Oct.zO,Oct.S₁,Oct.neg Oct.S₂,Oct.zO,Oct.neg Oct.T₁,Oct.T₂,Oct.zO] := by
  decide +kernel

section Orders
open G2.Density
/-- Flatten the actual anti-diagonal 2 by 2 block model. -/
def rows2 (A B C : M Int) : List Vec :=
  [[A.a,A.b,B.a,B.b,C.a,C.b],[A.c,A.d,B.c,B.d,C.c,C.d]]
def rows6 (X : B Int) := rows2 X.aa X.ab X.ac ++ rows2 X.ba X.bb X.bc ++ rows2 X.ca X.cb X.cc
def co (i j : Nat) : Int := if i = j then 1 else 0
def pmat (is : List Nat) := is.map fun i => (List.range 6).map (co i)
def wMat := pmat [0,2,4,5,3,1]
def wInv := pmat [0,5,1,4,2,3]
def atIJ (A : List Vec) (i j : Nat) := (A.getD i []).getD j 0
def prod6 (A B : List Vec) :=
  (List.range 6).map fun i => (List.range 6).map fun j =>
    ((List.range 6).map fun k => atIJ A i k * atIJ B k j).sum
def jw (i j : Nat) : Int := if j = i+3 then 1 else if i = j+3 then -1 else 0
def toRows (p : Coord.M Int) := [p.1,p.2.1,p.2.2].map fun v => [v.1,v.2.1,v.2.2]
def diagPair (p : Coord.M Int) :=
  (toRows p).map (· ++ [0,0,0]) ++ (toRows (Coord.tr3 p)).map ([0,0,0] ++ ·)
theorem changeOfOrder :
    prod6 wMat wInv = pmat (List.range 6) ∧ prod6 wInv wMat = pmat (List.range 6) ∧
    laplace 6 wMat = 1 ∧ laplace 6 wInv = 1 ∧
    prod6 (prod6 wMat (rows6 gram)) wInv =
      (List.range 6).map (fun i => (List.range 6).map (jw i)) ∧
    prod6 (prod6 wMat (rows6 x0)) wInv = diagPair (Coord.sliceP 1 0 1) := by
  decide +kernel
end Orders
end G2.Compat
