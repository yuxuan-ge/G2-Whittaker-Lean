import G2.Compatibility
/-! Two arbitrary summands of the differential of (A.2) on D⁰.
The zero weight quaternion algebra is embedded in the full octonions. -/
namespace G2.AlbertLevi
open G2.Spin.Q
open Lean.Grind
open G2.Compat
variable {R : Type} [CommRing R]
set_option maxHeartbeats 4000000

def plus (x y : Mat R) : Mat R :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def readQ (x : Oct.O R) : Quat R := (x.a,x.b,x.s₃,x.t₃)
def toBlock (x : Oct.O R) := block (readQ x)
def diff (q x y r : Quat R) :=
  Oct.add (Oct.mul (embedQ q) (embedQ x))
          (Oct.mul (embedQ y) (Oct.cj (embedQ r)))

/-- q B_{jk} + B_{il} bar(r) corresponds to the two summands
of g 𝓑 + 𝓑 gᵗ. Either q or r can be zero. -/
theorem differential (q x y r : Quat R) :
    embedQ (readQ (diff q x y r)) = diff q x y r ∧
    toBlock (diff q x y r) =
      plus (mm (phi q) (block x)) (mm (block y) (tr (phi r))) := by
  simp only [diff,embedQ,readQ,Oct.add,Oct.mul,Oct.cj,Oct.O.mk.injEq,
    toBlock,block,mm,phi,jay,plus,tr,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

def raise : Mat R := (0,1,0,0)
def lower : Mat R := (0,0,1,0)
def cor : Mat R := (1,0,0,-1)
def action (a x : Mat R) := plus (mm a x) (mm x (tr a))

theorem shortDiagonal (x : Quat R) :
    toBlock (Oct.Y 1 (embedQ x)) = action raise (block x) ∧
    toBlock (Oct.neg (Oct.D 3 (embedQ x))) = action lower (block x) ∧
    toBlock (Oct.add (Oct.Y 1 (Oct.neg (Oct.D 3 (embedQ x))))
      (Oct.D 3 (Oct.Y 1 (embedQ x)))) = action cor (block x) := by
  simp only [Oct.Y,Oct.D',Oct.D,Oct.neg,Oct.sc,Oct.add,Oct.swapST,readQ,embedQ,
     toBlock,block,mm,phi,jay,plus,tr,action,raise,lower,cor,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem thetaCentralizer (q : Quat R) (x : Oct.O R) :
    Oct.E 1 2 (Oct.mul (embedQ q) x) = Oct.mul (embedQ q) (Oct.E 1 2 x) ∧
    Oct.E 2 1 (Oct.mul (embedQ q) x) = Oct.mul (embedQ q) (Oct.E 2 1 x) ∧
    Oct.E 1 2 (Oct.mul x (Oct.cj (embedQ q))) = Oct.mul (Oct.E 1 2 x) (Oct.cj (embedQ q)) ∧
    Oct.E 2 1 (Oct.mul x (Oct.cj (embedQ q))) = Oct.mul (Oct.E 2 1 x) (Oct.cj (embedQ q)) := by
  simp [embedQ,Oct.E,Oct.sComp,Oct.tComp,Oct.mul,Oct.cj,Oct.O.mk.injEq,
       Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero,
       AddCommGroup.neg_zero]
  repeat' apply And.intro
  all_goals grind only

end G2.AlbertLevi
