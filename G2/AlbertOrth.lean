import G2.Spin

/-! Integral paired matrix units in the split hyperbolic space. The two
slots of a generator are isotropic directions, in Clifford product order.
The full exterior algebra is tested for the Clifford relations. -/
namespace G2.Hyper
open G2.Spin
open Lean.Grind
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

abbrev Dir := Bool × Nat
abbrev Gen := Dir × Dir
def m (i : Nat) : Dir := (false,i)
def n (i : Nat) : Dir := (true,i)
def dual (d : Dir) : Dir := (!d.1,d.2)
def dirs := six.map m ++ six.map n
def h (a b : Dir) : Int := if dual a = b then 1 else 0
def unit (i j : Nat) : Gen := (m i,n j)
def plus (p : Pair) : Gen := (m p.1,m p.2)
def minus (p : Pair) : Gen := (n p.2,n p.1)
def opp (x : Gen) : Gen := (dual x.2,dual x.1)
def roots := pairs.flatMap fun (i,j) => [unit i j,unit j i,plus (i,j),minus (i,j)]
def diag := six.map fun i => unit i i
def pos (a b : Dir) : Int := if a = b then 1 else 0

/-- Matrix coefficient, row i and column j, of a h(b,-) - b h(a,-). -/
def mat (x : Gen) (i j : Dir) : Int := pos x.1 i * h x.2 j - pos x.2 i * h x.1 j
def act (x : Gen) (j : Dir) : Int × Dir :=
  if dual x.2 = j then (1,x.1) else if dual x.1 = j then (-1,x.2) else (0,m 0)
def chain (x y : Gen) (j : Dir) : Int × Dir :=
  let a := act y j
  let b := act x a.2
  (a.1*b.1,b.2)
def cor (x : Gen) (j : Dir) : Int :=
  pos x.1 j + pos x.2 j - h x.1 j - h x.2 j

theorem pairedUnits :
    roots.length = 60 ∧ roots.eraseDups.length = 60 ∧
    ((roots ++ diag).all fun x => dirs.all fun j =>
      let a := act x j
      dirs.all fun i => mat x i j == a.1 * pos a.2 i &&
        mat x (dual i) j == -mat x (dual j) i) = true := by
  decide +kernel

theorem oppositeCoroot :
    (roots.all fun x => roots.contains (opp x) && dirs.all fun j =>
      let a := chain x (opp x) j
      let b := chain (opp x) x j
      (a.1 == 0 || a.2 == j) && (b.1 == 0 || b.2 == j) &&
        a.1 - b.1 == cor x j) = true := by
  decide +kernel

def cliff (a : Dir) := op a.1 a.2
def represent (x : Gen) (b : Blade) := cliff x.1 (cliff x.2 b)

/-- A diagonal product εᵢιᵢ is occupancy. The orthogonal Cartan
lift subtracts 1/2, which disappears in commutators. -/
theorem generators :
    (pairs.all fun p => blades.all fun b =>
      represent (plus p) b == up p b && represent (minus p) b == down p b) = true ∧
    (six.all fun i => blades.all fun b =>
      represent (unit i i) b == scale (if b.2.testBit i then 1 else 0) b) = true ∧
    ((List.range 3).all fun i => blades.all fun b =>
      represent (unit i (3+i)) b == replaceW i b) = true := by
  decide +kernel

theorem antiCommutators :
    (dirs.all fun a => dirs.all fun b => blades.all fun z =>
      diffEq (cliff a (cliff b z)) (scale (-1) (cliff b (cliff a z)))
             (scale (h a b) z) (0,0)) = true := by
  decide +kernel

/-- Universal associative-ring calculation. For the triples just tested
the two anticommutators are h(b,c) and h(a,c) times identity. -/
theorem covariance {A : Type} [Ring A] (a b c : A) :
    (a*b)*c-c*(a*b)=a*(b*c+c*b) - (a*c+c*a)*b := by
  simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.mul_assoc]
  grind only

theorem bracketDerivation {A : Type} [Ring A] (x c d : A) :
    x*(c*d)-(c*d)*x = (x*c-c*x)*d + c*(x*d-d*x) := by
  simp only [AddCommGroup.sub_eq_add_neg, Semiring.left_distrib,
    Semiring.right_distrib, Semiring.mul_assoc, Ring.neg_mul, Ring.mul_neg]
  grind only

end G2.Hyper
