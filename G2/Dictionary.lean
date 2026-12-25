import G2.Pinning
import G2.Spin

/-! A2–A3. Signed change of basis into the lattice model. Indices 0..5.
Eij substitutes j by i. Wedge(i,j) has i < j; opposite deletes i first.
No spin operator is used to define the lattice structure constants. -/
namespace G2.Pin
open G2.Spin
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
def make (u v w i j k g : Int) : L :=
  let h := (u+v+w+i+j+k)/2
  ⟨u,u+v,u+v+w,u+v+w+i,h-k,h,g⟩
def wt (m : Nat) : L :=
  let t := fun (i : Nat) => if m.testBit i then (1 : Int) else 0
  make (t 0) (t 1) (t 2) (t 3) (t 4) (t 5 - 1) 1
def oddSign (m : Nat) : Int :=
  if m.testBit 5 && (bits m).length == 3 then -1 else 1
def image (b : Blade) : X :=
  if b.1 = 0 then zero else (b.1 * oddSign b.2,wt b.2)
def eBeta : X := (-1,wt 56)
def eTheta : X := (1,lat Roots.θ)
def rho : X := (1,wt 32)
def dif (i j : Nat) : X :=
  let t := fun k => Spin.delta i k - Spin.delta j k
  (if i < j then 1 else -1, make (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) 0)
def biv (p : Pair) : X :=
  let t := fun k => Spin.delta p.1 k + Spin.delta p.2 k
  (if p.2 = 5 then 1 else -1,make (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) 0)
def dir (p : Pair) : List X :=
  [dif p.1 p.2,dif p.2 p.1,biv p,opp (biv p)]
def orth := pairs.flatMap dir
def nodes := ((List.range 5).map fun i => dif i (i+1)) ++ [biv (4,5),rho]
def rF (i : Nat) := Roots.f (i+1)
theorem dictionary :
    nodes = simple.map (1,·) ∧
    (pairs.all fun (i,j) => dif j i == opp (dif i j) &&
        geom (dif i j).2 == rF i - rF j && geom (biv (i,j)).2 == rF i + rF j) = true ∧
    orth.length = 60 ∧ Roots.same (orth.map (fun x => geom x.2)) Roots.d6 = true ∧
    (oddBasis.all fun b => (image b).1.natAbs == 1 &&
      geom (image b).2 == Roots.fromF ((bits b.2).map (·+1))) = true ∧
    (oddBasis.filter fun b => (image b).1 == -1).length = 10 ∧
    image bet = eBeta ∧ geom eBeta.2 = Roots.β ∧ geom rho.2 = Roots.ρ ∧
    act (opp (biv (3,4))) eBeta = rho ∧ act (biv (3,4)) rho = eBeta ∧
    act (biv (3,4)) eBeta = zero ∧ act (opp (biv (3,4))) rho = zero ∧
    torus rho (opp rho) = rho.2 ∧ act (opp rho) eBeta = times (-1) (biv (3,4)) ∧
    act rho (opp eBeta) = opp (biv (3,4)) := by decide +kernel

/-- A specific Chevalley representative on each nonsimple root, using
the raw lattice orientation on the positive spin chamber before change
of basis. The theta sign will be tested against both models. -/
def allLines := orth ++ [eTheta,opp eTheta] ++ oddBasis.map image ++ oddBasis.map (opp ∘ image)
theorem fullDeck : allLines.length = 126 ∧
    Roots.same (allLines.map fun x => geom x.2) Roots.roots = true ∧
    (allLines.all fun x => x.1.natAbs == 1 && dot x.2 x.2 == 2 &&
      act x (opp x) == zero && torus x (opp x) == x.2) = true := by decide +kernel

def substOp (i j : Nat) (b : Blade) := Spin.eps i (iota j b)
def occ (b : Blade) (i : Nat) : Int := if b.2.testBit i then 1 else 0
def simpleAction (p : Pair) (b : Blade) :=
  let x := image b
  let i := p.1
  let j := p.2
  act (dif i j) x == image (substOp i j b) &&
  act (dif j i) x == image (substOp j i b) &&
  act (biv p) x == image (up p b) &&
  act (opp (biv p)) x == image (down p b) &&
  dot (dif i j).2 x.2 == occ b i - occ b j &&
  dot (biv p).2 x.2 == occ b i + occ b j - 1
theorem allOperators : (pairs.all fun p => oddBasis.all (simpleAction p)) = true := by
  decide +kernel
theorem rootPairing : (oddBasis.all fun a => oddBasis.all fun b =>
    act (image a) (image b) == times (topPair a b) eTheta) = true := by
  decide +kernel
end G2.Pin
