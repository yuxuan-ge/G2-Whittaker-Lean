import G2.Dictionary

/-! A3. The e-polarization is obtained by interchanging creation and
deletion in slots 3,4,5 (zero based). It is the module, not its dual. -/
namespace G2.Pin
open G2.Spin
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def eCreate (i : Nat) := if i < 3 then Spin.eps i else iota i
def eDelete (i : Nat) := if i < 3 then iota i else Spin.eps i
def eChange (b : Blade) := scale b.1 ((bits b.2).foldr eCreate bet)
def evens := blades.filter fun b => (bits b.2).length % 2 == 0
def eImage (b : Blade) := image (eChange b)
def U (p : Pair) : X :=
  if p.2 < 3 then biv p else
  if p.1 < 3 then dif p.1 p.2 else times (-1) (opp (biv p))
def G (p : Pair) := act (U p) eBeta
theorem exteriorE :
    (blades.all fun b => (eChange b).1.natAbs == 1 &&
      six.all fun i => eChange (Spin.eps i b) == eCreate i (eChange b) &&
        eChange (iota i b) == eDelete i (eChange b)) = true ∧
    ((evens.map fun b => (eChange b).2).isPerm (oddBasis.map Prod.snd)) = true ∧
    (evens.all fun b => geom (eImage b).2 == Roots.γ ((bits b.2).map (·+1))) = true ∧
    eImage vac = eBeta := by decide +kernel

theorem orientation :
    (pairs.all fun p =>
      let r := Roots.e (p.1+1) + Roots.e (p.2+1)
      geom (U p).2 == r && torus (U p) (opp (U p)) == (U p).2 &&
      geom (G p).2 == Roots.β + r && G p == eImage (up p vac) &&
      act (opp (U p)) eBeta == zero &&
      act (opp (U p)) eTheta == zero) = true ∧
    p4.map (fun p => (G p).1) = [-1,-1,-1,-1,1] := by decide +kernel

def column (p q : Pair) := act (opp (U p)) (G q)
theorem centralMatrix :
    (pairs.all fun p => pairs.all fun q =>
      column p q == (if p = q then eBeta else zero) &&
      act (opp (U p)) (opp (U q)) == zero && act (G p) (G q) == zero &&
      act (G p) eBeta == zero) = true := by decide +kernel

def delta33 := biv (2,5)
def kappa := biv (4,5)
def rootOne := dif 2 4
/-- -r₂ has f-subset {4}, one-based. Its unit is the exterior w₁. -/
def rootTwo := opp (image (1,8))
def stringTest (r hi lo : X) (s : Int) : Bool :=
  (hi.2 == r.2 + lo.2) && dot r.2 hi.2 == 1 && dot r.2 lo.2 == -1 &&
  torus r (opp r) == r.2 && act r hi == zero && act (opp r) lo == zero &&
  act (opp r) hi == times s lo && act r lo == times s hi
theorem strings :
    geom delta33.2 = Roots.δ ∧ geom kappa.2 = Roots.κ ∧
    geom rootOne.2 = Roots.r₁ ∧ geom rootTwo.2 = Roots.r₂ ∧
    stringTest rootOne delta33 kappa 1 = true ∧
    stringTest rootTwo kappa eBeta (-1) = true ∧
    Spin.weyl (1 : Int) (-1) (-1) (1,0) = (0,1) ∧
    Spin.weyl (-1 : Int) 1 1 (1,0) = (0,1) ∧
    Spin.weyl (1 : Int) 1 1 (1,0) = (0,-1) ∧
    Spin.weyl (-1 : Int) 1 1 (-1,0) = (0,-1) := by decide +kernel

/-- The coordinate of the central bracket in the beta basis, reduced
from raw lattice coordinates. The guard rejects any different root. -/
def coeff (p q : Pair) : Int :=
  let x := column p q
  if x.2 == eBeta.2 then x.1*eBeta.1 else 0

section Linear
variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast
def values (v : Five R) : List (Pair × R) :=
  p4.zip [v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2]
def central (u v : Five R) : R :=
  (values u).foldr (fun (p,a) t =>
    a * ((values v).foldr (fun (q,b) s => (Int.cast (coeff p q) : R) * b + s) 0) + t) 0
def matrix5 : List (List Int) := p4.map fun p => p4.map (coeff p)
theorem fiveByFive : matrix5 =
    [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] := by decide +kernel
theorem bilinearCentral (u v : Five R) : central u v = Spin.dot u v := by
  have pl : p4 = [(0,3),(1,3),(2,3),(3,4),(3,5)] := Spin.pairing.1
  have hm := fiveByFive
  simp only [matrix5,pl,List.map_cons,List.map_nil,List.cons.injEq] at hm
  simp only [central,values,pl,List.zip,List.zipWith,List.foldr_cons,List.foldr_nil,Spin.dot]
  simp_all only [and_true]
  grind
theorem exchange (u v : Five R) (x : R × Five R × R) :
    aAct u 1 (cAct v 1 (aAct u (-1) (cAct v (-1) x))) =
      (x.1 + central u v * x.2.2,x.2.1,x.2.2) := by
  rw [bilinearCentral]
  exact (heisCommutator u v x).2.2
end Linear
end G2.Pin
