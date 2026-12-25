import G2.Dictionary
import G2.PureSwitch

/-! A3–A4. Recompute the signed moments in the root lattice. The graph
coefficients are the divided exterior expansion from Spin.graph.
No lifting of an analytic model occurs in this module. -/
namespace G2.Pin
open G2.Spin
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
def A (i : Nat) := dif i (3+i)
def packetRoot (m : Nat) := (bits m).foldr (fun i y => act (A i) y) eBeta
def lowered (x : X) := act (opp eTheta) x
def thetaCoeff (x : X) := if x.2 == eTheta.2 then x.1 else 0
def pair (x y : X) := thetaCoeff (act x y)
theorem packetStrings :
    ((List.range 8).all fun m =>
      packetRoot m == image (B m) &&
      geom (packetRoot m).2 == Roots.b ((bits m).map (·+1)) &&
      ((List.range 3).all fun i =>
        act (A i) (packetRoot m) ==
          (if m.testBit i then zero else packetRoot (m ^^^ (1 <<< i))) &&
        act (opp (A i)) (packetRoot m) ==
          (if m.testBit i then packetRoot (m ^^^ (1 <<< i)) else zero))) = true ∧
    ((List.range 3).all fun i => (List.range 3).all fun j =>
      act (A i) (A j) == zero && torus (A i) (A j) == 0) = true ∧
    ((List.range 8).all fun i => (List.range 8).all fun j =>
      act (packetRoot i) (packetRoot j) ==
        times (if j = 7-i then parity ((bits i).length + 1) else 0) eTheta) = true ∧
    act eBeta (packetRoot 7) = times (-1) eTheta := by decide +kernel

theorem lowerSpin :
    (oddBasis.all fun b =>
      let x := image b
      let y := lowered x
      y.1.natAbs == 1 && y.2 == x.2 + (-eTheta.2) &&
      act eTheta y == x && act eTheta x == zero && lowered y == zero &&
      dot eTheta.2 x.2 == 1 && dot eTheta.2 y.2 == -1) = true := by decide +kernel

def dual (b : Blade) := image (Switch.change b)
theorem dualAction :
    (Switch.evenBasis.all fun b =>
      ((List.range 3).all fun i =>
        act (A i) (dual b) == dual (iota i (iota (i+3) b)) &&
        act (opp (A i)) (dual b) == dual (Spin.eps (i+3) (Spin.eps i b))) &&
      act eBeta (dual b) == (if b.2 == 0 then times (-1) eTheta else zero)) = true := by
  decide +kernel

/-- The action on the first variable uses the lattice bracket. Test
the corresponding infinitesimal dual action on the entire even basis. -/
theorem transposePackets :
    ((List.range 8).all fun m => Switch.evenBasis.all fun b =>
      (List.range 3).all fun i =>
        pair (act (A i) (packetRoot m)) (dual b) ==
          -pair (packetRoot m) (dual (iota i (iota (i+3) b)))) = true := by
  decide +kernel

/-- Evaluate the graph on the *adjoint* polynomial by raw brackets.
Variable 0 is t. The other labels and monomial order are R1's.
No contraction exponential or Pfaffian occurs on the left. -/
def direct : Poly :=
  (List.range 8).flatMap fun m =>
    graph.filterMap fun (b,z) =>
      let k := pair (packetRoot m) (dual b)
      if k == 0 then none else some (k, List.replicate (bits m).length 0 ++ z)
theorem adjointToGraph :
    direct.Perm momentPoly ∧ direct.Perm (pf true 3 six) := by
  have h : direct.Perm momentPoly := by
    apply List.isPerm_iff.mp
    decide +kernel
  exact ⟨h,h.trans momentMatching⟩
theorem sameFrequency {R : Type} [Lean.Grind.CommRing R] (z : Nat → R) :
    evalPoly z direct = evalPoly z momentPoly ∧
    evalPoly z direct * evalPoly z (pf false 3 six) = -evalPoly z (pf true 3 six) := by
  rw [permEval z adjointToGraph.1]
  exact ⟨rfl, fourMoments z⟩
end G2.Pin
