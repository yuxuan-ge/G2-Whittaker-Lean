import G2.Frequency
import G2.Albert
import G2.Exchange
import G2.Orientation

/-! A4. Cross the actual Albert and graph columns with lattice brackets.
Projecting a single root slot to a bivector uses its raw coefficient
and the corresponding (unit) sign, not a duality assumption. -/
namespace G2.Pin
open G2.Spin
set_option maxHeartbeats 20000000
set_option maxRecDepth 18000
def signedLift (pos : Bool) (b : Blade) := if pos then image b else lowered (image b)
def albertOff (p : Pair) (pos s : Bool) := signedLift pos (Albert.blade p pos s)
def yPart (m : Nat) := times (if (bits m).length = 1 then -1 else 1) (packetRoot m)
def indices (l : Nat) := (List.range 8).filter fun m => (bits m).length + 2 == l
def packetAt (l : Nat) := (indices l).map yPart
def liftY (pos : Bool) (x : X) := if pos then x else lowered x
def bivCoeff (r : Pair) (x : X) :=
  if x.2 == (biv r).2 then x.1 * (biv r).1 else 0
def rawMixed (pos : Bool) (l : Nat) (p : Pair) (s : Bool) (r : Pair) :=
  let z := albertOff p (!pos) s
  ((packetAt l).map fun x => bivCoeff r (act (liftY pos x) z)).sum
def mixedCheck (pos : Bool) :=
  Albert.middle.all fun l => Albert.cols.all fun (p,s) =>
    let y := Albert.deriv pos l (Albert.elem (!pos) s)
    Q.rows.all fun r => rawMixed pos l p s r == Albert.entry p y r
theorem mixedToAlbert : mixedCheck true = true ∧ mixedCheck false = true := by
  decide +kernel

def radical (c : Q.Column) := Q.rows.filterMap fun p =>
  let k := Q.coeff c p
  if k == 0 then none else some (times k (biv p))
def rawZero (pos : Bool) (l : Nat) (c : Q.Column) :=
  ((radical c).flatMap fun u =>
    (packetAt l).map fun x => act (liftY pos x) u).filter (·.1 != 0)
def zeroCheck (pos : Bool) :=
  Albert.middle.all fun l => Q.columns.all fun c =>
    let x := Albert.deriv pos l (Albert.qColumn c)
    if c.1 = c.2.1 then decide (x = G2.Oct.zO) && (rawZero pos l c).isEmpty
    else ((Albert.encode (c.1,c.2.1) pos x).map fun b =>
      (Albert.single b).map (signedLift pos)) == some (rawZero pos l c)
theorem zeroToAlbert : zeroCheck true = true ∧ zeroCheck false = true ∧
    radical (2,2,4) = [delta33] ∧
    (Q.columns.all fun c => (radical c).length == 1) = true := by decide +kernel

def centralSum (l r : Nat) :=
  ((packetAt l).map fun x => ((packetAt r).map fun y => pair x y).sum).sum
theorem centralToAlbert :
    (Albert.middle.all fun l =>
      packetAt l == (Albert.packet l).map image &&
      Albert.middle.all fun r =>
        centralSum l r == Albert.pairPackets l r &&
        G2.Oct.basis.all fun v =>
          decide (G2.Oct.bracket l r v = G2.Oct.sc (centralSum l r) (G2.Oct.Y 6 v))) = true ∧
    centralSum 2 5 = -1 ∧ centralSum 3 4 = -3 := by decide +kernel

def offWt (pos s : Bool) (p : Pair) : Roots.V :=
  let i := Albert.rest p + if s then 4 else 1
  (⟨if pos then 1 else -1,0,0,0,0,0,0⟩ : Roots.V) + Roots.d - Roots.f i
theorem endpoints :
    (Albert.cols.all fun (p,s) =>
      let x := albertOff p true s
      let y := albertOff p false s
      let k : Int := if s then 1 else -1
      geom x.2 == offWt true s p && geom y.2 == offWt false s p &&
      lowered x == times k y && act eTheta y == times k x &&
      (Albert.middle.all fun l => (packetAt l).all fun z =>
        act z x == zero && act (lowered z) y == zero)) = true := by decide +kernel

/-- One specialization combines (A.1), (A.5), (A.6), and the oriented
bracket in (9.2). The functional on the graph is the bracket into the
chosen theta line. The Heisenberg word here is in root coordinates. -/
theorem comparison {R : Type} [Lean.Grind.CommRing R]
    (z : Nat → R) (u v : Five R) (x : R × Five R × R)
    (a q h₄ h₅ h₆ c d r s b f c' d' r' s' b' f' c'' d'' r'' s'' b'' f'' b₃₃ h₁₂ h₂₃ : R) (w : G2.Oct.O R) :
    (G2.Oct.freq b₃₃ (G2.Oct.nonneg c d r s b f) (G2.Oct.nonneg c' d' r' s' b' f')
      (G2.Oct.nonneg c'' d'' r'' s'' b'' f'') -
      (G2.Oct.V (z 0) a q h₄ h₅ h₆ (G2.Oct.span 0 1 0)).s₁ +
      (G2.Oct.V (z 0) a q h₄ h₅ h₆ (G2.Oct.span 0 0 1)).t₂ + h₁₂ - h₂₃ =
        b₃₃ - r'' - z 0 - a + h₁₂ - h₂₃) ∧
    G2.Oct.expY 1 (z 0) (G2.Oct.Y 2 (G2.Oct.expY 1 (-(z 0)) w)) =
      G2.Oct.add (G2.Oct.Y 2 w) (G2.Oct.add (G2.Oct.sc (-(z 0)) (G2.Oct.Y 3 w))
        (G2.Oct.add (G2.Oct.sc (z 0*z 0) (G2.Oct.Y 4 w))
          (G2.Oct.sc (z 0*z 0*z 0) (G2.Oct.Y 5 w)))) ∧
    evalPoly z direct * evalPoly z (pf false 3 six) = -evalPoly z (pf true 3 six) ∧
    central u v = Spin.dot u v ∧
    aAct u 1 (cAct v 1 (aAct u (-1) (cAct v (-1) x))) =
      (x.1 + central u v * x.2.2,x.2.1,x.2.2) := by
  exact ⟨G2.Oct.pinOne b₃₃ c d r s b f c' d' r' s' b' f' c'' d'' r'' s'' b'' f'' (z 0) a q h₄ h₅ h₆ h₁₂ h₂₃,
    G2.Oct.adPolynomial _ _,(sameFrequency z).2,bilinearCentral u v,exchange u v x⟩
end G2.Pin
