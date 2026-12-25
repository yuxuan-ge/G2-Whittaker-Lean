import G2.Spin

/-! Switch from even forms on v(W) to odd forms in the M polarization.
Here the even empty blade is the frequency dual to β, not β itself. -/
namespace G2.Switch
open G2.Spin
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

def create (i : Nat) := if i < 3 then iota i else eps i
def delete (i : Nat) := if i < 3 then eps i else iota i
def change (b : Blade) : Blade := scale b.1 ((bits b.2).foldr create (1,7))
def evenBasis := blades.filter fun b => (bits b.2).length % 2 == 0

/-- The parity switch intertwines both Clifford generators, including
    their signs. The λ_{(a,b)}=(-b,a) coordinates fix the convention. -/
theorem changeClifford :
    (blades.all fun b => six.all fun i =>
      change (eps i b) == create i (change b) &&
      change (iota i b) == delete i (change b)) = true := by
  decide +kernel

theorem paritySwitch :
    ((evenBasis.map (fun b => (change b).2)).Perm (oddBasis.map Prod.snd)) ∧
    (blades.all fun b => (change b).1.natAbs == 1) = true ∧
    change vac = (1,7) ∧ topPair bet (change vac) = -1 := by
  constructor
  · apply List.isPerm_iff.mp
    decide +kernel
  · decide +kernel

def degreeOne := evenBasis.filter fun b => (bits (change b).2).length == 1
def fifth (i : Nat) : Blade := (1,63 - (1 <<< i))
def rows := six.map fifth

/-- Each degree-five root row is evaluated on all 32 even blades, in
    particular on mixed four-fold products. No other columns contribute. -/
theorem rowsDplus :
    rows.Perm (oddBasis.filter fun b => (bits b.2).length == 5) ∧
    degreeOne.map Prod.snd = [3,5,6,15,23,39] ∧
    degreeOne.map change = [(-1,4),(1,2),(-1,1),(1,8),(1,16),(1,32)] ∧
    (rows.map fun r => degreeOne.map (fun b => topPair r (change b))) =
      [[0,0,-1,0,0,0],[0,-1,0,0,0,0],[-1,0,0,0,0,0],
       [0,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,-1]] ∧
    (evenBasis.all fun b => degreeOne.contains b ||
      rows.all (fun r => topPair r (change b) == 0)) = true := by
  constructor
  · apply List.isPerm_iff.mp
    decide +kernel
  · decide +kernel

end G2.Switch
