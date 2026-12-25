import G2.RootGroupData
namespace G2.Pin.RootGroup
open G2.Pin
set_option maxHeartbeats 10000000
def nonnegativeTest (r q : X) : Bool :=
  decide (r = q ∨ (r.2 ≠ q.2 ∧ (dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1)))
theorem sameAAngles : (aLit.all fun r => aLit.all (nonnegativeTest r)) = true := by decide +kernel
theorem sameCAngles : (cLit.all fun r => cLit.all (nonnegativeTest r)) = true := by decide +kernel
theorem commonIAngles : (iLit.all fun r => (aLit++cLit++iLit++[betaLit]).all (nonnegativeTest r)) = true := by decide +kernel
end G2.Pin.RootGroup
