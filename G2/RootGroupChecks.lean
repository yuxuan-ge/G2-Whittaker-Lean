import G2.RootGroup
namespace G2.Pin.RootGroup
open G2.Pin
open Lean.Grind
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem exchangeDiagonal : ((A.zip C).all fun (a,b) => slots.all (exchangeTest a b)) = true := by
  decide +kernel

end G2.Pin.RootGroup
