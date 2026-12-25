import G2.RootGroupData
import G2.RootGroupAction
namespace G2.Pin.RootGroup
open G2.Pin
open Lean.Grind
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

theorem centralWords : ((A++C).all fun r => slots.all (commuteTest eBeta r)) = true := by
  rcases literalData with ⟨_,ha,hc,_,_,hb,hs⟩
  rw [ha,hc,hb,hs]
  decide +kernel

section Action
variable {R : Type} [CommRing R]
theorem centerCommutes (v : Slot → R) (x y : R) (r : X) (hr : r ∈ A++C)
    (s : Slot) (hs : s ∈ slots) :
    transposeAct r y (transposeAct eBeta x v) s =
      transposeAct eBeta x (transposeAct r y v) s := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp centralWords r hr) s hs
  have e := sound v x y _ _ h
  change eval v x y (word [(eBeta,t),(r,u)] (atom s)) =
    eval v x y (word [(r,u),(eBeta,t)] (atom s)) at e
  rw [evalWord,evalWord] at e
  simpa [List.foldl,unitT,unitU] using e
end Action
end G2.Pin.RootGroup
