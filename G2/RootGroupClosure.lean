import G2.RootGroupData
namespace G2.Pin.RootGroup
open G2.Pin
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem activeNorm : (active.all fun r => decide (dot r.2 r.2 = 2)) = true := by
  rw [literalData.2.2.2.2.1]
  decide +kernel

theorem activeRoot (r : X) (hr : r ∈ active) : r.2 ∈ deck := by
  exact (normTwo _).mp (of_decide_eq_true (List.all_eq_true.mp activeNorm r hr))

theorem rootSlot (r : L) : Slot.root r ∈ slots ↔ r ∈ deck := by
  simp [slots,List.mem_map]

theorem cartanSlot (i : Nat) : Slot.cartan i ∈ slots ↔ i < 7 := by
  simp [slots,List.mem_map]

theorem firstClosed (r : X) (hr : r ∈ active) (s : Slot) (hs : s ∈ slots)
    (q : Slot × Int) (hq : q ∈ first r s) : q.1 ∈ slots := by
  cases s with
  | cartan i =>
    simp only [first,List.mem_singleton] at hq
    rw [hq]
    exact (rootSlot _).mpr (activeRoot r hr)
  | root a =>
    have ha := (rootSlot a).mp hs
    simp only [first] at hq
    split at hq
    · obtain ⟨⟨c,i⟩,hi,he⟩ := List.mem_map.mp hq
      rw [← he]
      apply (cartanSlot _).mpr
      have h := (List.mem_zipIdx hi).2.1
      simpa [coords] using h
    · split at hq
      · rename_i hn
        simp only [List.mem_singleton] at hq
        rw [hq]
        exact (rootSlot _).mpr ((closedStrings r.2 a (activeRoot r hr) ha).mpr hn)
      · simp at hq

theorem secondClosed (r : X) (hr : r ∈ active) (s : Slot) (hs : s ∈ slots)
    (q : Slot × Int) (hq : q ∈ second r s) : q.1 ∈ slots := by
  cases s with
  | cartan i => simp [second] at hq
  | root a =>
    simp only [second] at hq
    split at hq
    · simp only [List.mem_singleton] at hq
      rw [hq]
      exact (rootSlot _).mpr (activeRoot r hr)
    · simp at hq

end G2.Pin.RootGroup
