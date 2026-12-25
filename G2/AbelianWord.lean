import G2.ExchangeComposite
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
noncomputable section
variable {R : Type} [CommRing R]

theorem foldCommuteWords (L M : List (X × R)) (v : Coord R)
    (h : ∀ p ∈ L, ∀ q ∈ M, ∀ w : Coord R,
      actF q.1 q.2 (actF p.1 p.2 w) = actF p.1 p.2 (actF q.1 q.2 w)) :
    foldF M (foldF L v) = foldF L (foldF M v) := by
  induction M generalizing v with
  | nil => rfl
  | cons q qs ih =>
    have hq (w : Coord R) :
        actF q.1 q.2 (foldF L w) = foldF L (actF q.1 q.2 w) :=
      foldCommuteOne L q.1 q.2 (fun p hp => h p hp q (by simp)) w
    have ht : ∀ p ∈ L, ∀ q ∈ qs, ∀ w : Coord R,
        actF q.1 q.2 (actF p.1 p.2 w) = actF p.1 p.2 (actF q.1 q.2 w) :=
      fun p hp q hq => h p hp q (by simp [hq])
    change foldF qs (actF q.1 q.2 (foldF L v)) = foldF L (foldF qs (actF q.1 q.2 v))
    rw [hq,ih _ ht]

structure AddRow (R : Type) where
  r : X
  x : R
  y : R

def wx (L : List (AddRow R)) := L.map fun p => (p.r,p.x)
def wy (L : List (AddRow R)) := L.map fun p => (p.r,p.y)
def wsum (L : List (AddRow R)) := L.map fun p => (p.r,p.x+p.y)

theorem abelianMerge (L : List (AddRow R))
    (hr : ∀ p ∈ L, p.r ∈ active)
    (hc : ∀ p ∈ L, ∀ q ∈ L, ∀ w : Coord R,
      actF q.r q.y (actF p.r p.x w) =
        actF p.r p.x (actF q.r q.y w)) (v : Coord R) :
    foldF (wy L) (foldF (wx L) v) = foldF (wsum L) v := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := hr p (by simp)
    have ht : ∀ q ∈ ps, q.r ∈ active := fun q hq => hr q (by simp [hq])
    have hs : ∀ p ∈ ps, ∀ q ∈ ps, ∀ w : Coord R,
      actF q.r q.y (actF p.r p.x w) =
        actF p.r p.x (actF q.r q.y w) :=
      fun r hr' q hq => hc r (by simp [hr']) q (by simp [hq])
    have move (w : Coord R) : actF p.r p.y (foldF (wx ps) w) =
        foldF (wx ps) (actF p.r p.y w) := by
      apply foldCommuteOne
      intro q hq u
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hq
      exact hc r (by simp [hr']) p (by simp) u
    change foldF (wy ps) (actF p.r p.y (foldF (wx ps) (actF p.r p.x v))) =
      foldF (wsum ps) (actF p.r (p.x+p.y) v)
    rw [move,rootFAdd p.r hp,ih ht hs]

def fiveAdd (x y : G2.Spin.Five R) : G2.Spin.Five R :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2.1+y.2.2.2.1,x.2.2.2.2+y.2.2.2.2)

def aRows (x y : G2.Spin.Five R) : List (AddRow R) := (pairRows x y).map fun p => ⟨p.p.1,p.x,p.y⟩
def cRows (x y : G2.Spin.Five R) : List (AddRow R) := (pairRows x y).map fun p => ⟨p.p.2,p.x,p.y⟩
theorem aRowWords (x y : G2.Spin.Five R) :
    wx (aRows x y) = az x ∧ wy (aRows x y) = az y ∧ wsum (aRows x y) = az (fiveAdd x y) := by
  exact ⟨rfl,rfl,rfl⟩
theorem cRowWords (x y : G2.Spin.Five R) :
    wx (cRows x y) = cz x ∧ wy (cRows x y) = cz y ∧ wsum (cRows x y) = cz (fiveAdd x y) := by
  exact ⟨rfl,rfl,rfl⟩

theorem aRowMem (x y : G2.Spin.Five R) (p : AddRow R) (h : p ∈ aRows x y) : p.r ∈ A := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (memZipParts (rowMembership x y q hq)).1
theorem cRowMem (x y : G2.Spin.Five R) (p : AddRow R) (h : p ∈ cRows x y) : p.r ∈ C := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (memZipParts (rowMembership x y q hq)).2
theorem azMem (x : G2.Spin.Five R) (p : X × R) (h : p ∈ az x) : p.1 ∈ A := by
  change p ∈ aWord (pairRows x x) at h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (memZipParts (rowMembership x x q hq)).1
theorem czMem (x : G2.Spin.Five R) (p : X × R) (h : p ∈ cz x) : p.1 ∈ C := by
  change p ∈ cWord (pairRows x x) at h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (memZipParts (rowMembership x x q hq)).2
end
end G2.Pin.RootGroup
