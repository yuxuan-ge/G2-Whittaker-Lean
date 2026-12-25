import G2.FiniteRootAction
/-! Compose all matched exchanges with independent parameters.  The
pointwise pair relations are used only as certified endomorphism identities. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
set_option maxHeartbeats 12000000
noncomputable section
variable {R : Type} [CommRing R]

theorem foldCommuteOne (L : List (X × R)) (r : X) (z : R)
    (h : ∀ p ∈ L, ∀ v : Coord R,
      actF r z (actF p.1 p.2 v) = actF p.1 p.2 (actF r z v)) (v : Coord R) :
    actF r z (foldF L v) = foldF L (actF r z v) := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, ∀ v : Coord R,
        actF r z (actF q.1 q.2 v) = actF q.1 q.2 (actF r z v) :=
      fun q hq => h q (by simp [hq])
    change actF r z (foldF ps (actF p.1 p.2 v)) =
      foldF ps (actF p.1 p.2 (actF r z v))
    rw [ih ht,hp]

theorem foldCenter (L : List (X × R)) (h : ∀ p ∈ L, p.1 ∈ A++C) (z : R) (v : Coord R) :
    actF eBeta z (foldF L v) = foldF L (actF eBeta z v) := by
  apply foldCommuteOne
  intro p hp w
  exact (rootFCenter w p.1 (h p hp) z p.2).symm

structure ExchangeRow (R : Type) where
  p : X × X
  x : R
  y : R

def aWord (L : List (ExchangeRow R)) : List (X × R) := L.map fun row => (row.p.1,row.x)
def cWord (L : List (ExchangeRow R)) : List (X × R) := L.map fun row => (row.p.2,row.y)
def phase (L : List (ExchangeRow R)) : R := L.foldr (fun p s => p.x*p.y+s) 0

/-- The entire Heisenberg exchange, with no specializing of parameters. -/
theorem exchangeRows (L : List (ExchangeRow R))
    (h : ∀ r ∈ L, r.p ∈ A.zip C)
    (hd : L.Pairwise fun r q => r.p.1 ≠ q.p.1) (v : Coord R) :
    foldF (cWord L) (foldF (aWord L) v) =
      foldF (aWord L) (foldF (cWord L) (actF eBeta (phase L) v)) := by
  induction L generalizing v with
  | nil =>
    change v = actF eBeta 0 v
    rw [rootFZero]
  | cons r tail ih =>
    have hr := h r (by simp)
    have ht : ∀ q ∈ tail, q.p ∈ A.zip C := fun q hq => h q (by simp [hq])
    have hp : ∀ q ∈ tail, r.p.1 ≠ q.p.1 := (List.pairwise_cons.mp hd).1
    have hd' := (List.pairwise_cons.mp hd).2
    have bAcross (w : Coord R) :
        actF r.p.2 r.y (foldF (aWord tail) w) =
          foldF (aWord tail) (actF r.p.2 r.y w) := by
      apply foldCommuteOne
      intro p hp' u
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
      exact rootFOffPair u q.p r.p (ht q hq) hr (Ne.symm (hp q hq)) q.x r.y
    have aAcross (w : Coord R) :
        actF r.p.1 r.x (foldF (cWord tail) w) =
          foldF (cWord tail) (actF r.p.1 r.x w) := by
      apply foldCommuteOne
      intro p hp' u
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
      exact (rootFOffPair u r.p q.p hr (ht q hq) (hp q hq) r.x q.y).symm
    have ha : r.p.1 ∈ A++C := List.mem_append_left _ (memZipParts hr).1
    have hb : r.p.2 ∈ A++C := List.mem_append_right _ (memZipParts hr).2
    change foldF (cWord tail) (actF r.p.2 r.y (foldF (aWord tail) (actF r.p.1 r.x v))) =
      foldF (aWord tail) (actF r.p.1 r.x (foldF (cWord tail)
        (actF r.p.2 r.y (actF eBeta (r.x*r.y+phase tail) v))))
    rw [bAcross,rootFPaired _ _ _ hr,ih ht hd']
    rw [← rootFCenter _ _ ha,← aAcross]
    rw [← rootFCenter _ _ hb]
    rw [rootFAdd eBeta inActiveBeta]

-- The actual signed root list from R4, in the paper's order.
def pairRows (x y : G2.Spin.Five R) : List (ExchangeRow R) :=
  let get := fun i => (A.zip C)[i]?.getD (eBeta,eBeta)
  [⟨get 0,x.1,y.1⟩,
   ⟨get 1,x.2.1,y.2.1⟩,
   ⟨get 2,x.2.2.1,y.2.2.1⟩,
   ⟨get 3,x.2.2.2.1,y.2.2.2.1⟩,
   ⟨get 4,x.2.2.2.2,y.2.2.2.2⟩]

def az (x : G2.Spin.Five R) := aWord (pairRows x x)
def cz (y : G2.Spin.Five R) := cWord (pairRows y y)
theorem rowMembership (x y : G2.Spin.Five R) (r : ExchangeRow R) (h : r ∈ pairRows x y) :
    r.p ∈ A.zip C := by
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> subst r <;> dsimp only <;> rw [literalData.2.1,literalData.2.2.1] <;> simp [aLit,cLit]
theorem rowDistinct (x y : G2.Spin.Five R) :
    (pairRows x y).Pairwise fun p q => p.p.1 ≠ q.p.1 := by
  simp only [pairRows,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false]
  repeat' apply And.intro
  · intro a h
    rcases h with h|h|h|h <;> subst a <;> dsimp only <;> decide +kernel
  · intro a h
    rcases h with h|h|h <;> subst a <;> dsimp only <;> decide +kernel
  · intro a h
    rcases h with h|h <;> subst a <;> dsimp only <;> decide +kernel
  · intro a h
    subst a
    dsimp only
    decide +kernel
  · simp
  · exact List.Pairwise.nil
theorem rowPhase (x y : G2.Spin.Five R) : phase (pairRows x y) = G2.Spin.dot x y := by
  simp [phase,pairRows,G2.Spin.dot]
  grind

theorem fiveExchange (x y : G2.Spin.Five R) (v : Coord R) :
    foldF (cz y) (foldF (az x) v) =
      foldF (az x) (foldF (cz y) (actF eBeta (G2.Spin.dot x y) v)) := by
  have h := exchangeRows (pairRows x y) (rowMembership x y) (rowDistinct x y) v
  rw [rowPhase] at h
  exact h
end
end G2.Pin.RootGroup
