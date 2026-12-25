import G2.PureEntry

/-! Finite-dimensional elimination for the projection of a pure annihilator.
Only field arithmetic, no rank or linear-algebra package. -/
namespace G2.Rank
open Lean.Grind G2.Entry
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

abbrev Arr (n : Nat) (K : Type) := Fin n → K
variable {K : Type} [Field K] {n : Nat}
def sum (x y : Arr n K) (a : K) : Arr n K := fun i => x i + a*y i
def linear (A : Arr n K → Arr n K) : Prop :=
  ∀ x y a i, A (sum x y a) i = A x i + a*A y i
def skip (i : Fin (n+1)) (j : Fin n) : Fin (n+1) := if j.succ = i then 0 else j.succ
theorem cover (i k : Fin (n+1)) : k = i ∨ ∃ j : Fin n, skip i j = k := by
  by_cases he : k = i
  · exact Or.inl he
  right
  induction k using Fin.cases with
  | zero =>
    have hi : 0 < i.val := Nat.pos_of_ne_zero (fun hz => he (Fin.ext hz.symm))
    let j : Fin n := ⟨i.val - 1,by omega⟩
    have hj : j.succ = i := by apply Fin.ext; simp only [j,Fin.val_succ]; omega
    exact ⟨j,by simp [skip,hj]⟩
  | succ k => exact ⟨k,by simp [skip,he]⟩

def push (x : Arr n K) : Arr (n+1) K := Fin.cases 0 x
def unit0 : Arr (n+1) K := Fin.cases 1 (fun _ => 0)
theorem pushLinear (x y : Arr n K) (a : K) :
    push (sum x y a) = sum (push x) (push y) a := by
  funext i
  induction i using Fin.cases with
  | zero => simp [push,sum,Semiring.mul_zero,Semiring.add_zero]
  | succ i => simp [push,sum]

/-- Eliminate one nonzero coordinate of A(e₀), identify the remaining
    rows with Fin n, and recurse on the trivial kernel. -/
theorem onto (A : Arr n K → Arr n K) (hl : linear A)
    (hk : ∀ x, (∀ i, A x i = 0) → ∀ j, x j = 0) (b : Arr n K) :
    ∃ x, ∀ j, A x j = b j := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    have he : ∃ i, A unit0 i ≠ 0 := by
      apply Classical.byContradiction
      intro ha
      have hz : ∀ i, A unit0 i = 0 := fun i => Classical.byContradiction fun hi => ha ⟨i,hi⟩
      exact Field.zero_ne_one (α := K) (by simpa [unit0] using (hk unit0 hz 0).symm)
    obtain ⟨i,hp⟩ := he
    let t := (A unit0 i)⁻¹
    have ht : t * A unit0 i = 1 := Field.inv_mul_cancel hp
    let lift (x : Arr n K) := sum (push x) unit0 (-(A (push x) i) * t)
    have kill (x : Arr n K) : A (lift x) i = 0 := by
      unfold lift
      rw [hl]
      grind
    let L (x : Arr n K) (j : Fin n) := A (lift x) (skip i j)
    have hL : linear L := by
      intro x y a j
      have hli : lift (sum x y a) = sum (lift x) (lift y) a := by
        unfold lift
        rw [pushLinear,hl]
        funext k
        simp only [sum]
        grind
      unfold L
      rw [hli,hl]
    have kL : ∀ x, (∀ j, L x j = 0) → ∀ j, x j = 0 := by
      intro x hx j
      have h : ∀ k, A (lift x) k = 0 := by
        intro k
        rcases cover i k with rfl | ⟨q,rfl⟩
        · exact kill x
        · exact hx q
      have hz := hk (lift x) h j.succ
      simpa [lift,sum,push,unit0,Semiring.mul_zero,Semiring.add_zero] using hz
    obtain ⟨x,hx⟩ := ih L hL kL (fun j => b (skip i j) - b i*t*A unit0 (skip i j))
    refine ⟨sum (lift x) unit0 (b i*t),?_⟩
    intro k
    rw [hl]
    rcases cover i k with hk' | ⟨j,rfl⟩
    · rw [hk',kill]
      grind
    · have he' := hx j
      unfold L at he'
      grind

def pack (x : Col K) : Arr 6 K := fun i =>
  match i.val with
  | 0 => x.1.1
  | 1 => x.1.2.1
  | 2 => x.1.2.2
  | 3 => x.2.1
  | 4 => x.2.2.1
  | _ => x.2.2.2

omit [Field K] in
theorem packExt (x y : Col K) (h : ∀ i, pack x i = pack y i) : x = y := by
  exact Prod.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2))) (Prod.ext (h 3) (Prod.ext (h 4) (h 5)))

/-- Six independent annihilators via a linear combination map. Injectivity
    is expressed as independence of the two projections *jointly*. -/
def pure (F : Even K) : Prop :=
  ∃ a b : Arr 6 K → Col K,
    linear (fun x => pack (a x)) ∧ linear (fun x => pack (b x)) ∧
    (∀ x, a x = (z,z) → b x = (z,z) → ∀ i, x i = 0) ∧ (∀ x, ann F (a x) (b x))

theorem projects (F : Even K) (h : pure F) : ∀ s, ∃ y, ann F s y := by
  obtain ⟨a,b,ha,_,hk,hann⟩ := h
  have inj : ∀ x, (∀ i, pack (a x) i = 0) → ∀ j, x j = 0 := by
    intro x hx
    have he : a x = (z,z) := by
      apply packExt
      intro i
      rw [hx]
      unfold pack
      split <;> rfl
    have hb := (linGraph F (a x) (b x)).mp (hann x).1
    rw [he] at hb
    apply hk x he
    rw [hb]
    simp only [app,Coord.add,Coord.mv,Coord.dot,z,Prod.mk.injEq]
    grind
  intro s
  obtain ⟨x,hx⟩ := onto (fun x => pack (a x)) ha inj (pack s)
  have he := packExt (a x) s hx
  rw [← he]
  exact ⟨b x,hann x⟩

theorem pureNormalForm (F : Even K) (h : pure F) (ha : ∀ u, f2 F u u = 0) :
    divided F ∧ (∀ s y, ann F s y ↔ y = app (readX F) s) ∧
    isotropic (readX F) ∧ selfAdjoint (readX F) :=
  ⟨(coefficients F).mp (projects F h),exactGraph F (projects F h),
    (graphShape F ha).1,(graphShape F ha).2.1⟩
end G2.Rank
