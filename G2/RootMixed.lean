import G2.RootDivided
import G2.RootGroupData
/-! Sparse coefficients for the four mixed terms in a pair of root
operators. Test only mixed coefficients rather than the entire word. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

def mixedCoef (F G : Slot → List (Slot × Int)) (s : Slot) : List (Slot × Int) :=
  (F s).flatMap fun (p,c) => (G p).map fun (q,d) => (q,c*d)
def asPoly (L : List (Slot × Int)) : Poly := L.map fun (s,c) => mono s 0 0 c
def mixedCheck (r q : X) (s : Slot) : Bool :=
  equalPoly (asPoly (mixedCoef (first r) (first q) s)) (asPoly (mixedCoef (first q) (first r) s)) &&
  equalPoly (asPoly (mixedCoef (first r) (second q) s)) (asPoly (mixedCoef (second q) (first r) s)) &&
  equalPoly (asPoly (mixedCoef (second r) (first q) s)) (asPoly (mixedCoef (first q) (second r) s)) &&
  equalPoly (asPoly (mixedCoef (second r) (second q) s)) (asPoly (mixedCoef (second q) (second r) s))

section Scalar
variable {R : Type} [CommRing R]
local instance rootMixedIntCast : IntCast R := Lean.Grind.Ring.intCast

theorem evalAsPoly (v : Slot → R) (L : List (Slot × Int)) :
    eval v 0 0 (asPoly L) = lin v L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨s,c⟩
    change evalTerm v 0 0 (mono s 0 0 c) + eval v 0 0 (asPoly ps) = _ 
    rw [ih]
    simp [evalTerm,mono,weight,lin,Semiring.pow_zero]
    grind

theorem linAppend (v : Slot → R) (L M : List (Slot × Int)) :
    lin v (L++M) = lin v L+lin v M := by
  induction L with
  | nil => simp [lin]; grind
  | cons p ps ih =>
    rcases p with ⟨s,c⟩
    change (Int.cast c : R)*v s+lin v (ps++M) =
      (Int.cast c : R)*v s+lin v ps+lin v M
    rw [ih]; grind

theorem linMapScale (v : Slot → R) (L : List (Slot × Int)) (a : Int) :
    lin v (L.map fun (s,c) => (s,a*c)) = (Int.cast a : R)*lin v L := by
  induction L with
  | nil => simp [lin]; grind
  | cons p ps ih =>
    rcases p with ⟨s,c⟩
    change (Int.cast (a*c) : R)*v s + lin v (ps.map fun (s,c) => (s,a*c)) =
      (Int.cast a : R)*((Int.cast c : R)*v s+lin v ps)
    rw [ih,Ring.intCast_mul]; grind

theorem linCompound (v : Slot → R) (L : List (Slot × Int)) (G : Slot → List (Slot × Int)) :
    lin v (L.flatMap fun (p,c) => (G p).map fun (q,d) => (q,c*d)) =
      lin (fun p => lin v (G p)) L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨s,c⟩
    change lin v ((G s).map (fun (q,d) => (q,c*d)) ++ (ps.flatMap fun (p,c) => (G p).map fun (q,d) => (q,c*d))) =
      (Int.cast c : R)*lin v (G s)+lin (fun p => lin v (G p)) ps
    rw [linAppend,linMapScale,ih]

theorem compoundSound (v : Slot → R) (F G F' G' : Slot → List (Slot × Int)) (s : Slot)
    (h : equalPoly (asPoly (mixedCoef F G s)) (asPoly (mixedCoef F' G' s)) = true) :
    lin (fun p => lin v (G p)) (F s) = lin (fun p => lin v (G' p)) (F' s) := by
  have e := sound v 0 0 _ _ h
  rw [evalAsPoly,evalAsPoly] at e
  unfold mixedCoef at e
  rw [linCompound,linCompound] at e
  exact e

theorem mixedSound (v : Slot → R) (r q : X) (s : Slot) (h : mixedCheck r q s = true) :
    D₁ r (D₁ q v) s = D₁ q (D₁ r v) s ∧
    D₁ r (D₂ q v) s = D₂ q (D₁ r v) s ∧
    D₂ r (D₁ q v) s = D₁ q (D₂ r v) s ∧
    D₂ r (D₂ q v) s = D₂ q (D₂ r v) s := by
  simp only [mixedCheck,Bool.and_eq_true] at h
  exact ⟨compoundSound v _ _ _ _ s h.1.1.1,compoundSound v _ _ _ _ s h.1.1.2,
    compoundSound v _ _ _ _ s h.1.2,compoundSound v _ _ _ _ s h.2⟩

theorem mixedExpand₁ (r q : X) (v : Slot → R) (x : R) (s : Slot) :
    D₁ r (transposeAct q x v) s =
      D₁ r v s+x*D₁ r (D₁ q v) s+x*x*D₁ r (D₂ q v) s := by
  unfold D₁
  change lin (fun s => v s + x*D₁ q v s + x*x*D₂ q v s) (first r s) = _
  rw [linAdd,linAdd,linScale,linScale]
  rfl

theorem mixedExpand₂ (r q : X) (v : Slot → R) (x : R) (s : Slot) :
    D₂ r (transposeAct q x v) s =
      D₂ r v s+x*D₂ r (D₁ q v) s+x*x*D₂ r (D₂ q v) s := by
  unfold D₂
  change lin (fun s => v s + x*D₁ q v s + x*x*D₂ q v s) (second r s) = _
  rw [linAdd,linAdd,linScale,linScale]
  rfl

theorem mixedCommutes (v : Slot → R) (r q : X) (x y : R) (s : Slot)
    (h : mixedCheck r q s = true) :
    transposeAct q y (transposeAct r x v) s = transposeAct r x (transposeAct q y v) s := by
  change transposeAct r x v s + y*D₁ q (transposeAct r x v) s + y*y*D₂ q (transposeAct r x v) s =
    transposeAct q y v s + x*D₁ r (transposeAct q y v) s + x*x*D₂ r (transposeAct q y v) s
  rw [mixedExpand₁,mixedExpand₂,mixedExpand₁,mixedExpand₂]
  have e := mixedSound v r q s h
  rw [e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold transposeAct D₁ D₂
  grind
end Scalar
end G2.Pin.RootGroup
