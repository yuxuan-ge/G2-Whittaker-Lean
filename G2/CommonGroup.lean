import G2.AbelianWord
import G2.RootNonnegative
import G2.CommonRootAngles
/-! The common 11 directions commute with A', C', and the beta center.
The group laws are consequences of the checked mixed coefficients, not
assumptions about products of transformations. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
noncomputable section
variable {R : Type} [CommRing R]

theorem commonNormalData :
    (I.map Prod.snd).length = 11 ∧ (I.map Prod.snd).eraseDups.length = 11 ∧
    ((A++C++I++[eBeta]).map Prod.snd).eraseDups.length = 22 := by decide +kernel

theorem nonnegativeOnFinite (v : Coord R) (r q : X) (hr : r ∈ active) (hq : q ∈ active)
    (h : nonnegativeTest r q = true) (x y : R) :
    actF q y (actF r x v) = actF r x (actF q y v) := by
  have hrn := _root_.of_decide_eq_true (List.all_eq_true.mp activeNorm r hr)
  have hqn := _root_.of_decide_eq_true (List.all_eq_true.mp activeNorm q hq)
  have ha : r = q ∨ (r.2 ≠ q.2 ∧ (dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1)) := _root_.of_decide_eq_true h
  rcases ha with ha|ha
  · subst q
    rw [rootFAdd r hr,rootFAdd r hr,show x+y=y+x from by grind]
  · rw [← restrictExtend v]
    simp only [actRestrict _ hr,actRestrict _ hq]
    funext s
    exact nonnegativeCommutes r q hrn hqn ha.1 ha.2 (extend v) x y s.val s.property

theorem sameAComm (v : Coord R) (r q : X) (hr : r ∈ A) (hq : q ∈ A) (x y : R) :
    actF q y (actF r x v) = actF r x (actF q y v) := by
  apply nonnegativeOnFinite v r q (inActiveA hr) (inActiveA hq) _ x y
  rw [literalData.2.1] at hr hq
  exact List.all_eq_true.mp (List.all_eq_true.mp sameAAngles r hr) q hq

theorem sameCComm (v : Coord R) (r q : X) (hr : r ∈ C) (hq : q ∈ C) (x y : R) :
    actF q y (actF r x v) = actF r x (actF q y v) := by
  apply nonnegativeOnFinite v r q (inActiveC hr) (inActiveC hq) _ x y
  rw [literalData.2.2.1] at hr hq
  exact List.all_eq_true.mp (List.all_eq_true.mp sameCAngles r hr) q hq

theorem commonComm (v : Coord R) (r q : X) (hr : r ∈ I)
    (hq : q ∈ A++C++I++[eBeta]) (x y : R) :
    actF q y (actF r x v) = actF r x (actF q y v) := by
  have hqa : q ∈ active := by
    unfold active
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    rcases hq with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  apply nonnegativeOnFinite v r q (inActiveI hr) hqa _ x y
  rw [literalData.2.2.2.1] at hr
  rw [literalData.2.1,literalData.2.2.1,literalData.2.2.2.1,literalData.2.2.2.2.2.1] at hq
  exact List.all_eq_true.mp (List.all_eq_true.mp commonIAngles r hr) q hq

def aF (x : G2.Spin.Five R) (v : Coord R) := foldF (az x) v
def cF (x : G2.Spin.Five R) (v : Coord R) := foldF (cz x) v
def iWord (f : X → R) : List (X × R) := I.map fun p => (p,f p)
def iF (f : X → R) (v : Coord R) := foldF (iWord f) v
def zF (z : R) (v : Coord R) := actF eBeta z v

theorem aFAdd (x y : G2.Spin.Five R) (v : Coord R) :
    aF y (aF x v) = aF (fiveAdd x y) v := by
  have h := abelianMerge (aRows x y) (fun p hp => inActiveA (aRowMem x y p hp))
    (fun p hp q hq w => sameAComm w p.r q.r (aRowMem x y p hp) (aRowMem x y q hq) p.x q.y) v
  rw [(aRowWords x y).1,(aRowWords x y).2.1,(aRowWords x y).2.2] at h
  exact h
theorem cFAdd (x y : G2.Spin.Five R) (v : Coord R) :
    cF y (cF x v) = cF (fiveAdd x y) v := by
  have h := abelianMerge (cRows x y) (fun p hp => inActiveC (cRowMem x y p hp))
    (fun p hp q hq w => sameCComm w p.r q.r (cRowMem x y p hp) (cRowMem x y q hq) p.x q.y) v
  rw [(cRowWords x y).1,(cRowWords x y).2.1,(cRowWords x y).2.2] at h
  exact h

theorem iWordMem (f : X → R) (p : X × R) (h : p ∈ iWord f) : p.1 ∈ I := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact hq

theorem iFAdd (f g : X → R) (v : Coord R) :
    iF g (iF f v) = iF (fun r => f r+g r) v := by
  let L : List (AddRow R) := I.map fun r => ⟨r,f r,g r⟩
  have h (p : AddRow R) (hp : p ∈ L) : p.r ∈ I := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hq
  have e := abelianMerge L (fun p hp => inActiveI (h p hp))
    (fun p hp q hq w => commonComm w p.r q.r (h p hp)
      (List.mem_append_left _ (List.mem_append_right _ (h q hq))) p.x q.y) v
  unfold wx wy wsum L at e
  simp only [List.map_map,Function.comp_def] at e
  exact e

theorem iFCommWord (f : X → R) (L : List (X × R))
    (h : ∀ p ∈ L, p.1 ∈ A++C++I++[eBeta]) (v : Coord R) :
    foldF L (iF f v) = iF f (foldF L v) := by
  exact foldCommuteWords (iWord f) L v (fun p hp q hq w =>
    commonComm w p.1 q.1 (iWordMem f p hp) (h q hq) p.2 q.2)

theorem iAF (f : X → R) (x : G2.Spin.Five R) (v : Coord R) :
    aF x (iF f v) = iF f (aF x v) := by
  exact iFCommWord f (az x) (fun p hp => by
    simp [azMem x p hp]) v
theorem iCF (f : X → R) (x : G2.Spin.Five R) (v : Coord R) : 
    cF x (iF f v) = iF f (cF x v) := by
  exact iFCommWord f (cz x) (fun p hp => by
    simp [czMem x p hp]) v
theorem iZF (f : X → R) (z : R) (v : Coord R) :
    zF z (iF f v) = iF f (zF z v) := by
  exact iFCommWord f [(eBeta,z)] (fun p hp => by
    simp at hp; rw [hp]; simp) v
theorem zAF (z : R) (x : G2.Spin.Five R) (v : Coord R) :
    zF z (aF x v) = aF x (zF z v) :=
  foldCenter (az x) (fun p hp => List.mem_append_left _ (azMem x p hp)) z v
theorem zCF (z : R) (x : G2.Spin.Five R) (v : Coord R) :
    zF z (cF x v) = cF x (zF z v) :=
  foldCenter (cz x) (fun p hp => List.mem_append_right _ (czMem x p hp)) z v
theorem zFAdd (x y : R) (v : Coord R) :
    zF y (zF x v) = zF (x+y) v := rootFAdd _ inActiveBeta x y v

theorem exchangeF (x y : G2.Spin.Five R) (v : Coord R) :
    cF y (aF x v) = aF x (cF y (zF (G2.Spin.dot x y) v)) :=
  fiveExchange x y v
end
end G2.Pin.RootGroup
