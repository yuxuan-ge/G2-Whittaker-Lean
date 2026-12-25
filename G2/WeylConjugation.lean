import G2.FiniteRootAction
/-! Convert the Weyl word intertwining from R4 to genuine conjugation
on the 133 coordinates using the inverse laws verified in R5. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
noncomputable section
variable {R : Type} [CommRing R]
local instance weylIntCast : IntCast R := Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000

theorem firstClosedNorm (r : X) (hr : dot r.2 r.2 = 2) (s : Slot) (hs : s ∈ slots)
    (q : Slot × Int) (hq : q ∈ first r s) : q.1 ∈ slots := by
  have hr' := (normTwo _).mp hr
  cases s with
  | cartan i =>
    simp only [first,List.mem_singleton] at hq
    rw [hq]
    exact (rootSlot _).mpr hr'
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
        exact (rootSlot _).mpr ((closedStrings r.2 a hr' ha).mpr hn)
      · simp at hq

theorem secondClosedNorm (r : X) (hr : dot r.2 r.2 = 2) (s : Slot) (hs : s ∈ slots)
    (q : Slot × Int) (hq : q ∈ second r s) : q.1 ∈ slots := by
  cases s with
  | cartan i => simp [second] at hq
  | root a =>
    simp only [second] at hq
    split at hq
    · simp only [List.mem_singleton] at hq
      rw [hq]
      exact (rootSlot _).mpr ((normTwo _).mp hr)
    · simp at hq

theorem actRestrictNorm (r : X) (hr : dot r.2 r.2 = 2) (a : R) (v : Slot → R) :
    actF r a (restrict v) = restrict (transposeAct r a v) := by
  funext s
  change transposeAct r a (extend (restrict v)) s.val = transposeAct r a v s.val
  unfold transposeAct
  rw [extendRestrict v _ s.property,
    linCongrSlots _ _ _ (firstClosedNorm r hr _ s.property) (extendRestrict v),
    linCongrSlots _ _ _ (secondClosedNorm r hr _ s.property) (extendRestrict v)]

theorem paramConst (x y : R) (a : Int) : param x y (cn a) = (Int.cast a : R) := by
  simp [param,cn,Semiring.pow_zero]
  grind

def weylParams (R : Type) [CommRing R] : List (X × R) :=
  wA.map fun p => (p.1,param 0 0 p.2)

theorem rawWeyl (x y : R) (v : Slot → R) :
    wA.foldl (fun f (r,z) => transposeAct r (param x y z) f) v =
      foldRaw (weylParams R) v := by
  simp only [wA,firstW,secondW,List.append_assoc,List.cons_append,List.nil_append,
    weylParams,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,foldRaw,paramConst]

theorem weylActive (p : X × R) (hp : p ∈ weylParams R) : p.1 ∈ active := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simp only [wA,firstW,secondW,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h|h|h|h <;> subst q <;> dsimp only <;> simp [active]

theorem weylFIntertwines (x : R) (v : Coord R) :
    actF delta33 x (foldF (weylParams R) v) =
      foldF (weylParams R) (actF eBeta x v) := by
  rw [← restrictExtend v]
  rw [foldRestrict _ weylActive,actRestrictNorm delta33 (by decide +kernel),
    actRestrict _ inActiveBeta,foldRestrict _ weylActive]
  funext s
  have e := weylIntertwines (extend v) x 0 s.val s.property
  rw [evalWord,evalWord,List.foldl_append] at e
  simp only [List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,unitT] at e
  rw [rawWeyl,rawWeyl] at e
  exact e

/-- The order here is the transpose of the word in the paper. -/
theorem weylFConjugation (x : R) (v : Coord R) :
    foldF (invWord (weylParams R)) (actF delta33 x (foldF (weylParams R) v)) =
      actF eBeta x v := by
  rw [weylFIntertwines,foldInverse _ weylActive]
end
end G2.Pin.RootGroup
