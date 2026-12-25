import G2.RootDivided
import G2.RootGroupRelations
import G2.RootGroupCenter

/-! Restrict the polynomial action to the actual 133 root/Cartan slots.
The old pointwise equalities then become equalities of endomorphisms;
composition uses closure, not an unjustified extension to all slots. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable section

abbrev ValidSlot := {s : Slot // s ∈ slots}
abbrev Coord (R : Type) := ValidSlot → R
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def restrict (v : Slot → R) : Coord R := fun s => v s.val
def extend (v : Coord R) (s : Slot) : R := by
  classical
  exact if h : s ∈ slots then v ⟨s,h⟩ else 0
theorem extendRestrict (v : Slot → R) (s : Slot) (hs : s ∈ slots) :
    extend (restrict v) s = v s := by simp [extend,restrict,hs]
theorem restrictExtend (v : Coord R) : restrict (extend v) = v := by
  funext s
  simp [restrict,extend,s.property]
theorem linCongrSlots (F : List (Slot × Int)) (v w : Slot → R)
    (h : ∀ p ∈ F, p.1 ∈ slots) (he : ∀ s ∈ slots, v s = w s) :
    lin v F = lin w F := by
  induction F with
  | nil => rfl
  | cons p ps ih =>
    have hp := he p.1 (h p (by simp))
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [lin,List.foldr_cons] at *
    rw [hp,ht]

theorem transposeCongrSlots (r : X) (hr : r ∈ active) (a : R)
    (v w : Slot → R) (he : ∀ s ∈ slots, v s = w s) (s : ValidSlot) :
    transposeAct r a v s.val = transposeAct r a w s.val := by
  unfold transposeAct
  rw [he _ s.property,linCongrSlots _ _ _ (firstClosed r hr _ s.property) he,
    linCongrSlots _ _ _ (secondClosed r hr _ s.property) he]

def actF (r : X) (a : R) (v : Coord R) : Coord R :=
  restrict (transposeAct r a (extend v))
theorem actRestrict (r : X) (hr : r ∈ active) (a : R) (v : Slot → R) :
    actF r a (restrict v) = restrict (transposeAct r a v) := by
  funext s
  exact transposeCongrSlots r hr a _ _ (extendRestrict v) s

theorem rootFAdd (r : X) (hr : r ∈ active) (a b : R) (v : Coord R) :
    actF r b (actF r a v) = actF r (a+b) v := by
  unfold actF at *
  change actF r b (restrict (transposeAct r a (extend v))) = _
  rw [actRestrict r hr]
  funext s
  exact rootAdditive r (of_decide_eq_true (List.all_eq_true.mp activeNorm r hr)) _ _ _ _

theorem rootFZero (r : X) (v : Coord R) : actF r 0 v = v := by
  unfold actF
  rw [show transposeAct r 0 (extend v) = extend v from funext (fun s => rootIdentity r _ s)]
  exact restrictExtend v

theorem rootFInv (r : X) (hr : r ∈ active) (a : R) (v : Coord R) :
    actF r (-a) (actF r a v) = v ∧ actF r a (actF r (-a) v) = v := by
  rw [rootFAdd r hr,rootFAdd r hr,show a+(-a)=0 from by grind,
    show (-a)+a=0 from by grind,rootFZero]
  exact ⟨rfl,rfl⟩

def foldF (w : List (X × R)) (v : Coord R) :=
  w.foldl (fun f (r,z) => actF r z f) v
def foldRaw (w : List (X × R)) (v : Slot → R) :=
  w.foldl (fun f (r,z) => transposeAct r z f) v

theorem foldFAppend (w w' : List (X × R)) (v : Coord R) :
    foldF (w++w') v = foldF w' (foldF w v) := by simp [foldF,List.foldl_append]
theorem foldRestrict (w : List (X × R)) (h : ∀ p ∈ w, p.1 ∈ active) (v : Slot → R) :
    foldF w (restrict v) = restrict (foldRaw w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ∈ active := fun q hq => h q (by simp [hq])
    change foldF ps (actF p.1 p.2 (restrict v)) = restrict (foldRaw ps (transposeAct p.1 p.2 v))
    rw [actRestrict _ hp,ih ht]

def invWord (w : List (X × R)) : List (X × R) :=
  w.reverse.map fun p => (p.1,-p.2)
theorem invWordCons (p : X × R) (ps : List (X × R)) :
    invWord (p::ps) = invWord ps ++ [(p.1,-p.2)] := by simp [invWord,List.reverse_cons]
theorem foldInverse (w : List (X × R)) (h : ∀ p ∈ w, p.1 ∈ active) (v : Coord R) :
    foldF (invWord w) (foldF w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, q.1 ∈ active := fun q hq => h q (by simp [hq])
    rw [invWordCons,foldFAppend]
    change actF p.1 (-p.2) (foldF (invWord ps) (foldF ps (actF p.1 p.2 v))) = v
    rw [ih ht]
    exact (rootFInv p.1 hp p.2 v).1

theorem inActiveA {r : X} (h : r ∈ A) : r ∈ active := by simp [active,h]
theorem inActiveC {r : X} (h : r ∈ C) : r ∈ active := by simp [active,h]
theorem inActiveI {r : X} (h : r ∈ I) : r ∈ active := by simp [active,h]
theorem inActiveBeta : eBeta ∈ active := by simp [active]

theorem memZipParts {a b : X} (h : (a,b) ∈ A.zip C) : a ∈ A ∧ b ∈ C := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at he
  exact ⟨List.mem_of_getElem (congrArg Prod.fst he),List.mem_of_getElem (congrArg Prod.snd he)⟩

theorem rootFPaired (v : Coord R) (a b : X) (h : (a,b) ∈ A.zip C) (x y : R) :
    actF b y (actF a x v) =
      actF a x (actF b y (actF eBeta (x*y) v)) := by
  have ha := inActiveA (memZipParts h).1
  have hb := inActiveC (memZipParts h).2
  rw [← restrictExtend v]
  simp only [actRestrict _ ha,actRestrict _ hb,actRestrict _ inActiveBeta]
  funext s
  exact pairedExchange (extend v) x y a b h s.val s.property

theorem rootFOffPair (v : Coord R) (p q : X × X)
    (hp : p ∈ A.zip C) (hq : q ∈ A.zip C) (hd : p.1 ≠ q.1) (x y : R) :
    actF q.2 y (actF p.1 x v) = actF p.1 x (actF q.2 y v) := by
  have ha := inActiveA (memZipParts (a:=p.1) (b:=p.2) hp).1
  have hb := inActiveC (memZipParts (a:=q.1) (b:=q.2) hq).2
  rw [← restrictExtend v]
  simp only [actRestrict _ ha,actRestrict _ hb]
  funext s
  exact offPairCommutes (extend v) x y p q hp hq hd s.val s.property

theorem rootFCenter (v : Coord R) (r : X) (hr : r ∈ A++C) (x y : R) :
    actF r y (actF eBeta x v) = actF eBeta x (actF r y v) := by
  have ha : r ∈ active := by exact List.mem_append_left _ (List.mem_append_left _ hr)
  rw [← restrictExtend v]
  simp only [actRestrict _ ha,actRestrict _ inActiveBeta]
  funext s
  exact centerCommutes (extend v) x y r hr s.val s.property
end
end G2.Pin.RootGroup
