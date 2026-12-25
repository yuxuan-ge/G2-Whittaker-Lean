import G2.RootGroupAction
import G2.RootGroupClosure

/-! Avoid exhaustive root-word enumeration: the divided-power law follows
uniformly from the length of a single simply-laced root string. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem normAgainstSum (r s : L) (h : dot r r = 2) (hs : dot r s = -1) :
    dot r (r+s) = 1 ∧ r+s ≠ -r := by
  have h1 := (cartanDerivation r r s).1
  have h2 := (cartanDerivation r r s).2.1
  constructor
  · omega
  · intro e
    rw [e] at h1
    omega

theorem notSelfOpp (r : L) (h : dot r r = 2) : r ≠ -r := by
  have hn := (cartanDerivation r r r).2.1
  intro e
  rw [← e] at hn
  omega

theorem cartanExpansion (r : L) :
    r.a * dot (simpleAt 0) r + r.b * dot (simpleAt 1) r +
    r.c * dot (simpleAt 2) r + r.d * dot (simpleAt 3) r +
    r.e * dot (simpleAt 4) r + r.f * dot (simpleAt 5) r +
    r.g * dot (simpleAt 6) r = dot r r := by
  simp [simpleAt,basis7,dot,half]
  grind

section Linear
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def D₁ (r : X) (v : Slot → R) (s : Slot) := lin v (first r s)
def D₂ (r : X) (v : Slot → R) (s : Slot) := lin v (second r s)

theorem linAdd (v w : Slot → R) (F : List (Slot × Int)) :
    lin (fun s => v s+w s) F = lin v F+lin w F := by
  induction F with
  | nil => simp [lin]; grind
  | cons f fs ih =>
    rcases f with ⟨s,c⟩
    simp only [lin,List.foldr_cons] at *
    rw [ih]
    grind

theorem linScale (a : R) (v : Slot → R) (F : List (Slot × Int)) :
    lin (fun s => a*v s) F = a*lin v F := by
  induction F with
  | nil => simp [lin]; grind
  | cons f fs ih =>
    rcases f with ⟨s,c⟩
    simp only [lin,List.foldr_cons] at *
    rw [ih]
    grind

theorem DrootZero (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) :
    D₁ r v (.root r.2) = 0 ∧ D₂ r v (.root r.2) = 0 := by
  have hn := notSelfOpp r.2 h
  simp [D₁,D₂,first,second,hn,h,lin]

theorem DnextZero (r : X) (h : dot r.2 r.2 = 2) (s : L) (hs : dot r.2 s = -1)
    (v : Slot → R) :
    D₁ r v (.root (r.2+s)) = 0 ∧ D₂ r v (.root (r.2+s)) = 0 := by
  have hn := normAgainstSum r.2 s h hs
  simp [D₁,D₂,first,second,hn.1,hn.2,lin]

theorem Dcartan (r : X) (v : Slot → R) (i : Nat) :
    D₁ r v (.cartan i) = (Int.cast (-r.1 * dot (simpleAt i) r.2) : R)*v (.root r.2) ∧
    D₂ r v (.cartan i) = 0 := by
  simp [D₁,D₂,first,second,lin]
  grind

theorem Dopp (r : X) (v : Slot → R) :
    D₂ r v (.root (-r.2)) = (Int.cast (r.1*r.1) : R)*v (.root r.2) := by
  simp [D₂,second,lin]
  grind

theorem DoppFirst (r : X) (v : Slot → R) :
    D₁ r v (.root (-r.2)) =
      (Int.cast (-r.1*r.2.a) : R)*v (.cartan 0) +
      (Int.cast (-r.1*r.2.b) : R)*v (.cartan 1) +
      (Int.cast (-r.1*r.2.c) : R)*v (.cartan 2) +
      (Int.cast (-r.1*r.2.d) : R)*v (.cartan 3) +
      (Int.cast (-r.1*r.2.e) : R)*v (.cartan 4) +
      (Int.cast (-r.1*r.2.f) : R)*v (.cartan 5) +
      (Int.cast (-r.1*r.2.g) : R)*v (.cartan 6) := by
  simp [D₁,first,coords,List.zipIdx,lin]
  grind

theorem DoppSquare (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) :
    D₁ r (D₁ r v) (.root (-r.2)) = 2*D₂ r v (.root (-r.2)) := by
  rw [DoppFirst,Dopp]
  simp only [(Dcartan r v _).1,Ring.intCast_mul,Ring.intCast_neg]
  have hc := congrArg (fun z : Int => (Int.cast z : R)) (cartanExpansion r.2)
  rw [h] at hc
  simp only [Ring.intCast_add,Ring.intCast_mul] at hc
  grind

theorem dividedPower (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) (s : Slot) :
    D₁ r (D₁ r v) s = 2*D₂ r v s ∧
    D₁ r (D₂ r v) s = 0 ∧
    D₂ r (D₁ r v) s = 0 ∧
    D₂ r (D₂ r v) s = 0 := by
  cases s with
  | cartan i =>
    simp only [(Dcartan r _ i).1,(Dcartan r _ i).2,(DrootZero r h v).1,(DrootZero r h v).2]
    grind
  | root s =>
    by_cases ho : s = -r.2
    · subst s
      rw [DoppSquare r h v]
      simp only [DoppFirst,Dopp,(Dcartan r v _).2,(DrootZero r h v).1,(DrootZero r h v).2]
      grind
    · by_cases hs : dot r.2 s = -1
      · have hn := DnextZero r h s hs v
        have f (w : Slot → R) :
            D₁ r w (.root s) = (Int.cast (r.1*eps r.2 s) : R)*w (.root (r.2+s)) ∧
            D₂ r w (.root s) = 0 := by
          simp [D₁,D₂,first,second,ho,hs,lin]
          grind
        simp only [(f _).1,(f _).2,hn.1,hn.2]
        grind
      · simp [D₁,D₂,first,second,ho,hs,lin]
        grind

theorem expandedD₁ (r : X) (v : Slot → R) (x : R) (s : Slot) :
    D₁ r (transposeAct r x v) s =
      D₁ r v s+x*D₁ r (D₁ r v) s+x*x*D₁ r (D₂ r v) s := by
  unfold D₁
  change lin (fun s => v s + x*D₁ r v s + x*x*D₂ r v s) (first r s) = _
  rw [linAdd,linAdd,linScale,linScale]
  rfl

theorem expandedD₂ (r : X) (v : Slot → R) (x : R) (s : Slot) :
    D₂ r (transposeAct r x v) s =
      D₂ r v s+x*D₂ r (D₁ r v) s+x*x*D₂ r (D₂ r v) s := by
  unfold D₂
  change lin (fun s => v s + x*D₁ r v s + x*x*D₂ r v s) (second r s) = _
  rw [linAdd,linAdd,linScale,linScale]
  rfl

theorem rootAdditive (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) (x y : R) (s : Slot) :
    transposeAct r y (transposeAct r x v) s = transposeAct r (x+y) v s := by
  change transposeAct r x v s + y*D₁ r (transposeAct r x v) s +
    y*y*D₂ r (transposeAct r x v) s = _
  rw [expandedD₁,expandedD₂]
  have hp := dividedPower r h v s
  rw [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  unfold transposeAct D₁ D₂
  grind

theorem rootIdentity (r : X) (v : Slot → R) (s : Slot) :
    transposeAct r 0 v s = v s := by unfold transposeAct; grind

theorem rootInverse (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) (x : R) (s : Slot) :
    transposeAct r (-x) (transposeAct r x v) s = v s := by
  rw [rootAdditive r h,show x+(-x)=0 from by grind,rootIdentity]

theorem rootCubic (r : X) (h : dot r.2 r.2 = 2) (v : Slot → R) (s : Slot) :
    D₁ r (D₁ r (D₁ r v)) s = 0 := by
  have he : D₁ r (D₁ r v) = (fun q => 2*D₂ r v q) := funext fun q => (dividedPower r h v q).1
  rw [he]
  unfold D₁
  rw [linScale]
  have hh := (dividedPower r h v s).2.1
  unfold D₁ at hh
  rw [hh]
  grind
end Linear
end G2.Pin.RootGroup
