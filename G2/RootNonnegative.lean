import G2.RootMixed
/-! Commutation for distinct norm-two roots with nonnegative inner
product, via root strings (independent of a finite table of slots). -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem latAddComm (r q : L) : r+q=q+r := by
  change L.mk (r.a+q.a) (r.b+q.b) (r.c+q.c) (r.d+q.d) (r.e+q.e) (r.f+q.f) (r.g+q.g) = L.mk (q.a+r.a) (q.b+r.b) (q.c+r.c) (q.d+r.d) (q.e+r.e) (q.f+r.f) (q.g+r.g)
  simp only [L.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem latAddAssoc (r q s : L) : r+(q+s)=q+(r+s) := by
  change L.mk (r.a+(q.a+s.a)) (r.b+(q.b+s.b)) (r.c+(q.c+s.c)) (r.d+(q.d+s.d)) (r.e+(q.e+s.e)) (r.f+(q.f+s.f)) (r.g+(q.g+s.g)) = L.mk (q.a+(r.a+s.a)) (q.b+(r.b+s.b)) (q.c+(r.c+s.c)) (q.d+(r.d+s.d)) (q.e+(r.e+s.e)) (q.f+(r.f+s.f)) (q.g+(r.g+s.g))
  simp only [L.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem latCancel (r q : L) : r+(q+(-r))=q := by
  change L.mk (r.a+(q.a+(-1)*r.a)) (r.b+(q.b+(-1)*r.b)) (r.c+(q.c+(-1)*r.c)) (r.d+(q.d+(-1)*r.d)) (r.e+(q.e+(-1)*r.e)) (r.f+(q.f+(-1)*r.f)) (r.g+(q.g+(-1)*r.g)) = L.mk (q.a) (q.b) (q.c) (q.d) (q.e) (q.f) (q.g)
  simp only [L.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem latNegNeg (r : L) : -(-r)=r := by
  change L.mk ((-1)*((-1)*r.a)) ((-1)*((-1)*r.b)) ((-1)*((-1)*r.c)) ((-1)*((-1)*r.d)) ((-1)*((-1)*r.e)) ((-1)*((-1)*r.f)) ((-1)*((-1)*r.g)) = L.mk (r.a) (r.b) (r.c) (r.d) (r.e) (r.f) (r.g)
  simp only [L.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem cartanMixedExpansion (r q : L) :
    r.a * dot (simpleAt 0) q + r.b * dot (simpleAt 1) q +
    r.c * dot (simpleAt 2) q + r.d * dot (simpleAt 3) q +
    r.e * dot (simpleAt 4) q + r.f * dot (simpleAt 5) q +
    r.g * dot (simpleAt 6) q = dot r q := by
  simp [simpleAt,basis7,dot,half]
  grind
theorem epsNegRight (r q : L) : eps r (-q) = eps r q := by
  unfold eps
  have h : half r (-q) = -half r q := by
    change half r (mul (-1) q) = _
    simp only [half,mul]
    grind
  rw [h]
  unfold sgn
  split <;> split <;> omega
theorem dPositiveSign (r q : L) (hr : dot r r = 2) (d : dot r q = 1) :
    eps q (-r) * eps r (q+(-r)) = 1 := by
  rw [epsNegRight,(bilinear q (-r) r).2.1,opposite r hr,transposeSign r q,d]
  have h : sgn 1 = -1 := by decide
  rw [h]
  have hsq := signSq (half r q)
  unfold eps at *
  grind
theorem dOrthSign (r q s : L) (d : dot r q = 0) :
    eps r s * eps q (r+s) = eps q s * eps r (q+s) := by
  rw [(bilinear r s q).2.1,(bilinear q s r).2.1,transposeSign r q,d]
  have h : sgn 0 = 1 := by decide
  rw [h]
  grind

section Scalar
variable {R : Type} [CommRing R]
local instance nonnegativeIntCast : IntCast R := Lean.Grind.Ring.intCast
theorem Dgeneric (r : X) (v : Slot → R) (s : L) (hs : s ≠ -r.2) :
    D₁ r v (.root s) = if dot r.2 s = -1 then
      (Int.cast (r.1*eps r.2 s) : R)*v (.root (r.2+s)) else 0 := by
  simp only [D₁,first,if_neg hs]
  split <;> simp [lin] <;> grind
theorem DtwoGeneric (r : X) (v : Slot → R) (s : L) (hs : s ≠ -r.2) :
    D₂ r v (.root s) = 0 := by simp [D₂,second,hs,lin]

theorem DvanishOther (r q : X) (hr : dot r.2 r.2 = 2) (d : 0 ≤ dot r.2 q.2)
    (v : Slot → R) : D₁ r v (.root q.2) = 0 ∧ D₂ r v (.root q.2) = 0 := by
  have hn : q.2 ≠ -r.2 := by
    intro h; rw [h,(cartanDerivation r.2 r.2 r.2).2.1,hr] at d; omega
  rw [Dgeneric _ _ _ hn,DtwoGeneric _ _ _ hn,if_neg (by omega)]
  exact ⟨rfl,rfl⟩

theorem DtwoFirstZero (r q : X) (hr : dot r.2 r.2 = 2) (hq : dot q.2 q.2 = 2)
    (d : 0 ≤ dot r.2 q.2) (v : Slot → R) (s : Slot) :
    D₂ r (D₁ q v) s = 0 ∧ D₂ r (D₂ q v) s = 0 := by
  cases s with
  | cartan i => simp only [(Dcartan r _ i).2,true_and]
  | root a =>
    by_cases h : a = -r.2
    · subst a
      have ds : 0 ≤ dot q.2 r.2 := by unfold dot at *; omega
      have e := DvanishOther q r hq ds v
      rw [Dopp,Dopp,e.1,e.2]
      constructor <;> grind
    · rw [DtwoGeneric _ _ _ h,DtwoGeneric _ _ _ h]
      exact ⟨rfl,rfl⟩

theorem DfirstTwoZero (r q : X) (hr : dot r.2 r.2 = 2) (hq : dot q.2 q.2 = 2)
    (d : 0 ≤ dot r.2 q.2) (v : Slot → R) (s : Slot) :
    D₁ r (D₂ q v) s = 0 := by
  cases s with
  | cartan i =>
    rw [(Dcartan r _ i).1,(DvanishOther q r hq (by unfold dot at *; omega) v).2]
    grind
  | root a =>
    by_cases ha : a = -r.2
    · subst a
      rw [DoppFirst]
      simp only [(Dcartan q v _).2]
      grind
    · rw [Dgeneric _ _ _ ha]
      split
      · rename_i hs
        have hne : r.2+a ≠ -q.2 := by
          intro h
          have he := (cartanDerivation r.2 r.2 a).1
          rw [h,(cartanDerivation r.2 q.2 q.2).2.1,hr,hs] at he
          omega
        rw [DtwoGeneric _ _ _ hne]
        grind
      · rfl
theorem firstFirstOpp (r q : X) (v : Slot → R) :
    D₁ r (D₁ q v) (.root (-r.2)) =
      (Int.cast r.1 : R)*(Int.cast q.1 : R)*(Int.cast (dot r.2 q.2) : R)*v (.root q.2) := by
  rw [DoppFirst]
  simp only [(Dcartan q v _).1,Ring.intCast_mul,Ring.intCast_neg]
  have h := congrArg (fun n : Int => (Int.cast n : R)) (cartanMixedExpansion r.2 q.2)
  simp only [Ring.intCast_add,Ring.intCast_mul] at h
  grind

theorem firstFirstOppSym (r q : X) (hr : dot r.2 r.2 = 2) (hn : r.2 ≠ q.2)
    (d : dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1) (v : Slot → R) :
    D₁ q (D₁ r v) (.root (-r.2)) =
      (Int.cast r.1 : R)*(Int.cast q.1 : R)*(Int.cast (dot r.2 q.2) : R)*v (.root q.2) := by
  have hneq : -r.2 ≠ -q.2 := by
    intro h
    have he := congrArg (fun x : L => -x) h
    change -(-r.2) = -(-q.2) at he
    rw [latNegNeg,latNegNeg] at he
    exact hn he
  have sym : dot q.2 r.2 = dot r.2 q.2 := by unfold dot; omega
  rw [Dgeneric _ _ _ hneq,(cartanDerivation q.2 r.2 r.2).2.1,sym]
  rcases d with d|d
  · rw [d]; simp; grind
  · rw [d]
    rw [if_pos (by decide : -(1:Int) = -1)]
    have hdot : dot r.2 (q.2+(-r.2)) = -1 := by
      rw [(cartanDerivation r.2 q.2 (-r.2)).1,(cartanDerivation r.2 r.2 r.2).2.1,d,hr]
      decide
    have hneq' : q.2+(-r.2) ≠ -r.2 := by
      intro he
      rw [he,(cartanDerivation r.2 r.2 r.2).2.1,hr] at hdot
      omega
    rw [Dgeneric _ _ _ hneq',hdot,if_pos rfl,latCancel]
    have hs := congrArg (fun n : Int => (Int.cast n : R)) (dPositiveSign r.2 q.2 hr d)
    simp only [Ring.intCast_mul] at hs ⊢
    grind

theorem firstFirstGeneric (r q : X) (hr : dot r.2 r.2 = 2) (hq : dot q.2 q.2 = 2)
    (s : L) (hs : dot s s = 2) (hnr : s ≠ -r.2) (hnq : s ≠ -q.2)
    (d : dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1) (v : Slot → R) :
    D₁ r (D₁ q v) (.root s) =
      if dot r.2 s = -1 ∧ dot q.2 s = -1 ∧ dot r.2 q.2 = 0 then
        (Int.cast (r.1*eps r.2 s*q.1*eps q.2 (r.2+s)) : R)*v (.root (q.2+(r.2+s))) else 0 := by
  have sym : dot q.2 r.2 = dot r.2 q.2 := by unfold dot; omega
  rw [Dgeneric _ _ _ hnr]
  by_cases h : dot r.2 s = -1
  · rw [if_pos h]
    have hne : r.2+s ≠ -q.2 := by
      intro he
      have e := (cartanDerivation r.2 r.2 s).1
      rw [he,(cartanDerivation r.2 q.2 q.2).2.1,hr,h] at e
      omega
    rw [Dgeneric _ _ _ hne,(cartanDerivation q.2 r.2 s).1,sym]
    rcases d with d|d
    · rw [d]; simp only [Int.zero_add,h,true_and,and_true]
      split <;> simp [Ring.intCast_mul] <;> grind
    · rw [d]; simp only [show (1:Int) ≠ 0 by decide, and_false, if_false]
      have hh : 1+dot q.2 s ≠ -1 := by
        intro he
        exact hnq ((edges q.2 s hq hs).2.1 (by omega))
      rw [if_neg hh]
      grind
  · rw [if_neg h]
    simp [h]

theorem firstFirstComm (r q : X) (hr : dot r.2 r.2 = 2) (hq : dot q.2 q.2 = 2)
    (hn : r.2 ≠ q.2) (d : dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1)
    (v : Slot → R) (s : Slot) (hs : s ∈ slots) :
    D₁ r (D₁ q v) s = D₁ q (D₁ r v) s := by
  have sym : dot q.2 r.2 = dot r.2 q.2 := by unfold dot; omega
  have ds : dot q.2 r.2 = 0 ∨ dot q.2 r.2 = 1 := by rw [sym]; exact d
  cases s with
  | cartan i =>
    rw [(Dcartan r _ i).1,(Dcartan q _ i).1,
      (DvanishOther q r hq (by omega) v).1,(DvanishOther r q hr (by omega) v).1]
    grind
  | root a =>
    have ha := (normTwo a).mpr ((rootSlot a).mp hs)
    by_cases h : a = -r.2
    · subst a
      rw [firstFirstOpp,firstFirstOppSym r q hr hn d]
    · by_cases h' : a = -q.2
      · subst a
        rw [firstFirstOpp,firstFirstOppSym q r hq (Ne.symm hn) ds]
      · rw [firstFirstGeneric r q hr hq a ha h h' d,
          firstFirstGeneric q r hq hr a ha h' h ds,sym]
        by_cases he : dot r.2 a = -1 ∧ dot q.2 a = -1 ∧ dot r.2 q.2 = 0
        · rw [if_pos he,if_pos ⟨he.2.1,he.1,he.2.2⟩,latAddAssoc]
          have hsign := congrArg (fun n : Int => (Int.cast n : R)) (dOrthSign r.2 q.2 a he.2.2)
          simp only [Ring.intCast_mul] at hsign ⊢
          grind
        · rw [if_neg he,if_neg (fun h => he ⟨h.2.1,h.1,h.2.2⟩)]

theorem nonnegativeCommutes (r q : X) (hr : dot r.2 r.2 = 2) (hq : dot q.2 q.2 = 2)
    (hn : r.2 ≠ q.2) (d : dot r.2 q.2 = 0 ∨ dot r.2 q.2 = 1)
    (v : Slot → R) (x y : R) (s : Slot) (hs : s ∈ slots) :
    transposeAct q y (transposeAct r x v) s = transposeAct r x (transposeAct q y v) s := by
  have sym : dot q.2 r.2 = dot r.2 q.2 := by unfold dot; omega
  have a := firstFirstComm r q hr hq hn d v s hs
  have b := DtwoFirstZero r q hr hq (by omega) v s
  have c := DtwoFirstZero q r hq hr (by omega) v s
  have b' := DfirstTwoZero r q hr hq (by omega) v s
  have c' := DfirstTwoZero q r hq hr (by omega) v s
  change transposeAct r x v s + y*D₁ q (transposeAct r x v) s + y*y*D₂ q (transposeAct r x v) s =
    transposeAct q y v s + x*D₁ r (transposeAct q y v) s + x*x*D₂ r (transposeAct q y v) s
  rw [mixedExpand₁,mixedExpand₂,mixedExpand₁,mixedExpand₂,a,b.1,b.2,c.1,c.2,b',c']
  unfold transposeAct D₁ D₂
  grind

end Scalar
end G2.Pin.RootGroup
