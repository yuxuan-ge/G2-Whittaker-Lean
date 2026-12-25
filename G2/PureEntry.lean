import G2.Graph

/-! Normalized even forms and the graph chart, (A.6) and §10.3.
The degree-two input is an arbitrary matrix in *coefficient* order
(F₂(s,t) = ⟨As,t⟩). Neither a graph nor a skew matrix is a parameter.
The higher coordinates are allowed to be arbitrary functions. -/
namespace G2.Entry
open Lean.Grind G2.Coord
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

abbrev Col (R : Type) := V R × V R
structure Mat (R : Type) where
  p : M R
  b : M R
  c : M R
  d : M R
abbrev Four (R : Type) := Col R → Col R → Col R → Col R → R
abbrev Six (R : Type) := Col R → Col R → Four R
structure Even (R : Type) where
  coeff : Mat R
  f4 : Four R
  f6 : Six R
variable {R : Type} [CommRing R]
def z : V R := (0,0,0)
def e₁ : V R := (1,0,0)
def e₂ : V R := (0,1,0)
def e₃ : V R := (0,0,1)

def app (A : Mat R) (x : Col R) : Col R :=
  (add (mv A.p x.1) (mv A.b x.2), add (mv A.c x.1) (mv A.d x.2))
def dot6 (x y : Col R) := dot x.1 y.1 + dot x.2 y.2
def f2 (F : Even R) (s t : Col R) := dot6 (app F.coeff s) t
def lam (y s : Col R) := dot y.1 s.2 - dot y.2 s.1
def sympl (x y : Col R) := dot x.1 y.2 - dot x.2 y.1
def minusM (A : M R) : M R := (smul (-1) A.1,smul (-1) A.2.1,smul (-1) A.2.2)
/-- Compute X = -J A in column conventions, so the alternating matrix of
    F₂ in *argument* order is Aᵗ = -J X on the isotropic locus. -/
def readX (F : Even R) : Mat R :=
  ⟨minusM F.coeff.c,minusM F.coeff.d,F.coeff.p,F.coeff.b⟩

/-- Odd components of (ι_s + λ_y ∧)F. The even scalar coordinate is 1. -/
def lin (F : Even R) (s y a : Col R) := f2 F s a + lam y a
def tri (F : Even R) (s y a b c : Col R) :=
  F.f4 s a b c + (lam y a*f2 F b c - lam y b*f2 F a c + lam y c*f2 F a b)
def five (F : Even R) (s y a b c d e : Col R) :=
  F.f6 s a b c d e + (lam y a*F.f4 b c d e - lam y b*F.f4 a c d e
       + lam y c*F.f4 a b d e - lam y d*F.f4 a b c e + lam y e*F.f4 a b c d)
def ann (F : Even R) (s y : Col R) : Prop :=
  (∀ a, lin F s y a = 0) ∧ (∀ a b c, tri F s y a b c = 0) ∧
  (∀ a b c d e, five F s y a b c d e = 0)
def pfFour (h : Col R → Col R → R) (s a b c : Col R) :=
  h s a*h b c - h s b*h a c + h s c*h a b
def pfSix (h : Col R → Col R → R) (s a b c d e : Col R) :=
  h s a*pfFour h b c d e - h s b*pfFour h a c d e
  + h s c*pfFour h a b d e - h s d*pfFour h a b c e + h s e*pfFour h a b c d
def divided (F : Even R) : Prop := F.f4 = pfFour (f2 F) ∧ F.f6 = pfSix (f2 F)

theorem readTwo (F : Even R) (s t : Col R) :
    f2 F s t = -lam (app (readX F) s) t ∧
    f2 F s t = sympl t (app (readX F) s) := by
  simp only [f2,lam,sympl,dot6,app,readX,minusM,smul,add,mv,dot]
  constructor <;> grind (splits := 0)

theorem linGraph (F : Even R) (s y : Col R) :
    (∀ a, lin F s y a = 0) ↔ y = app (readX F) s := by
  simp only [lin,fun t => (readTwo F s t).1]
  generalize app (readX F) s = x
  rcases y with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  rcases x with ⟨⟨g,h,i⟩,⟨j,k,l⟩⟩
  constructor
  · intro hh
    have h1 := hh (e₁,z)
    have h2 := hh (e₂,z)
    have h3 := hh (e₃,z)
    have h4 := hh (z,e₁)
    have h5 := hh (z,e₂)
    have h6 := hh (z,e₃)
    simp only [lam,dot,e₁,e₂,e₃,z,Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 ⊢
    grind
  · intro he t
    rw [he]
    grind

/-- Thus the first projection of the annihilator is injective even without purity. -/
theorem injectiveFirst (F : Even R) (s y y' : Col R)
    (h : ann F s y) (k : ann F s y') : y = y' :=
  ((linGraph F s y).mp h.1).trans ((linGraph F s y').mp k.1).symm

theorem coefficients (F : Even R) :
    (∀ s, ∃ y, ann F s y) ↔ divided F := by
  have lamEq (s a : Col R) : lam (app (readX F) s) a = -f2 F s a := by
    rw [(readTwo F s a).1]
    grind
  constructor
  · intro h
    have hk (s : Col R) : ann F s (app (readX F) s) := by
      obtain ⟨y,hy⟩ := h s
      rw [← (linGraph F s y).mp hy.1]
      exact hy
    have h4 : F.f4 = pfFour (f2 F) := by
      funext s a b c
      have ht := (hk s).2.1 a b c
      simp only [tri,lamEq,pfFour] at ht ⊢
      grind
    refine ⟨h4,?_⟩
    funext s a b c d e
    have ht := (hk s).2.2 a b c d e
    simp only [five,h4,lamEq,pfSix] at ht ⊢
    grind
  · rintro ⟨h4,h6⟩ s
    refine ⟨app (readX F) s,(linGraph _ _ _).mpr rfl,?_,?_⟩
    · intro a b c
      simp only [tri,h4,lamEq,pfFour]
      grind
    · intro a b c d e
      simp only [five,h6,h4,lamEq,pfSix]
      grind

theorem exactGraph (F : Even R) (h : ∀ s, ∃ y, ann F s y) (s y : Col R) :
    ann F s y ↔ y = app (readX F) s := by
  constructor
  · exact fun k => (linGraph F s y).mp k.1
  · obtain ⟨w,hw⟩ := h s
    rw [← (linGraph F s w).mp hw.1]
    rintro rfl
    exact hw

/-- No division by two: alternating means zero on the diagonal. -/
def isotropic (A : Mat R) : Prop := ∀ s, sympl s (app A s) = 0
def selfAdjoint (A : Mat R) : Prop :=
  ∀ s t, sympl s (app A t) = sympl (app A s) t
def standard (P : M R) (b c : V R) : Mat R := ⟨P,alt b,alt c,tr3 P⟩

theorem diagonal (A : M R) :
    (∀ u, dot u (mv A u) = 0) ↔ A = alt (upper A) := by
  rcases A with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  constructor
  · intro ha
    have h1 := ha e₁
    have h2 := ha e₂
    have h3 := ha e₃
    have h4 := ha (1,1,0)
    have h5 := ha (1,0,1)
    have h6 := ha (0,1,1)
    simp only [mv,dot,e₁,e₂,e₃,upper,alt,skew,Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 ⊢
    grind
  · intro ha u
    rw [ha]
    simp only [alt,skew,mv,dot]
    grind

theorem transposeTest (A B : M R) (h : ∀ u v, dot u (mv B v) = dot v (mv A u)) :
    B = tr3 A := by
  have h11 := h e₁ e₁
  have h12 := h e₁ e₂
  have h13 := h e₁ e₃
  have h21 := h e₂ e₁
  have h22 := h e₂ e₂
  have h23 := h e₂ e₃
  have h31 := h e₃ e₁
  have h32 := h e₃ e₂
  have h33 := h e₃ e₃
  rcases B with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,j,k⟩⟩
  simp only [mv,dot,e₁,e₂,e₃,tr3,Prod.mk.injEq] at h11 h12 h13 h21 h22 h23 h31 h32 h33 ⊢
  grind

theorem blocks (A : Mat R) :
    isotropic A ↔ A = standard A.p (upper A.b) (upper A.c) := by
  constructor
  · intro h
    have hC (u : V R) : dot u (mv A.c u) = 0 := by
      have hh := h (u,z)
      simp only [app,sympl,add,mv,z,dot] at hh ⊢
      grind
    have hB (v : V R) : dot v (mv A.b v) = 0 := by
      have hh := h (z,v)
      simp only [app,sympl,add,mv,z,dot] at hh ⊢
      grind
    have hD : A.d = tr3 A.p := by
      apply transposeTest
      intro u v
      have hh := h (u,v)
      have hc := hC u
      have hb := hB v
      simp only [app,sympl,add,mv,dot] at hh hc hb ⊢
      grind
    have hb := (diagonal A.b).mp hB
    have hc := (diagonal A.c).mp hC
    exact congrArg (fun Q : M R × M R × M R => Mat.mk A.p Q.1 Q.2.1 Q.2.2)
      (show (A.b,A.c,A.d) = (alt (upper A.b),alt (upper A.c),tr3 A.p)
        from by simp only [Prod.mk.injEq]; exact ⟨hb,hc,hD⟩)
  · intro he s
    rw [he]
    simp only [standard,app,sympl,add,mv,tr3,dot,alt,skew]
    grind (splits := 0)

theorem graphShape (F : Even R) (ha : ∀ u, f2 F u u = 0) :
    isotropic (readX F) ∧ selfAdjoint (readX F) ∧
    readX F = standard (readX F).p (upper (readX F).b) (upper (readX F).c) := by
  have hi : isotropic (readX F) := by
    intro s
    rw [← (readTwo F s s).2]
    exact ha s
  have hb := (blocks _).mp hi
  refine ⟨hi,?_,hb⟩
  rw [hb]
  intro u v
  simp only [standard,app,sympl,add,mv,tr3,dot,alt,skew]
  grind (splits := 0)
end G2.Entry
