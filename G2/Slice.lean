import G2.Matrix

/-! §10.3–10.4. Ordinary and fractional actions and the final representatives.
Here p is the (2,3) entry. The zero-diagonal shape uses p = 1 after the graph test. -/
namespace G2.Coord
open Lean.Grind
set_option maxHeartbeats 1500000
variable {R : Type u} [CommRing R]

def sliceP (s r p : R) : M R := ((0,s,r),(0,0,p),(0,0,0))
def ordinary (a b c : R) (P : M R) := mm (mm (h a b c) P) (invH a b c)
def denom (t : R) (P : M R) : M R :=
  plus (h 0 0 0) (smul t P.1,smul t P.2.1,smul t P.2.2)
def fractional (t : R) (P : M R) :=
  mm P (invH (t*P.1.2.1) (t*P.2.1.2.2) (t*P.1.2.2))

theorem denominator (s r p t : R) :
    denom t (sliceP s r p) = h (t*s) (t*p) (t*r) ∧
    det3 (denom t (sliceP s r p)) = 1 := by
  have he : denom t (sliceP s r p) = h (t*s) (t*p) (t*r) := by
    simp only [denom,sliceP,plus,add,smul,h,Prod.mk.injEq]
    grind
  exact ⟨he, he.symm ▸ detH (t*s) (t*p) (t*r)⟩

theorem conjugateP (s r p a b c : R) :
    ordinary a b c (sliceP s r p) = sliceP s (r+a*p-s*b) p := by
  simp only [ordinary,invH,h,sliceP,mm,mv,tr3,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
theorem fractionalP (s r p t : R) :
    fractional t (sliceP s r p) = sliceP s (r-t*s*p) p := by
  simp only [fractional,sliceP,invH,h,mm,mv,tr3,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
def orbitShift (s p a b t : R) := p*a - s*b - s*p*t
def linearChi (a b t : R) := a-b-t

theorem commutingP (s r p a b c t : R) :
    ordinary a b c (fractional t (sliceP s r p)) =
      fractional t (ordinary a b c (sliceP s r p)) ∧
    fractional t (ordinary a b c (sliceP s r p)) =
      sliceP s (r + orbitShift s p a b t) p := by
  simp only [fractionalP,conjugateP]
  simp only [sliceP,orbitShift,Prod.mk.injEq]
  grind

/-- This statement concerns the linear exponents before application of ψ. -/
theorem kernelCriterion (s : R) :
    (∀ a b t, orbitShift s 1 a b t = 0 → linearChi a b t = 0) ↔ s = 1 := by
  constructor
  · intro hx
    have H := hx s 1 0 (by unfold orbitShift; grind)
    unfold linearChi at H
    grind
  · intro hs a b t
    unfold orbitShift linearChi
    grind

theorem regularSlice (a b r t : R) :
    (orbitShift 1 1 a b t = 0 ↔ t = a-b) ∧
    fractional r (sliceP 1 r 1) = sliceP 1 0 1 ∧
    fractional (-r) (sliceP 1 0 1) = sliceP 1 r 1 ∧
    linearChi a b (a-b+r) = -r := by
  simp only [fractionalP]
  simp only [orbitShift,sliceP,linearChi,Prod.mk.injEq]
  grind

/-- The k₀x_α(r) shear leaves c fixed. These are the other coordinates,
in order (a,b,r), mapped to (a,b,t). -/
def kMap (v : V R) : V R := (v.1,v.2.1,v.1-v.2.1+v.2.2)
def kDer : M R := ((1,0,0),(0,1,0),(1,-1,1))
theorem kShear (p v : V R) (z : R) :
    kMap (add p (smul z v)) = add (kMap p) (smul z (mv kDer v)) ∧
    det3 (kDer : M R) = 1 := by
  simp only [kMap,kDer,det3,mv,dot,add,smul,Prod.mk.injEq]
  grind

/-- The matrix C is the one in (eq:bridge-b1), with first row and column zero. -/
def trailing (a b c : R) : M R := ((0,0,0),(0,a,b),(0,b,c))
def moveC (r : R) (v : V R) :=
  let P := sliceP 1 r 1
  let C := trailing v.1 v.2.1 v.2.2
  minus (mm P C) (mm C (tr3 P))
def cMap (r : R) (v : V R) : V R := (v.1+r*v.2.1,v.2.1+r*v.2.2,v.2.2)
def unC (r : R) (v : V R) : V R :=
  let c := v.2.2
  let b := v.2.1-r*c
  (v.1-r*b,b,c)
theorem skewShift (r a b c : R) :
    moveC r (a,b,c) = skew (a+r*b) (b+r*c) c := by
  simp only [moveC,trailing,sliceP,mm,mv,tr3,dot,minus,sub,skew,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
theorem inverseC (r : R) (v : V R) :
    cMap r (unC r v) = v ∧ unC r (cMap r v) = v := by
  rcases v with ⟨a,b,c⟩
  simp only [cMap,unC,Prod.mk.injEq]
  grind

/-- Allow r itself to vary. Its derivative gives the off-diagonal column
(b,c,0), and the (a,b,c) diagonal block is h(r,r,0). -/
theorem cJac (r a b c z dr : R) (v : V R) :
    cMap (r+z*dr) (add (a,b,c) (smul z v)) =
      add (add (cMap r (a,b,c)) (smul z (add (mv (h r r 0) v) (dr*b,dr*c,0))))
        (z^2*dr*v.2.1,z^2*dr*v.2.2,0) ∧
    det3 (h r r 0) = 1 := by
  refine ⟨?_,detH _ _ _⟩
  simp only [cMap,add,smul,mv,h,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

end G2.Coord
