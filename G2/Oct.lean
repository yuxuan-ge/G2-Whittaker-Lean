import Std

/-!
The split octonion coordinates of §9.1 and Appendix A.1.
Basis order throughout: e, f, S₁, S₂, S₃, T₁, T₂, T₃.
The product is binary. No reassociation of octonion products is used.
-/
namespace G2.Oct
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure O (R : Type) where
  a : R
  b : R
  s₁ : R
  s₂ : R
  s₃ : R
  t₁ : R
  t₂ : R
  t₃ : R
  deriving DecidableEq, Repr

variable {R : Type} [CommRing R]

def add (x y : O R) : O R :=
  ⟨x.a+y.a, x.b+y.b, x.s₁+y.s₁, x.s₂+y.s₂, x.s₃+y.s₃,
   x.t₁+y.t₁, x.t₂+y.t₂, x.t₃+y.t₃⟩

def sc (c : R) (x : O R) : O R :=
  ⟨c*x.a, c*x.b, c*x.s₁, c*x.s₂, c*x.s₃, c*x.t₁, c*x.t₂, c*x.t₃⟩

def cj (x : O R) : O R :=
  ⟨x.b, x.a, -x.s₁, -x.s₂, -x.s₃, -x.t₁, -x.t₂, -x.t₃⟩

def tr (x : O R) : R := x.a + x.b
def norm (x : O R) : R := x.a*x.b - (x.s₁*x.t₁ + x.s₂*x.t₂ + x.s₃*x.t₃)
def oneO : O R := ⟨1,1,0,0,0,0,0,0⟩
def zO : O R := ⟨0,0,0,0,0,0,0,0⟩

def mul (x y : O R) : O R :=
  ⟨x.a*y.a + (x.s₁*y.t₁+x.s₂*y.t₂+x.s₃*y.t₃),
   x.b*y.b + (x.t₁*y.s₁+x.t₂*y.s₂+x.t₃*y.s₃),
   x.a*y.s₁ + y.b*x.s₁ + (x.t₂*y.t₃ - x.t₃*y.t₂),
   x.a*y.s₂ + y.b*x.s₂ + (x.t₃*y.t₁ - x.t₁*y.t₃),
   x.a*y.s₃ + y.b*x.s₃ + (x.t₁*y.t₂ - x.t₂*y.t₁),
   x.b*y.t₁ + y.a*x.t₁ - (x.s₂*y.s₃ - x.s₃*y.s₂),
   x.b*y.t₂ + y.a*x.t₂ - (x.s₃*y.s₁ - x.s₁*y.s₃),
   x.b*y.t₃ + y.a*x.t₃ - (x.s₁*y.s₂ - x.s₂*y.s₁)⟩

def B (x y : O R) : R := tr (mul x (cj y))

def e : O R := ⟨1,0,0,0,0,0,0,0⟩
def f : O R := ⟨0,1,0,0,0,0,0,0⟩
def S₁ : O R := ⟨0,0,1,0,0,0,0,0⟩
def S₂ : O R := ⟨0,0,0,1,0,0,0,0⟩
def S₃ : O R := ⟨0,0,0,0,1,0,0,0⟩
def T₁ : O R := ⟨0,0,0,0,0,1,0,0⟩
def T₂ : O R := ⟨0,0,0,0,0,0,1,0⟩
def T₃ : O R := ⟨0,0,0,0,0,0,0,1⟩
def basis : List (O Int) := [e,f,S₁,S₂,S₃,T₁,T₂,T₃]

theorem conjProduct (x y : O R) : cj (mul x y) = mul (cj y) (cj x) := by
  simp only [mul, cj, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem normProduct (x : O R) : mul x (cj x) = sc (norm x) oneO := by
  simp only [mul, cj, sc, norm, oneO, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem normMultiplicative (x y : O R) :
    norm (mul x y) = norm x * norm y := by
  simp only [norm, mul]
  repeat' apply And.intro
  all_goals grind only

theorem polarization (x y : O R) :
    B x y = norm (add x y) - norm x - norm y := by
  simp only [B, tr, mul, cj, norm, add]
  repeat' apply And.intro
  all_goals grind only

theorem T₂T₃ : mul (T₂ : O R) T₃ = S₁ := by
  simp only [T₂, T₃, mul, S₁, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

/-- Sparse cofactor expansion along the first row, used on square matrices.
    A non-square list is rejected by the size check in the wrapper. -/
def laplace : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, a::rows => (a.zipIdx.map fun (v,j) =>
    if v == 0 then 0 else (if j%2 == 0 then v else -v) *
      laplace n (rows.map (·.eraseIdx j))).sum

def det (m : List (List Int)) : Int :=
  if m.all (fun row => row.length == m.length) then laplace m.length m else 0

def gram : List (List Int) := basis.map fun x => basis.map (B x)

theorem pairing : gram =
    [[0,1,0,0,0,0,0,0], [1,0,0,0,0,0,0,0],
     [0,0,0,0,0,-1,0,0], [0,0,0,0,0,0,-1,0], [0,0,0,0,0,0,0,-1],
     [0,0,-1,0,0,0,0,0], [0,0,0,-1,0,0,0,0], [0,0,0,0,-1,0,0,0]] ∧
     det gram = 1 := by decide +kernel

/-- Independent check of all 64 structure products by the four families
    of Peirce rules. An entry is encoded by its actual signed basis vector. -/
def neg (x : O R) : O R := sc (-1) x

theorem products : (basis.map fun x => basis.map (mul x)) =
    [[e,zO,S₁,S₂,S₃,zO,zO,zO],
     [zO,f,zO,zO,zO,T₁,T₂,T₃],
     [zO,S₁,zO,neg T₃,T₂,e,zO,zO],
     [zO,S₂,T₃,zO,neg T₁,zO,e,zO],
     [zO,S₃,neg T₂,T₁,zO,zO,zO,e],
     [T₁,zO,f,zO,zO,zO,S₃,neg S₂],
     [T₂,zO,zO,f,zO,neg S₃,zO,S₁],
     [T₃,zO,zO,zO,f,S₂,neg S₁,zO]] := by decide +kernel

def cone (a₁ a₂ a₃ : R) (x y z : O R) : Prop :=
  norm x = a₁*a₂ ∧ norm y = a₁*a₃ ∧ norm z = a₂*a₃ ∧
  sc a₃ (cj x) = mul z y ∧ sc a₂ (cj y) = mul x z ∧ sc a₁ (cj z) = mul y x

theorem frameRank : cone (0 : R) 0 1 S₁ T₂ T₃ := by
  simp only [cone, norm, S₁, T₂, T₃, mul, sc, cj, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem conjInvolutive (x : O R) : cj (cj x) = x := by
  cases x
  simp only [cj, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem normConj (x : O R) : norm (cj x) = norm x := by
  simp only [cj, norm]
  repeat' apply And.intro
  all_goals grind only

theorem normScale (t : R) (x : O R) : norm (sc t x) = t*t*norm x := by
  simp only [sc, norm]
  repeat' apply And.intro
  all_goals grind only

theorem schurLeft (y z : O R) :
    mul y (mul (cj y) (cj z)) = sc (norm y) (cj z) := by
  simp only [mul, cj, norm, sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem schurRight (y z : O R) :
    mul (mul (cj y) (cj z)) z = sc (norm z) (cj y) := by
  simp only [mul, cj, norm, sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem scaleLeft (t : R) (x y : O R) :
    mul (sc t x) y = sc t (mul x y) := by
  simp only [mul, sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem scaleRight (t : R) (x y : O R) :
    mul x (sc t y) = sc t (mul x y) := by
  simp only [mul, sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem scaleScale (s t : R) (x : O R) : sc s (sc t x) = sc (s*t) x := by
  simp only [sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem scaleOne (x : O R) : sc 1 x = x := by
  cases x
  simp only [sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem scaleConj (s : R) (x : O R) : cj (sc s x) = sc s (cj x) := by
  simp only [cj, sc, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

/-- The chart is valid over a ring whenever a₃ is a unit with chosen
    inverse h. In a field only the nonvanishing of a₃ is needed. -/
theorem chartUnit (a₁ a₂ a₃ h : R) (x y z : O R) (hu : a₃*h = 1) :
    cone a₁ a₂ a₃ x y z ↔
    a₁ = h * norm y ∧ a₂ = h * norm z ∧ x = sc h (mul (cj y) (cj z)) := by
  constructor
  · rintro ⟨_,hy,hz,hx,_,_⟩
    refine ⟨by rw [hy]; grind, by rw [hz]; grind, ?_⟩
    have h1 : h*a₃ = 1 := by grind
    rw [← conjProduct, ← hx, scaleConj, conjInvolutive, scaleScale, h1, scaleOne]
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨?_, by grind, by grind, ?_, ?_, ?_⟩
    · rw [normScale, normMultiplicative, normConj, normConj]
      grind
    · rw [scaleConj, conjProduct, conjInvolutive, conjInvolutive, scaleScale, hu, scaleOne]
    · rw [scaleLeft, schurRight, scaleScale]
    · rw [scaleRight, schurLeft, scaleScale]

theorem chart {K : Type} [Field K] (a₁ a₂ a₃ : K) (x y z : O K) (hu : a₃ ≠ 0) :
    cone a₁ a₂ a₃ x y z ↔
    a₁ = a₃⁻¹ * norm y ∧ a₂ = a₃⁻¹ * norm z ∧ x = sc a₃⁻¹ (mul (cj y) (cj z)) :=
  chartUnit _ _ _ _ _ _ _ (Field.mul_inv_cancel hu)

def plus (u d : R) : O R := ⟨0,0,u,0,0,0,d,0⟩
def third (l w : R) : O R := ⟨0,0,l,0,0,0,w,1⟩

/-- Six tests against the nonnegative weight spaces in one entry. -/
def tests (x : O R) : O R :=
  ⟨B x e, B x f, B x S₃, B x T₃, B x S₁, B x T₂, 0, 0⟩

theorem testsFormula (x : O R) :
    tests x = ⟨x.b,x.a,-x.t₃,-x.s₃,-x.t₁,-x.s₂,0,0⟩ := by
  simp only [tests, B, tr, mul, e, f, S₃, T₃, S₁, T₂, cj, O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem restrictedChart (u d w l : R) (x : O R) :
    cone 0 0 1 x (plus u d) (third l w) ↔ x = plus d 0 := by
  rw [chartUnit _ _ _ (1 : R) _ _ _ (Semiring.one_mul 1), scaleOne]
  have h : mul (cj (plus u d)) (cj (third l w)) = plus d 0 := by
    simp only [mul, cj, plus, third, O.mk.injEq]
    repeat' apply And.intro
    all_goals grind only
  rw [h]
  have hy : (0:R) = 1 * norm (plus u d) := by simp only [norm, plus]; grind
  have hz : (0:R) = 1 * norm (third l w) := by simp only [norm, third]; grind
  exact ⟨fun k => k.2.2, fun k => ⟨hy, hz, k⟩⟩

theorem restrictionY (y : O R) :
    tests y = tests T₂ ↔ y = plus y.s₁ y.t₂ := by
  cases y
  simp only [testsFormula, T₂, plus, O.mk.injEq,
    AddCommGroup.neg_zero, eq_self, true_and, and_true]
  grind

theorem restrictionZ (z : O R) :
    tests z = tests T₃ ↔ z = third z.s₁ z.t₂ := by
  cases z
  simp only [testsFormula, T₃, third, O.mk.injEq,
    AddCommGroup.neg_zero, eq_self, true_and, and_true]
  grind

theorem restrictedFiber (x y z : O R) :
    (cone 0 0 1 x y z ∧ tests x = tests S₁ ∧ tests y = tests T₂ ∧ tests z = tests T₃) ↔
    ∃ u d w l : R, x = plus d 0 ∧ y = plus u d ∧ z = third l w := by
  constructor
  · rintro ⟨hc,_,hy,hz⟩
    have hy := (restrictionY y).mp hy
    have hz := (restrictionZ z).mp hz
    refine ⟨y.s₁, y.t₂, z.t₂, z.s₁, ?_, hy, hz⟩
    rw [hy, hz, restrictedChart] at hc
    exact hc
  · rintro ⟨u,d,w,l,rfl,rfl,rfl⟩
    refine ⟨(restrictedChart _ _ _ _ _).mpr rfl, ?_, (restrictionY _).mpr rfl,
       (restrictionZ _).mpr rfl⟩
    rw [testsFormula, testsFormula]
    rfl

end G2.Oct
