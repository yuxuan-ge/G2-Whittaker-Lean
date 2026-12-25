import G2.Oct

/-! Integral pinning on the eight-dimensional split octonion module. -/
namespace G2.Oct
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {R : Type} [CommRing R]

/-- Short derivations at the three standard unit vectors.
    The T component is minus the cross product with the S component. -/
def D (i : Nat) (x : O R) : O R :=
  match i with
  | 1 => ⟨-x.t₁, x.t₁, x.a-x.b, 0, 0, 0, x.s₃, -x.s₂⟩
  | 2 => ⟨-x.t₂, x.t₂, 0, x.a-x.b, 0, -x.s₃, 0, x.s₁⟩
  | 3 => ⟨-x.t₃, x.t₃, 0, 0, x.a-x.b, x.s₂, -x.s₁, 0⟩
  | _ => zO

def swapST (x : O R) : O R :=
  ⟨x.a,x.b,x.t₁,x.t₂,x.t₃,x.s₁,x.s₂,x.s₃⟩

def D' (i : Nat) (x : O R) : O R := swapST (D i (swapST x))

def sComp (j : Nat) (x : O R) : R :=
  match j with | 1 => x.s₁ | 2 => x.s₂ | 3 => x.s₃ | _ => 0

def tComp (j : Nat) (x : O R) : R :=
  match j with | 1 => x.t₁ | 2 => x.t₂ | 3 => x.t₃ | _ => 0

def E (i j : Nat) (x : O R) : O R :=
  ⟨0,0,if i = 1 then sComp j x else 0, if i = 2 then sComp j x else 0,
   if i = 3 then sComp j x else 0,
   if j = 1 then -tComp i x else 0, if j = 2 then -tComp i x else 0,
   if j = 3 then -tComp i x else 0⟩

def Y (i : Nat) (x : O R) : O R :=
  match i with
  | 1 => D' 3 x
  | 2 => E 3 2 x
  | 3 => neg (D' 2 x)
  | 4 => D 1 x
  | 5 => E 1 3 x
  | 6 => E 1 2 x
  | _ => zO

/-- Integral second divided power. Its double is verified below. -/
def divTwo (i : Nat) (x : O R) : O R :=
  match i with
  | 1 => sc (-x.s₃) T₃
  | 3 => sc (-x.s₂) T₂
  | 4 => sc (-x.t₁) S₁
  | _ => zO

def expY (i : Nat) (t : R) (x : O R) : O R :=
  add x (add (sc t (Y i x)) (sc (t*t) (divTwo i x)))

def bracket (i j : Nat) (x : O R) : O R :=
  add (Y i (Y j x)) (neg (Y j (Y i x)))

/-- Direct matrix composition, including the inverse with parameter -t. -/
theorem adPolynomial (t : R) (x : O R) :
    expY 1 t (Y 2 (expY 1 (-t) x)) =
      add (Y 2 x) (add (sc (-t) (Y 3 x))
        (add (sc (t*t) (Y 4 x)) (sc (t*t*t) (Y 5 x)))) := by
  simp [expY, Y, D', D, swapST, E, sComp, tComp, divTwo, T₃, neg, add, sc,
    Semiring.mul_zero, Semiring.mul_one,
    AddCommGroup.neg_zero, Semiring.add_zero]
  repeat' apply And.intro
  all_goals grind only

theorem expInverse (t : R) (x : O R) :
    expY 1 t (expY 1 (-t) x) = x := by
  cases x
  simp [expY, Y, D', D, swapST, divTwo, T₃, add, sc, Semiring.mul_zero,
    Semiring.mul_one,
    Semiring.add_zero]
  repeat' apply And.intro
  all_goals grind only

def ys : List Nat := [1,2,3,4,5,6]

def isDerivation (op : O Int → O Int) : Bool :=
  basis.all fun x => basis.all fun y =>
    decide (op (mul x y) = add (mul (op x) y) (mul x (op y)))

theorem derivations : ys.all (fun i => isDerivation (Y i)) = true := by
  decide +kernel

theorem allRootsDerivations :
    [1,2,3].all (fun i => isDerivation (D i) && isDerivation (D' i) &&
      [1,2,3].all (fun j => i == j || isDerivation (E i j))) = true := by
  decide +kernel

/-- Rows enumerate the upper triangular array i < j, including zeros. -/
theorem allBrackets : (basis.all fun x => decide
    ((ys.map fun i => ((ys.drop i).map fun j => bracket i j x)) =
      [[neg (Y 3 x), sc (-2) (Y 4 x), sc 3 (Y 5 x), zO, zO],
       [zO, zO, neg (Y 6 x), zO], [sc (-3) (Y 6 x),zO,zO], [zO,zO], [zO], []])) = true := by
  decide +kernel

theorem powers : (ys.all fun i => basis.all fun x =>
    decide (Y i (Y i x) = sc 2 (divTwo i x) ∧ Y i (Y i (Y i x)) = zO)) = true := by
  decide +kernel

theorem movements : (ys.map fun i => [S₁,T₂,T₃].map (Y (R:=Int) i)) =
  [[zO,S₁,zO], [zO,zO,neg T₂], [zO,zO,S₁], [zO,zO,zO], [zO,zO,zO], [zO,zO,zO]] := by
  decide +kernel

def adOne (op : O Int → O Int) (x : O Int) : O Int :=
  add (Y 1 (op x)) (neg (op (Y 1 x)))

theorem adPowers : (basis.all fun x =>
    let u := adOne (Y 2)
    let v := adOne u
    let w := adOne v
    decide (u x = neg (Y 3 x) ∧ v x = sc 2 (Y 4 x) ∧ w x = sc 6 (Y 5 x) ∧
      adOne w x = zO)) = true := by
  decide +kernel

def span (a b c : R) : O R := ⟨0,0,a,0,0,0,b,c⟩

def V (t u q r s k : R) (x : O R) : O R :=
  expY 1 t (expY 2 u (expY 3 q (expY 4 r (expY 5 s (expY 6 k x)))))

theorem action (t u q r s k a b c : R) :
    V t u q r s k (span a b c) = span (a+t*b+(q-t*u)*c) (b-u*c) c := by
  simp [V, span, expY, Y, D', D, swapST, E, sComp, tComp, divTwo, T₃, T₂, S₁,
    neg, add, sc, zO, Semiring.mul_zero, Semiring.mul_one,
    Semiring.add_zero, AddCommGroup.neg_zero,
    AddCommGroup.sub_eq_add_neg]
  repeat' apply And.intro
  all_goals grind only

/-- General nonnegative entry in the basis S₁,T₂; e,f,S₃,T₃. -/
def nonneg (a b c d p q : R) : O R := ⟨a,b,p,0,c,0,q,d⟩

def freq (b₃₃ : R) (x y z : O R) : R := b₃₃ + B S₁ x + B T₂ y + B T₃ z

theorem pinOne (b₃₃ a b c d p q a' b' c' d' p' q' a'' b'' c'' d'' p'' q''
     t u m r s k h₁₂ h₂₃ : R) :
    freq b₃₃ (nonneg a b c d p q) (nonneg a' b' c' d' p' q')
      (nonneg a'' b'' c'' d'' p'' q'') -
      (V t u m r s k (span 0 1 0)).s₁ + (V t u m r s k (span 0 0 1)).t₂ +
      h₁₂ - h₂₃ = b₃₃ - c'' - t - u + h₁₂ - h₂₃ := by
  rw [action, action]
  simp only [freq, nonneg, B, tr, mul, cj, S₁, T₂, T₃, span]
  grind only

end G2.Oct
