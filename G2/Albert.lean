import G2.Compatibility
import G2.Spin

/-! Comparison on the 27 translation columns. D⁺,D⁻ are two copies
of the fifth exterior degree. The second copy uses lowering by E₂₁.
No operation on an octonion in this file is defined via the spin action. -/
namespace G2.Albert
open G2.Spin
open G2.Oct hiding B
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

abbrev OI := O Int
def edges : List Pair := [(0,1),(0,2),(1,2)]
def rest (p : Pair) := 3 - p.1 - p.2
def zero : Blade := (0,0)
def triples := [false,true]
/-- Parameter s=true for S, false for T. -/
def elem (positive s : Bool) : OI :=
  if positive then (if s then S₁ else T₂) else (if s then S₂ else T₁)
def blade (p : Pair) (positive s : Bool) : Blade :=
  let c := up p bet
  if s then scale (-1) (replaceW (rest p) c)
  else if positive then scale (-1) c else c
def cols := edges.flatMap fun p => triples.map (p,·)
def off (p : Pair) (x : OI) (i j : Nat) : OI :=
  if (i,j) = p then x else if (j,i) = p then cj x else zO

/-- Encoding a signed basis column. none signals failure, never zero. -/
def encode (p : Pair) (positive : Bool) (x : OI) : Option Blade :=
  if x = zO then some zero
  else if x = elem positive true then some (blade p positive true)
  else if x = elem positive false then some (blade p positive false)
  else if x = neg (elem positive true) then some (scale (-1) (blade p positive true))
  else if x = neg (elem positive false) then some (scale (-1) (blade p positive false))
  else none

theorem primitiveDeck :
    (triples.all fun positive =>
      let deck := cols.map fun (p,s) => blade p positive s
      deck.length == 6 && (deck.map Prod.snd).eraseDups.length == 6 &&
      (cols.all fun (p,s) =>
        let a := blade p positive s
        a.1.natAbs == 1 && a.2 < 64 &&
        (bits a.2).length == 5 &&
        !a.2.testBit (rest p + (if s then 3 else 0)))) = true := by
  decide +kernel

theorem thetaStrings :
    (cols.all fun (p,s) =>
      let a := elem true s
      let b := elem false s
      let u := blade p true s
      let v := blade p false s
      encode p true (Y 6 a) == some zero &&
      encode p false (E 2 1 b) == some zero &&
      encode p false (E 2 1 a) == some u &&
      encode p true (Y 6 b) == some v &&
      decide (Y 6 (E 2 1 a) = a ∧ E 2 1 (Y 6 b) = b)) = true := by
  decide +kernel

def subst (i j : Nat) (b : Blade) := eps i (iota j b)
def substs (xs : List Pair) (b : Blade) :=
  (xs.map fun (i,j) => subst i j b).filter (fun a => a.1 != 0)
def single (a : Blade) : List Blade := if a.1 = 0 then [] else [a]
def cmp (p : Pair) (positive : Bool) (x : OI) (bs : List Blade) :=
  (encode p positive x).map single == some bs

def short (raising : Bool) (x : OI) := if raising then Y 1 x else neg (D 3 x)
def copyUnits (raising : Bool) := Q.three.map fun i =>
  if raising then (i,3+i) else (3+i,i)
def hs (i j : Nat) : List Pair := [(i,j),(3+i,3+j)]

theorem shortStrings :
    (triples.all fun positive => cols.all fun (p,s) => triples.all fun raising =>
      let x := elem positive s
      let a := blade p positive s
      cmp p positive (short raising x) (substs (copyUnits raising) a) &&
      decide (add (short true (short false x)) (neg (short false (short true x))) =
        sc (if s then 1 else -1) x)) = true := by
  decide +kernel

/-- First-order coefficient on the (i,k) entry of (A.2).
The second summand matters when k=i. -/
def shear (i j : Nat) (q : OI) (p : Pair) (x : OI) (k : Nat) :=
  let a := mul q (off p x j k)
  if i = k then add a (mul (off p x k j) (cj q)) else a

/-- Only the ith row and its conjugate column can move. The
opposite column is computed independently and compared as well. -/
def shearTest (i j : Nat) (q : OI) (units : List Pair)
    (p : Pair) (positive s : Bool) :=
  let x := elem positive s
  let a := blade p positive s
  let t := substs units a
  let k := 3 - i - j
  let y := shear i j q p x k
  decide (shear i j q p x i = zO ∧ shear i j q p x j = zO ∧
          mul (off p x k j) (cj q) = cj y) &&
  (if i < k then cmp (i,k) positive y t else cmp (k,i) positive (cj y) t)

def ordered := edges ++ edges.map Prod.swap
def matrixQ (u v : Nat) : OI :=
  Compat.embedQ (Q.unitQ (if u = v then (if u = 0 then 1 else 0)
                else if u = 0 then 3 else 2))
def qUnits : List Pair := [(0,0),(0,1),(1,0),(1,1)]

theorem offBlock :
    (ordered.all fun (i,j) => qUnits.all fun (u,v) =>
      Q.phi (if u=v then Q.unitQ (if u=0 then 1 else 0)
             else Q.unitQ (if u=0 then 3 else 2)) ==
        (delta u 0*delta v 0,delta u 0*delta v 1,delta u 1*delta v 0,delta u 1*delta v 1) &&
      triples.all fun positive => cols.all fun (p,s) =>
        shearTest i j (matrixQ u v) [(i+3*u,j+3*v)] p positive s) = true := by
  decide +kernel

theorem diagonalU3 :
    (ordered.all fun (i,j) => triples.all fun positive =>
      cols.all fun (p,s) => shearTest i j oneO (hs i j) p positive s) = true := by
  decide +kernel


/-- θ lowering of the degree-one operators, independently in Oct. -/
def lowY (l : Nat) (x : OI) : OI :=
  match l with
  | 2 => neg (E 3 1 x)
  | 3 => D' 1 x
  | 4 => D 2 x
  | 5 => E 2 3 x
  | _ => zO
def deriv (positive : Bool) (l : Nat) (x : OI) :=
  if positive then Y l x else lowY l x
def middle := [2,3,4,5]

theorem lowerStrings :
    (middle.all fun l => Oct.basis.all fun x =>
      decide (add (E 2 1 (Y l x)) (neg (Y l (E 2 1 x))) = lowY l x ∧
              add (Y 6 (lowY l x)) (neg (lowY l (Y 6 x))) = Y l x ∧
              Y 6 (Y l x) = Y l (Y 6 x) ∧
              E 2 1 (lowY l x) = lowY l (E 2 1 x))) = true := by
  decide +kernel

/-- Enumerate the
subsets of a given size, with the coefficient sign in (A.5). -/
def packet (l : Nat) :=
  ((List.range 8).filter fun r => (bits r).length + 2 == l).map fun r =>
    scale (if l = 3 then -1 else 1) (Spin.B r)
def qColumn (c : Q.Column) := Compat.embedQ (Q.herm c c.1 c.2.1)
def translate (c : Q.Column) (l : Nat) :=
  let terms := Q.rows.filterMap fun p =>
    if Q.coeff c p = 0 then none else some (p,-Q.coeff c p)
  (terms.flatMap fun (p,a) => (packet l).map fun b => scale a (up p b)).filter (·.1 != 0)

/-- [Y, D⁰] on all fifteen columns, and the zero next step.
The minus in translate reverses the order of the Lie bracket.
Used for both θ signs; on the diagonal the octonionic derivation
must vanish independently. -/
def testD0 (positive : Bool) :=
  middle.all fun l =>
    (Q.columns.all fun c =>
      let x := deriv positive l (qColumn c)
      let t := translate c l
      if c.1 = c.2.1 then decide (x = zO) && t.isEmpty
      else cmp (c.1,c.2.1) positive x t) &&
    (cols.all fun (p,s) =>
      decide (deriv positive l (elem positive s) = zO) &&
        Q.rows.all fun r => up r (blade p positive s) == zero)

theorem positiveActions :
    middle.map (fun l => (packet l).length) = [1,3,3,1] ∧
    testD0 true = true ∧ testD0 false = true := by
  decide +kernel

/-- Recover the D⁰ matrix coefficient by pairing with the opposite
bivector. The minus is forced by ([s,t],Fθ) = -(s,[Fθ,t]).
The sign reverses for the lowered packet acting on D⁺. -/
def oppositeCoeff (positive : Bool) (l : Nat) (b : Blade) (r : Pair) :=
  let a := ((packet l).map fun s => topPair (down r s) b).sum
  if positive then -a else a

def extract (x : OI) : Q.Quat Int := (x.a,x.b,x.s₃,x.t₃)
def entry (p : Pair) (x : OI) (r : Pair) :=
  let q := extract (off p x (r.1%3) (r.2%3))
  Q.read (Q.block q) (r.1/3) (r.2/3)

def testOther (positive : Bool) :=
  middle.all fun l => cols.all fun (p,s) =>
    let y := deriv positive l (elem (!positive) s)
    let t := blade p (!positive) s
    decide (Compat.embedQ (extract y) = y) &&
      Q.rows.all fun r => entry p y r == oppositeCoeff positive l t r

theorem negativeActions :
    testOther true = true ∧ testOther false = true := by
  decide +kernel

/-- The θ bracket normalized by the octonion copies themselves. -/
def pairPackets (l r : Nat) :=
  ((packet l).map fun a => ((packet r).map fun b => topPair a b).sum).sum

theorem centralComparison :
    pairPackets 2 5 = -1 ∧ pairPackets 3 4 = -3 ∧
    (middle.all fun l => middle.all fun r => Oct.basis.all fun x =>
      decide (Oct.bracket l r x = sc (pairPackets l r) (Y 6 x))) = true := by
  decide +kernel


def wt (i : Nat) (b : Blade) : Int := if b.2.testBit i then 1 else 0
def rowWt (i : Nat) (p : Pair) := delta i p.1 + delta i p.2
def spinWt (i : Nat) (b : Blade) := wt i b + wt (3+i) b - 1

/-- Row dilations on all translation columns. On a spin column
each of the two individual half-weights has shift −1/2. -/
theorem rowDilations :
    (Q.three.all fun i =>
      (triples.all fun positive => cols.all fun (p,s) =>
          spinWt i (blade p positive s) == rowWt i p) &&
      (Q.columns.all fun c => Q.rows.all fun r =>
        Q.coeff c r * rowWt i (c.1,c.2.1) ==
        Q.coeff c r * rowWt i (r.1%3,r.2%3))) = true := by
  decide +kernel

/-- The six missing same-block substitutions are obtained by
commutators through another block; all opposite substitutions
give the differences of the two occupations. -/
theorem generateInside :
    (triples.all fun positive => cols.all fun (p,s) =>
      let a := blade p positive s
      let indices := List.range 6
      indices.all fun i => indices.all fun j =>
        let k := (i+1)%3
        diffEq (subst i j (subst j i a)) (subst j i (subst i j a))
          (scale (wt i a - wt j a) a) zero &&
        (i == j || i%3 != j%3 ||
        (k%3 != i%3 && k%3 != j%3 &&
        diffEq (subst i k (subst k j a)) (subst k j (subst i k a))
          (subst i j a) zero))) = true := by
  decide +kernel

section Linear
variable {R : Type} [Lean.Grind.CommRing R]
/-- Coefficientwise base change. The intended specialization sends
each computed integer coefficient to its image in R. -/
def total (z : Int → R) (u : Nat → R) (v : Pair × Bool → R)
    (c : Nat → Pair × Bool → Int) : R :=
  (middle.map fun l => (cols.map fun j => u l * v j * z (c l j)).foldr (· + ·) 0).foldr (· + ·) 0

/-- All combinations of the four derivations against all combinations
of the opposite six columns, in each of the fifteen target rows. -/
theorem mixedLinear (z : Int → R) (u : Nat → R) (v : Pair × Bool → R)
    (positive : Bool) (r : Pair) (hr : r ∈ Q.rows) :
    total z u v (fun l j =>
      entry j.1 (deriv positive l (elem (!positive) j.2)) r) =
    total z u v (fun l j => oppositeCoeff positive l (blade j.1 (!positive) j.2) r) := by
  have h : testOther positive = true := by
    cases positive
    · exact negativeActions.2
    · exact negativeActions.1
  unfold total
  refine congrArg (fun xs : List R => xs.foldr (· + ·) 0) (List.map_congr_left ?_)
  intro l hl
  refine congrArg (fun xs : List R => xs.foldr (· + ·) 0) (List.map_congr_left ?_)
  rintro ⟨p,s⟩ hj
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h l hl) (p,s) hj
  simp only [Bool.and_eq_true] at hc
  have eqn := eq_of_beq (List.all_eq_true.mp hc.2 r hr)
  exact congrArg (fun i => u l * v (p,s) * z i) eqn
end Linear

end G2.Albert
