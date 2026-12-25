import Std

/-! Integral exterior-coordinate computations for §9.2 and A.3.
Indices in the code start at zero. The §9.2 even vacuum, A.3 odd
module and A.3 graph vacuum are *different* polarizations. -/
namespace G2.Spin

set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

abbrev Pair := Nat × Nat
def six := List.range 6
def pairs : List Pair := six.flatMap fun i =>
  (six.filter (i < ·)).map (i, ·)
def p4 := pairs.filter fun p => p.1 == 3 || p.2 == 3
def bits (m : Nat) := six.filter (fun i => m.testBit i)
def parity (n : Nat) : Int := if n % 2 = 0 then 1 else -1

/-- Ascending wedge monomial on the six low bits with integral coefficient.
We use the unique zero blade (0,0). -/
abbrev Blade := Int × Nat
def vac : Blade := (1, 0)
def scale (a : Int) (b : Blade) : Blade :=
  if a = 0 then (0,0) else (a * b.1,b.2)
def op (contract : Bool) (i : Nat) (b : Blade) : Blade :=
  if b.1 == 0 || b.2.testBit i != contract then (0,0)
  else (b.1 * parity ((bits b.2).filter (· < i)).length, b.2 ^^^ (1 <<< i))
def eps := op false
def iota := op true
def up (p : Pair) (b : Blade) := eps p.1 (eps p.2 b)
def down (p : Pair) (b : Blade) := iota p.2 (iota p.1 b)
def delta (i j : Nat) : Int := if i = j then 1 else 0

/-- Compare a difference of blades to a difference by testing every
possibly nonzero coefficient, including the zero case. -/
def diffEq (a b c d : Blade) : Bool :=
  (a == b && c == d) || (a == c && b == d) ||
  [a.2,b.2,c.2,d.2].all fun i =>
    a.1 * delta a.2 i - b.1 * delta b.2 i ==
    c.1 * delta c.2 i - d.1 * delta d.2 i

def blades : List Blade := (List.range 64).map (1, ·)

/-- [εᵢ εⱼ, ιⱼ ιᵢ] is the coroot. -/
theorem coroot : (pairs.all fun p => blades.all fun b =>
    diffEq (up p (down p b)) (down p (up p b))
      (scale ((if b.2.testBit p.1 then 1 else 0) +
              (if b.2.testBit p.2 then 1 else 0) - 1) b) (0,0)) = true := by
  decide +kernel

/-- [ιᵢ ιⱼ, εₖ] = δⱼₖ ιᵢ − δᵢₖ ιⱼ on Λ*. -/
theorem pairContraction : (pairs.all fun p => six.all fun k => blades.all fun b =>
    diffEq (iota p.1 (iota p.2 (eps k b))) (eps k (iota p.1 (iota p.2 b)))
      (scale (delta p.2 k) (iota p.1 b)) (scale (delta p.1 k) (iota p.2 b))) = true := by
  decide +kernel

/-- [ιₖ, εᵢ εⱼ] = δₖᵢ εⱼ − δₖⱼ εᵢ on Λ*. -/
theorem pairWedge : (pairs.all fun p => six.all fun k => blades.all fun b =>
    diffEq (iota k (up p b)) (up p (iota k b))
      (scale (delta k p.1) (eps p.2 b)) (scale (delta k p.2) (eps p.1 b))) = true := by
  decide +kernel

/-- The normalized matrix is computed, even for the ten other pairs. -/
theorem pairing : p4 = [(0,3),(1,3),(2,3),(3,4),(3,5)] ∧
    (pairs.all fun p => down p vac == (0,0) && (pairs.all fun q =>
      down p (up q vac) == (if p = q then vac else (0,0)))) = true := by
  decide +kernel

/-- A signed five-column pairing computed from the actual operators.
Laplace expansion uses the surviving row and column indices. -/
def minor : List Pair → List Pair → (Pair → Pair → Int) → Int
  | [], _, _ => 1
  | i::is, js, a =>
      (js.zipIdx.map fun (j,k) =>
        if a i j = 0 then 0
        else parity k * a i j * minor is (js.eraseIdx k) a).sum
def signVectors : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [1,-1].flatMap fun s => (signVectors n).map (s :: ·)
def orientedDet (s : List Int) :=
  minor p4 p4 (fun p q => (down p (up q vac)).1 * s[p4.idxOf q]?.getD 0)
theorem orientations : (signVectors 5).length = 32 ∧ orientedDet [1,1,1,1,1] = 1 ∧
    ((signVectors 5).all fun s => orientedDet s == s.foldl (· * ·) 1 &&
      (orientedDet s).natAbs == 1) = true := by decide +kernel

section String
variable {R : Type} [Lean.Grind.CommRing R]
/-- On an ordered high-low string the two off-diagonal entries
are ε. The coroot normalization is ε² = 1. -/
def upper (e t : R) (x : R × R) := (x.1 + t * e * x.2, x.2)
def lower (e t : R) (x : R × R) := (x.1, x.2 + t * e * x.1)
def weyl (e t u : R) (x : R × R) :=
  upper e t (lower e (-u) (upper e t x))
theorem weylString (e t u : R) (he : e*e = 1) (hu : t*u = 1) :
    weyl e t u (1,0) = (0,-u*e) := by
  simp only [weyl,upper,lower,Prod.mk.injEq]
  grind
theorem adjusted (e : R) (h : e*e = 1) : weyl e (-e) (-e) (1,0) = (0,1) := by
  rw [weylString e (-e) (-e) h (by grind)]
  grind

/-- Coordinates (central, v, homogeneous) of a column acted on by
the upper block unitriangular model with blocks 1,5,1. -/
abbrev Five (K : Type) := K × K × K × K × K
def dot (u v : Five R) :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 +
  u.2.2.2.1*v.2.2.2.1 + u.2.2.2.2*v.2.2.2.2
def addMul (x v : Five R) (s : R) : Five R :=
  (x.1+v.1*s,x.2.1+v.2.1*s,x.2.2.1+v.2.2.1*s,
   x.2.2.2.1+v.2.2.2.1*s,x.2.2.2.2+v.2.2.2.2*s)
def aAct (u : Five R) (s : R) (x : R × Five R × R) :=
  (x.1+s*dot u x.2.1,x.2.1,x.2.2)
def cAct (v : Five R) (s : R) (x : R × Five R × R) :=
  (x.1,addMul x.2.1 v (s*x.2.2), x.2.2)
theorem heisCommutator (u v : Five R) (x : R × Five R × R) :
    aAct u 1 (aAct u (-1) x) = x ∧ cAct v 1 (cAct v (-1) x) = x ∧
    aAct u 1 (cAct v 1 (aAct u (-1) (cAct v (-1) x))) =
      (x.1 + dot u v * x.2.2, x.2.1, x.2.2) := by
  rcases x with ⟨a,⟨b,c,d,e,f⟩,g⟩
  simp only [aAct,cAct,dot,addMul,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
end String

/-! In the odd model β is w₁∧w₂∧w₃, and Aᵢ replaces wᵢ by vᵢ. -/
def replaceW (i : Nat) (b : Blade) := eps i (iota (3+i) b)
def bet : Blade := (1,56)
def B (m : Nat) := (bits m).foldr replaceW bet
def oddBasis := blades.filter fun b => (bits b.2).length % 2 == 1
def topPair (a b : Blade) : Int :=
  if a.2 + b.2 != 63 || a.1 == 0 || b.1 == 0 then 0 else
  let k := (bits a.2).length
  let c := (bits a.2).foldr eps b
  if c.2 = 63 then -(parity (k*(k-1)/2)) * a.1 * c.1 else 0

theorem oddWeightCounts :
    ([1,3,5].map fun k => (oddBasis.filter fun b => (bits b.2).length == k).length)
    = [6,20,6] := by decide +kernel

theorem replacementsCommute :
    ((List.range 3).all fun i => (List.range 3).all fun j => blades.all fun b =>
       replaceW i (replaceW j b) == replaceW j (replaceW i b) &&
       replaceW i (replaceW i b) == (0,0)) = true := by decide +kernel

/-- Top pairing with reversed first argument, normalized at (β,B₁₂₃).
The overall minus sign fixes [Y₂,Y₅] = −Y₆. -/
theorem BSigns :
    ((List.range 8).all fun i => (B i).1.natAbs == 1 && (List.range 8).all fun j =>
     topPair (B i) (B j) ==
        (if j = 7-i then parity ((bits i).length + 1) else 0)) = true := by
  decide +kernel

theorem oddDuality :
    (oddBasis.all fun a => oddBasis.all fun b =>
      topPair a b == -topPair b a &&
      (topPair a b).natAbs == (if b.2 = 63-a.2 then 1 else 0) &&
      (List.range 3).all fun i =>
        topPair (replaceW i a) b == -topPair a (replaceW i b)) = true := by
  decide +kernel

/-! Graph chart. A polynomial is an additive list of integral monomials
with commuting indeterminates. Variable 0 is t. Variable 1 + 6i + j
is the (i,j) entry of Z = J_W X for i < j. J_W is [0,I;-I,0],
in the unpermuted order. All comparisons retain multiplicities. -/
abbrev Mono := Int × List Nat
abbrev Poly := List Mono
abbrev Form := List (Blade × List Nat)
def label (p : Pair) := 1+6*p.1+p.2
def symPairs : List Pair := (List.range 3).map (fun i => (i,i+3))
def oneForm : Form := [(vac,[])]
def insertLabel (i : Nat) : List Nat → List Nat
  | [] => [i]
  | x :: xs => if i ≤ x then i::x::xs else x::insertLabel i xs
def orderVars (l : List Nat) := l.foldr insertLabel []
def act (op' : Blade → Blade) (s : Int) (a : List Nat) (F : Form) : Form :=
  F.filterMap fun (b,z) =>
    let c := scale s (op' b)
    if c.1 = 0 then none else some (c, orderVars (a ++ z))

/-- Individual summands of exterior multiplication by −Z and of
−t Σ ιᵢ ιᵢ₊₃. The latter is the action for x_α(−t). -/
def wedgeTerm (p : Pair) := act (up p) (-1) [label p]
def contractTerm (p : Pair) := act (fun b => iota p.1 (iota p.2 b)) (-1) [0]
def expAct (ops : List Pair) (f : Pair → Form → Form) (F : Form) : Form :=
  ops.foldr (fun p x => x ++ f p x) F
def graph := expAct pairs wedgeTerm oneForm
def transformed := expAct symPairs contractTerm graph

/-- No division. Compare every ordered power, up through the first
vanishing power, to k! copies of the product's k-th layer.
For the second exponential use the t-degree. -/
def kth (ops : List Pair) (f : Pair → Form → Form) (F : Form) : Nat → Form
  | 0 => F
  | k+1 => ops.flatMap fun p => f p (kth ops f F k)
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k
def dividedTest (ops : List Pair) (f : Pair → Form → Form)
    (F : Form) (deg : List Nat → Nat) (k : Nat) : Bool :=
  let part := (expAct ops f F).filter fun b => deg b.2 == k
  (kth ops f F k).isPerm (List.replicate (fact k) part).flatten

theorem dividedPowers :
    ((List.range 5).all fun k =>
      dividedTest pairs wedgeTerm oneForm List.length k &&
      dividedTest symPairs contractTerm graph (List.count 0) k) = true ∧
    kth pairs wedgeTerm oneForm 4 = [] ∧ kth symPairs contractTerm graph 4 = [] ∧
    (graph.all (fun b => b.2.length ≤ 3)) = true ∧
    (transformed.all (fun b => b.2.count 0 ≤ 3)) = true := by
  decide +kernel


/-! The eight B-subsets in the odd polarization. -/
def aOps : List Pair := symPairs
def aTerm (p : Pair) := act (fun b => eps p.1 (iota p.2 b)) 1 [0]
def leading : Form := [(bet,[])]
def bExpansion : Form := (List.range 8).map fun m =>
  (B m,List.replicate (bits m).length 0)
theorem oddAd :
    (expAct aOps aTerm leading).Perm bExpansion ∧
    ((List.range 5).all fun k => dividedTest aOps aTerm leading List.length k) = true ∧
    kth aOps aTerm leading 4 = [] := by
  constructor
  · apply List.isPerm_iff.mp
    decide +kernel
  · decide +kernel

theorem rhoTransition : (down (3,4) bet).1.natAbs = 1 ∧
    up (3,4) (down (3,4) bet) = bet := by decide +kernel

/-- A top pairing row has at most one nonzero column. -/
def dualBlade (a : Blade) : Blade :=
  let m := 63-a.2
  scale (topPair a (1,m)) (1,m)

/-- On the unsigned coordinate basis up and down are transpose matrices.
Check their partial signed permutations in both directions. -/
theorem transposeBlades :
    (pairs.all fun p => oddBasis.all fun a =>
      ((up p a).1 == 0 || down p (up p a) == a) &&
      ((down p a).1 == 0 || up p (down p a) == a)) = true := by
  decide +kernel

/-- Transport each top pairing row rather than iterating over zero
columns. Under transposition the creation operator becomes deletion. -/
theorem oddInvariance :
    (oddBasis.all fun a => pairs.all fun p =>
      dualBlade (up p a) == scale (-1) (down p (dualBlade a)) &&
      dualBlade (down p a) == scale (-1) (up p (dualBlade a))) = true := by
  decide +kernel

/-- λ_{X eᵢ} has components Zᵢⱼ. -/
def lambdaGraph (i : Nat) : Form :=
  pairs.flatMap fun p =>
    if p.1 = i then act (eps p.2) 1 [label p] graph
    else if p.2 = i then act (eps p.1) (-1) [label p] graph else []
def zeroSum (x : Form) : Bool :=
  let pos := (x.filter (fun z => z.1.1 == 1)).map (fun z => (z.1.2,z.2))
  let neg := (x.filter (fun z => z.1.1 == -1)).map (fun z => (z.1.2,z.2))
  pos.length + neg.length == x.length && pos.isPerm neg
theorem graphKernel :
    (six.all fun i => zeroSum (act (iota i) 1 [] graph ++ lambdaGraph i)) = true := by
  decide +kernel

/-- The actual scalar projection, with the chosen initial value −1. -/
def momentPoly : Poly :=
  transformed.filterMap fun ((s,m),z) => if m = 0 then some (-s,z) else none

/-- Independent Pfaffian by first-row recursion. The upper triangle is
J_W - tZ if vary = true and J_W otherwise. -/
def entry (vary : Bool) (i j : Nat) : Poly :=
  (if j = i+3 then [(1,[])] else []) ++
  (if vary then [(-1,[0,label (i,j)])] else [])
def pf (vary : Bool) : Nat → List Nat → Poly
  | 0, [] => [(1,[])]
  | k+1, i::is => is.zipIdx.flatMap fun (j,n) =>
      (entry vary i j).flatMap fun (a,x) =>
        (pf vary k (is.eraseIdx n)).map fun (b,y) =>
          (parity n * a * b,orderVars (x ++ y))
  | _, _ => []
theorem pfJ : pf false 3 six = [(-1,[])] := by decide +kernel

/-- In this ordering pf(J) = −1, hence −pf(J−tZ)/pf(J) = pf(J−tZ).
The matching is term by term, with all signs. -/
theorem momentMatching : momentPoly.Perm (pf true 3 six) := by
  apply List.isPerm_iff.mp
  decide +kernel
theorem momentCounts :
    (List.range 4).map (fun k => (momentPoly.filter fun b => b.2.count 0 == k).length)
      = [1,3,9,15] := by decide +kernel

variable {S : Type} [Lean.Grind.CommRing S]
local instance : IntCast S := Lean.Grind.Ring.intCast
def evalMono (z : Nat → S) (m : Mono) :=
  (Int.cast m.1 : S) * (m.2.foldr (fun i v => z i * v) 1)
def evalPoly (z : Nat → S) (P : Poly) := P.foldr (fun m x => evalMono z m + x) 0
theorem permEval (z : Nat → S) {P Q : Poly} (h : List.Perm P Q) :
    evalPoly z P = evalPoly z Q := by
  unfold evalPoly
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap => simp only [List.foldr_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh
theorem fourMoments (z : Nat → S) :
    evalPoly z momentPoly * evalPoly z (pf false 3 six) = -evalPoly z (pf true 3 six) := by
  rw [pfJ,permEval z momentMatching]
  simp only [evalPoly,evalMono,List.foldr_cons,List.foldr_nil]
  grind
end G2.Spin
