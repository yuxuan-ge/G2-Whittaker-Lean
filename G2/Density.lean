import Std

/-!
Calculations for Lemmas 12.3 and 12.4.  Every two-by-two block is row major,
and the three blocks are paired by the *anti-diagonal* matrix with J₂ blocks.
Polynomial identities are over an arbitrary commutative ring. The determinant
of the integral differential is computed separately in primitive coordinates.
-/
namespace G2.Density
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
structure M (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

structure B (R : Type) where
  aa : M R
  ab : M R
  ac : M R
  ba : M R
  bb : M R
  bc : M R
  ca : M R
  cb : M R
  cc : M R
  deriving DecidableEq

variable {R : Type} [Lean.Grind.CommRing R]

def sc (x : R) : M R := ⟨x,0,0,x⟩
def tr (A : M R) := A.a + A.d
def adj (A : M R) : M R := ⟨A.d, -A.b, -A.c, A.a⟩
def tp (A : M R) : M R := ⟨A.a, A.c, A.b, A.d⟩
def det (A : M R) := A.a*A.d - A.b*A.c
def neg (A : M R) : M R := ⟨-A.a,-A.b,-A.c,-A.d⟩
def sm (x : R) (A : M R) : M R := ⟨x*A.a,x*A.b,x*A.c,x*A.d⟩
def add (A Q : M R) : M R := ⟨A.a+Q.a,A.b+Q.b,A.c+Q.c,A.d+Q.d⟩
def sub (A Q : M R) := add A (neg Q)
def mul (A Q : M R) : M R :=
  ⟨A.a*Q.a + A.b*Q.c, A.a*Q.b + A.b*Q.d, A.c*Q.a + A.d*Q.c, A.c*Q.b + A.d*Q.d⟩
def dot (x y z u v w : M R) := add (add (mul x u) (mul y v)) (mul z w)
def mm (X Y : B R) : B R :=
  ⟨dot X.aa X.ab X.ac Y.aa Y.ba Y.ca,
   dot X.aa X.ab X.ac Y.ab Y.bb Y.cb,
   dot X.aa X.ab X.ac Y.ac Y.bc Y.cc,
   dot X.ba X.bb X.bc Y.aa Y.ba Y.ca,
   dot X.ba X.bb X.bc Y.ab Y.bb Y.cb,
   dot X.ba X.bb X.bc Y.ac Y.bc Y.cc,
   dot X.ca X.cb X.cc Y.aa Y.ba Y.ca,
   dot X.ca X.cb X.cc Y.ab Y.bb Y.cb,
   dot X.ca X.cb X.cc Y.ac Y.bc Y.cc⟩
def diff (X Y : B R) : B R :=
  ⟨sub X.aa Y.aa,
   sub X.ab Y.ab,
   sub X.ac Y.ac,
   sub X.ba Y.ba,
   sub X.bb Y.bb,
   sub X.bc Y.bc,
   sub X.ca Y.ca,
   sub X.cb Y.cb,
   sub X.cc Y.cc⟩
def trans (X : B R) : B R :=
  ⟨tp X.aa,
   tp X.ba,
   tp X.ca,
   tp X.ab,
   tp X.bb,
   tp X.cb,
   tp X.ac,
   tp X.bc,
   tp X.cc⟩
def plus (X Y : B R) : B R :=
  ⟨add X.aa Y.aa,
   add X.ab Y.ab,
   add X.ac Y.ac,
   add X.ba Y.ba,
   add X.bb Y.bb,
   add X.bc Y.bc,
   add X.ca Y.ca,
   add X.cb Y.cb,
   add X.cc Y.cc⟩
def tr6 (X : B R) := tr X.aa + tr X.bb + tr X.cc
def sym (A V : M R) (c : R) (D : M R) (e f : R) : B R :=
  ⟨A,V,sc c, D,sc e,adj V, sc f,adj D,adj A⟩
def x0 : B R := sym (sc 0) (sc 1) 0 (sc 0) 0 0
def J₂ : M R := ⟨0,1,-1,0⟩
def gram : B R := ⟨sc 0,sc 0,J₂, sc 0,J₂,sc 0, J₂,sc 0,sc 0⟩
def lie (a b c d e f : M R) : B R :=
  ⟨a,b,c, d,e,neg (adj b), f,neg (adj d),sub (sc (tr e)) (adj a)⟩
def bracket (X Y : B R) := diff (mm X Y) (mm Y X)
def tl (x y z : R) : M R := ⟨x,y,z,-x⟩

open Lean.Grind
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

theorem commutator (a b c d e : M R) (x y z : R) :
    bracket (lie a b c d e (tl x y z)) x0 =
      sym (neg d) (sub a e) (tr b) (neg (tl x y z)) (tr d) 0 := by
  simp [bracket,lie,x0,mm,dot,diff,sub,add,mul,neg,adj,sc,tr,sym,tl]
  all_goals repeat' apply And.intro
  all_goals grind

theorem trace_cancellation (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    (tr6 Z, tr6 (mm x0 Z), tr6 (mm (mm x0 x0) Z)) =
    (2 * (tr A + e), 2 * tr D, 2 * f) := by
  simp [tr6,mm,x0,dot,sym,mul,add,adj,sc,tr]
  all_goals repeat' apply And.intro
  all_goals grind

/-- Pfaffian expansion along the first row, in the original order
    1,2 | 3,4 | 5,6. Arguments of pf4 are ij,ik,il,jk,jl,kl. -/
def pf4 (u v w x y z : R) := u*z - v*y + w*x
def pf6 (K : B R) : R :=
  K.aa.b * pf4 K.bb.b K.bc.a K.bc.b K.bc.c K.bc.d K.cc.b
  - K.ab.a * pf4 K.ab.d K.ac.c K.ac.d K.bc.c K.bc.d K.cc.b
  + K.ab.b * pf4 K.ab.c K.ac.c K.ac.d K.bc.a K.bc.b K.cc.b
  - K.ac.a * pf4 K.ab.c K.ab.d K.ac.d K.bb.b K.bc.b K.bc.d
  + K.ac.b * pf4 K.ab.c K.ab.d K.ac.c K.bb.b K.bc.a K.bc.c

def perturb (A V : M R) (c : R) (D : M R) (e f ε : R) :=
  plus x0 (sym (sm ε A) (sm ε V) (ε*c) (sm ε D) (ε*e) (ε*f))
def pencil (T : R) (X : B R) :=
  mm gram (diff (sym (sc T) (sc 0) 0 (sc 0) T 0) X)

theorem pf_unit : pf6 (gram : B R) = -1 := by
  simp [pf6,pf4,gram,J₂,sc]
  all_goals grind

/-- Formal first variation. Specialize in R[T, ε]/(ε²) to extract the
    three coefficients simultaneously. No division by 2. -/
theorem pf_variation (A V : M R) (c : R) (D : M R) (e f ε T : R)
    (h : ε*ε = 0) :
    pf6 (pencil T (perturb A V c D e f ε)) =
    pf6 (gram : B R) * (T^3 - ε*((tr A+e)*T^2 + tr D*T + f)) := by
  rw [pf_unit]
  simp [pf6,pf4,pencil,perturb,gram,J₂,x0,sym,mm,dot,diff,plus,
    adj,sub,neg,mul,sm,sc,add,tr]
  grind

/- Integral coordinates, with row-major entries in each free 2 × 2 block. -/
abbrev Vec := List Int
def entries (A : M Int) : Vec := [A.a,A.b,A.c,A.d]
def indep (X : B Int) : Vec :=
  entries X.aa ++ entries X.ab ++ [X.ac.a] ++ entries X.ba ++ [X.bb.a,X.ca.a]
def upper (X : B Int) : Vec :=
  [X.aa.b] ++ entries X.ab ++ entries X.ac ++ [X.bb.b] ++ entries X.bc ++ [X.cc.b]
def coord (i j : Nat) : Int := if i == j then 1 else 0
def blk (i j : Nat) : M Int :=
  ⟨coord i j, coord i (j+1), coord i (j+2), coord i (j+3)⟩
def traceLift (s : R) : M R := ⟨s,0,0,0⟩
def zcol (i : Nat) : B Int :=
  sym (blk i 0) (blk i 4) (coord i 8) (blk i 9) (coord i 13) (coord i 14)
def gramColumns := (List.range 15).map fun i => upper (mm gram (zcol i))

/-- Lifts in the source are d, a−e′ (e′=0), b₁₁, the three
    trace-zero f′ entries, then e, (D₀)₁₁ and f. -/
def tangent (i : Nat) : B Int :=
  let L := lie (blk i 4) (traceLift (coord i 8)) (sc 0)
    (blk i 0) (sc 0) (tl (coord i 9) (coord i 10) (coord i 11))
  let Z := sym (sc 0) (sc 0) 0 (traceLift (coord i 13)) (coord i 12) (coord i 14)
  plus (bracket L x0) Z
def orbitColumns := (List.range 15).map fun i => indep (tangent i)

/-- Laplace expansion along the first vector, ignoring zero terms.
    Determinants are unchanged on transposing the list of columns. -/
def laplace : Nat → List Vec → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, v :: vs =>
    (v.zipIdx.map fun (x,i) =>
      if x == 0 then 0 else
        (if i % 2 == 0 then x else -x) * laplace n (vs.map (·.eraseIdx i))).sum

def unitColumn (v : Vec) := (v.map Int.natAbs).sum == 1

theorem gram_permutation :
    gramColumns.all unitColumn = true ∧ laplace 15 gramColumns = 1 := by decide +kernel
theorem tangent_unimodular : laplace 15 orbitColumns = 1 := by decide +kernel

def torus (x y z n : Int) : Vec := [x,n-z,y,n-y]
def torusInv (a d e f : Int) : Vec := [a,e,e+f-d,e+f]
def quotient (a d e f : Int) : Vec := [a-e,d-f,e-f,f]
def quotientInv (x y z s : Int) : Vec := [x+z+s,y+s,z+s,s]
def traceCoord (x y z s : Int) : Vec := entries (add (tl x y z) (traceLift s))
def traceInv (a b c d : Int) : Vec := [-d,b,c,a+d]
def onBasis (F : Int → Int → Int → Int → Vec) :=
  (List.range 4).map fun i => F (coord i 0) (coord i 1) (coord i 2) (coord i 3)
def rootSlots := (List.range 3).map fun i =>
  let K := mul J₂ (tl (coord i 0) (coord i 1) (coord i 2))
  [K.a, K.b, K.d]

theorem quotient_determinants :
    [torus,torusInv,quotient,quotientInv,traceCoord,traceInv].map
      (fun F => laplace 4 (onBasis F)) = [1,1,1,1,1,1] ∧
    laplace 3 rootSlots = 1 := by decide +kernel

/-- Both directions, retaining the last scalar coordinate until the quotient.
    Setting (a,d,e,f)=(s,s,s,s) leaves just s in that last position. -/
theorem torus_inverses (a d e f : Int) :
    torusInv a (f-e) d (f-d) = [a,d,e,f] ∧
    torus a e (e+f-d) (e+f) = [a,d,e,f] ∧
    quotientInv (a-e) (d-f) (e-f) f = [a,d,e,f] ∧
    quotient (a+e+f) (d+f) (e+f) f = [a,d,e,f] ∧
    quotient a a a a = [0,0,0,a] := by
  simp [torus,torusInv,quotient,quotientInv]
  all_goals grind

theorem trace_split (a b c d : Int) :
    traceCoord (-d) b c (a+d) = [a,b,c,d] ∧
    traceInv (a+d) b c (-a) = [a,b,c,d] := by
  simp [traceCoord,traceInv,traceLift,entries,tl,add]
  all_goals grind

theorem shear (a e : M R) :
    add (sub a e) e = a ∧ sub (add a e) e = a := by
  cases a
  simp [sub,neg,add]
  all_goals grind

theorem tangent_kernel (a b c d e : M R) (x y z : R) :
    bracket (lie a b c d e (tl x y z)) x0 =
       sym (sc 0) (sc 0) 0 (sc 0) 0 0 ↔
    d = sc 0 ∧ a = e ∧ tr b = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [commutator]
  cases a; cases d; cases e
  simp [sym,sc,tr,sub,add,neg,adj,tl]
  constructor
  · intro h
    repeat' apply And.intro
    all_goals grind
  · intro h
    repeat' apply And.intro
    all_goals grind

/-- The chosen coordinates land in the self-adjoint tangent space.
    The diagonal of JZ vanishes even without inverting 2. -/
theorem self_adjoint (A V : M R) (c : R) (D : M R) (e f : R) :
    let Z := sym A V c D e f
    let K := mm gram Z
    K = mm (trans Z) gram ∧
    (K.aa.a,K.aa.d,K.bb.a,K.bb.d,K.cc.a,K.cc.d) = (0,0,0,0,0,0) := by
  simp [sym,trans,tp,mm,dot,gram,J₂,adj,sc,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind

/-- Multiplier tr e and traceless top-right and bottom-left blocks. -/
theorem infinitesimal_similitude (a b d e : M R) (u v w x y z : R) :
    let L := lie a b (tl u v w) d e (tl x y z)
    plus (mm (trans L) gram) (mm gram L) =
      mm gram (sym (sc (tr e)) (sc 0) 0 (sc 0) (tr e) 0) := by
  simp [plus,lie,tl,tr,trans,tp,mm,dot,gram,J₂,adj,sc,mul,add,sub,neg,sym]
  all_goals repeat' apply And.intro
  all_goals grind

/-- The three coefficients from pf_variation, now restricted to the actual
    orbit-plus-transverse columns. -/
def coefficientMap (Z : B Int) : Vec := [-(tr Z.aa + Z.bb.a),-tr Z.ba,-Z.ca.a]
def dDcolumns := (List.range 15).map fun i => coefficientMap (tangent i)
theorem transverse :
    dDcolumns.take 12 = List.replicate 12 [0,0,0] ∧
    dDcolumns.drop 12 = [[-1,0,0],[0,-1,0],[0,0,-1]] ∧
    laplace 3 (dDcolumns.drop 12) = -1 := by decide +kernel
end G2.Density
