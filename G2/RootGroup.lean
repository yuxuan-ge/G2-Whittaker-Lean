import G2.Exchange
import G2.RootClosure

/-! Integral adjoint root-group words in the pinned E7 lattice.
The Cartan and root slots carry a polynomial in two independent variables.
All checks are coefficient identities, not evaluations at sample points. -/
namespace G2.Pin.RootGroup
open G2.Pin
open G2.Spin (pairs p4)
open Lean.Grind
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

inductive Slot where
  | root (r : L)
  | cartan (i : Nat)
  deriving DecidableEq, BEq, Repr

def slots : List Slot := deck.map Slot.root ++ (List.range 7).map Slot.cartan
def coords (r : L) : List Int := [r.a,r.b,r.c,r.d,r.e,r.f,r.g]
def simpleAt (i : Nat) : L := basis7[i]?.getD 0

abbrev Key := Slot × Nat × Nat
abbrev Term := Key × Int
abbrev Poly := List Term
def atom (s : Slot) : Poly := [((s,0,0),1)]
def mono (s : Slot) (i j : Nat) (c : Int) : Term := ((s,i,j),c)

-- Coefficients of the first and second divided adjoint powers.
def first (r : X) : Slot → List (Slot × Int)
  | .cartan i => [(.root r.2, -r.1 * dot (simpleAt i) r.2)]
  | .root s =>
    if s = -r.2 then
      ((coords r.2).zipIdx).map fun (c,i) => (.cartan i,-r.1*c)
    else if dot r.2 s = -1 then
      [(.root (r.2+s),r.1*eps r.2 s)]
    else []

def second (r : X) : Slot → List (Slot × Int)
  | .cartan _ => []
  | .root s => if s = -r.2 then [(.root r.2,r.1*r.1)] else []

abbrev Param := Nat × Nat × Int
def t : Param := (1,0,1)
def u : Param := (0,1,1)
def tu : Param := (1,1,1)
def cn (a : Int) : Param := (0,0,a)
def minus (a : Param) : Param := (a.1,a.2.1,-a.2.2)

def expandTerm (r : X) (z : Param) (m : Term) : Poly :=
  let ((s,i,j),c) := m
  let (a,b,d) := z
  m :: (first r s).map (fun (v,k) => mono v (i+a) (j+b) (c*d*k)) ++
       (second r s).map (fun (v,k) => mono v (i+2*a) (j+2*b) (c*d*d*k))
def rootOp (r : X) (z : Param) (P : Poly) : Poly := P.flatMap (expandTerm r z)
def word (w : List (X × Param)) (P : Poly) : Poly :=
  w.foldr (fun (r,z) v => rootOp r z v) P

def insert (m : Term) : Poly → Poly
  | [] => if m.2 = 0 then [] else [m]
  | n :: ns =>
    if m.1 = n.1 then
      if m.2+n.2 = 0 then ns else (n.1,m.2+n.2)::ns
    else n :: insert m ns
def collect (P : Poly) : Poly := P.foldr insert []
def difference (P Q : Poly) : Poly := P ++ Q.map (fun q => (q.1,-q.2))
def equalPoly (P Q : Poly) : Bool := (collect (difference P Q)).isEmpty

section Evaluation
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast
def weight (v : Slot → R) (x y : R) (k : Key) : R :=
  v k.1 * x^k.2.1 * y^k.2.2
def evalTerm (v : Slot → R) (x y : R) (m : Term) : R :=
  (Int.cast m.2 : R) * weight v x y m.1
def eval (v : Slot → R) (x y : R) (P : Poly) : R :=
  P.foldr (fun m s => evalTerm v x y m+s) 0

theorem evalInsert (v : Slot → R) (x y : R) (m : Term) (P : Poly) :
    eval v x y (insert m P) = evalTerm v x y m + eval v x y P := by
  induction P with
  | nil =>
    simp only [insert,eval,List.foldr_nil]
    split
    · rename_i h
      simp [evalTerm,h]; grind
    · simp
  | cons n ns ih =>
    simp only [insert]
    split
    · rename_i h
      split
      · rename_i hc
        have hv : (Int.cast (m.2+n.2) : R) = 0 := by rw [hc]; grind
        simp only [eval,List.foldr_cons,evalTerm,h] at *
        grind
      · simp only [eval,List.foldr_cons,evalTerm,h]
        grind
    · simp only [eval,List.foldr_cons] at *
      rw [show List.foldr (fun m s => evalTerm v x y m+s) 0 (insert m ns) =
        evalTerm v x y m + List.foldr (fun m s => evalTerm v x y m+s) 0 ns from ih]
      grind

theorem evalCollect (v : Slot → R) (x y : R) (P : Poly) :
    eval v x y (collect P) = eval v x y P := by
  induction P with
  | nil => rfl
  | cons m ns ih =>
    change eval v x y (insert m (collect ns)) = evalTerm v x y m + eval v x y ns
    rw [evalInsert,ih]

theorem evalAppend (v : Slot → R) (x y : R) (P Q : Poly) :
    eval v x y (P++Q) = eval v x y P + eval v x y Q := by
  induction P with
  | nil => simp [eval]; grind
  | cons m ns ih =>
    change evalTerm v x y m + eval v x y (ns++Q) =
      (evalTerm v x y m + eval v x y ns) + eval v x y Q
    rw [ih]; grind

theorem evalNeg (v : Slot → R) (x y : R) (P : Poly) :
    eval v x y (P.map (fun q => (q.1,-q.2))) = -eval v x y P := by
  induction P with
  | nil => simp [eval]; grind
  | cons m ns ih =>
    change evalTerm v x y (m.1,-m.2) + eval v x y (ns.map (fun q => (q.1,-q.2))) =
      -(evalTerm v x y m + eval v x y ns)
    rw [ih]
    simp only [evalTerm]
    grind

theorem sound (v : Slot → R) (x y : R) (P Q : Poly) (h : equalPoly P Q = true) :
    eval v x y P = eval v x y Q := by
  have hc : collect (difference P Q) = [] := by simpa [equalPoly,List.isEmpty_iff] using h
  have e := evalCollect v x y (difference P Q)
  rw [hc] at e
  change 0 = _ at e
  unfold difference at e
  rw [evalAppend,evalNeg] at e
  grind
end Evaluation

def inverseTest (r : X) (s : Slot) : Bool :=
  equalPoly (word [(r,t),(r,minus t)] (atom s)) (atom s)
def commuteTest (a b : X) (s : Slot) : Bool :=
  equalPoly (word [(a,t),(b,u)] (atom s)) (word [(b,u),(a,t)] (atom s))
def exchangeTest (a b : X) (s : Slot) : Bool :=
  equalPoly (word [(a,t),(b,u)] (atom s))
    (word [(eBeta,tu),(b,u),(a,t)] (atom s))
def A := p4.map (opp ∘ U)
def C := p4.map G
def I := eTheta :: (pairs.filter fun p => !p4.contains p).map G


theorem slotCount : slots.length = 133 := by decide +kernel
theorem rootCounts : A.length = 5 ∧ C.length = 5 ∧ I.length = 11 := by decide +kernel

-- First justify the integral second-power formula independently.
def firstAction (r : X) (P : Poly) : Poly :=
  P.flatMap fun ((s,i,j),c) => (first r s).map fun (v,k) => mono v i j (c*k)
def secondAction (r : X) (P : Poly) : Poly :=
  P.flatMap fun ((s,i,j),c) => (second r s).map fun (v,k) => mono v i j (c*k)
def scalePoly (k : Int) (P : Poly) : Poly := P.map fun (m,c) => (m,k*c)
def powersTest (r : X) (s : Slot) : Bool :=
  let a := atom s
  equalPoly (firstAction r (firstAction r a)) (scalePoly 2 (secondAction r a)) &&
    equalPoly (firstAction r (secondAction r a)) []
def active := A ++ C ++ I ++ [eBeta,rootOne,opp rootOne,rootTwo,opp rootTwo]
end G2.Pin.RootGroup
