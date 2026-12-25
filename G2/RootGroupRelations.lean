import G2.RootGroupData
import G2.RootGroupAction
import G2.RootGroupChecks
namespace G2.Pin.RootGroup
open G2.Pin
open Lean.Grind
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000

-- Evaluate the same tests using the proved literal root enumeration.
def crossTest (p q : X × X) (s : Slot) : Bool :=
  if p.1 = q.1 then true else commuteTest p.1 q.2 s
theorem offDiagonal : ((A.zip C).all fun p => (A.zip C).all fun q =>
    slots.all (crossTest p q)) = true := by
  rcases literalData with ⟨_,ha,hc,_,_,_,hs⟩
  rw [ha,hc,hs]
  decide +kernel

-- The root representatives n_r(-epsilon), with epsilon=1,-1 respectively.
def firstW : List (X × Param) := [(rootOne,cn (-1)),(opp rootOne,cn 1),(rootOne,cn (-1))]
def secondW : List (X × Param) := [(rootTwo,cn 1),(opp rootTwo,cn (-1)),(rootTwo,cn 1)]
def wA := secondW ++ firstW
def wordN (w : List (X × Param)) (P : Poly) : Poly :=
  w.foldr (fun (r,z) q => collect (rootOp r z q)) P
theorem wordNCorrect {R : Type} [CommRing R] (v : Slot → R) (x y : R)
    (w : List (X × Param)) (P : Poly) :
    eval v x y (wordN w P) = eval v x y (word w P) := by
  induction w generalizing v with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨r,z⟩
    change eval v x y (collect (rootOp r z (wordN ws P))) =
      eval v x y (rootOp r z (word ws P))
    rw [evalCollect,evalRootOp,evalRootOp,ih]

def weylTest (w : List (X × Param)) (a b : X) (s : Slot) : Bool :=
  equalPoly (wordN (w++[(a,t)]) (atom s)) (wordN ([(b,t)]++w) (atom s))
def r1Lit : X := (1,⟨0,0,1,1,0,0,0⟩)
def r2Lit : X := (-1,⟨0,0,0,-1,-1,0,-1⟩)
def deltaLit : X := (1,⟨0,0,1,1,0,1,0⟩)
def kappaLit : X := (1,⟨0,0,0,0,0,1,0⟩)
def n (r : X) (s : Int) : List (X × Param) := [(r,cn s),(opp r,cn (-s)),(r,cn s)]
theorem weylLiteral : rootOne = r1Lit ∧ rootTwo = r2Lit ∧ delta33 = deltaLit ∧
    kappa = kappaLit := by decide +kernel

theorem weylWord : (slots.all (weylTest wA delta33 eBeta)) = true := by
  rcases literalData with ⟨_,_,_,_,_,hb,hs⟩
  rcases weylLiteral with ⟨h1,h2,hd,hk⟩
  unfold wA firstW secondW
  rw [hs,hb,h1,h2,hd]
  decide +kernel

section Action
variable {R : Type} [CommRing R]
/-- Exact paired root exchange on every adjoint coordinate, over every
commutative ring. The central parameter is the product of the two variables. -/
theorem pairedExchange (v : Slot → R) (x y : R) (a b : X) (h : (a,b) ∈ A.zip C)
    (s : Slot) (hs : s ∈ slots) :
    transposeAct b y (transposeAct a x v) s =
    transposeAct a x (transposeAct b y (transposeAct eBeta (x*y) v)) s := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp exchangeDiagonal (a,b) h) s hs
  have e := sound v x y _ _ hh
  unfold exchangeTest at hh
  change eval v x y (word [(a,t),(b,u)] (atom s)) =
    eval v x y (word [(eBeta,tu),(b,u),(a,t)] (atom s)) at e
  rw [evalWord,evalWord] at e
  simpa [List.foldl,unitT,unitU,productTU] using e


theorem offPairCommutes (v : Slot → R) (x y : R) (p q : X × X)
    (hp : p ∈ A.zip C) (hq : q ∈ A.zip C) (hd : p.1 ≠ q.1)
    (s : Slot) (hs : s ∈ slots) :
    transposeAct q.2 y (transposeAct p.1 x v) s =
      transposeAct p.1 x (transposeAct q.2 y v) s := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp offDiagonal p hp) q hq) s hs
  simp only [crossTest,if_neg hd] at h
  have e := sound v x y _ _ h
  change eval v x y (word [(p.1,t),(q.2,u)] (atom s)) =
    eval v x y (word [(q.2,u),(p.1,t)] (atom s)) at e
  rw [evalWord,evalWord] at e
  simpa [List.foldl,unitT,unitU] using e

theorem weylIntertwines (v : Slot → R) (x y : R) (s : Slot) (hs : s ∈ slots) :
    eval v x y (word (wA++[(delta33,t)]) (atom s)) =
      eval v x y (word ([(eBeta,t)]++wA) (atom s)) := by
  have h := List.all_eq_true.mp weylWord s hs
  have e := sound v x y _ _ h
  change eval v x y (wordN (wA++[(delta33,t)]) (atom s)) =
    eval v x y (wordN ([(eBeta,t)]++wA) (atom s)) at e
  simpa only [wordNCorrect] using e
end Action
end G2.Pin.RootGroup
