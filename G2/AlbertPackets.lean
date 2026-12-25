import G2.RootDivided
import G2.RootGroupRelations
import G2.Shared

/-! Group-level comparison on the 27 Albert translation directions:
three scalar diagonals and three eight-dimensional octonion entries.
The octonion exponential is independent of the lattice word. -/
namespace G2.Pin.AlbertPackets
open Lean.Grind G2.Pin G2.Pin.RootGroup
open G2.Spin (Pair)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

def qRoot (p : Pair) (k : Nat) : X := (radical (p.1,p.2,k)).getD 0 zero
def offRoots (p : Pair) : List X :=
  [qRoot p 0,qRoot p 1,albertOff p true true,albertOff p false true,
   qRoot p 2,albertOff p false false,albertOff p true false,qRoot p 3]
def diagRoot (i : Nat) : X := qRoot (i,i) 4
def octCoords {R : Type} (b : G2.Oct.O R) : List R :=
  [b.a,b.b,b.s₁,b.s₂,b.s₃,b.t₁,b.t₂,b.t₃]
def encodeRoot (x : X) (c : Int) (i : Nat) : Term :=
  mono (.root x.2) i 0 (c*x.1)
def encodeOct (p : Pair) (b : G2.Oct.O Int) (i : Nat) : Poly :=
  ((offRoots p).zip (octCoords b)).map fun (r,c) => encodeRoot r c i
def encodeDiag (i : Nat) : Poly := [encodeRoot (diagRoot i) 1 0]

def packet (l : Nat) : List X :=
  if l = 1 then (List.range 3).map G2.Pin.A
  else if l = 6 then [eTheta]
  else packetAt l
def packetWord (l : Nat) : List (X × Param) := (packet l).map (·,t)
def expected (l : Nat) (p : Pair) (b : G2.Oct.O Int) : Poly :=
  encodeOct p b 0 ++ encodeOct p (G2.Oct.Y l b) 1 ++ encodeOct p (G2.Oct.divTwo l b) 2
def compareEntry (l : Nat) (p : Pair) (b : G2.Oct.O Int) : Bool :=
  equalPoly (wordN (packetWord l) (encodeOct p b 0)) (expected l p b)
def compareDiag (l i : Nat) : Bool :=
  equalPoly (wordN (packetWord l) (encodeDiag i)) (encodeDiag i)

theorem packetSizes : G2.Oct.ys.map (fun l => (packet l).length) = [3,1,3,3,1,1] := by decide +kernel

theorem allColumns : (G2.Oct.ys.all fun l => G2.Albert.edges.all fun p =>
      G2.Oct.basis.all (compareEntry l p)) = true := by
  decide +kernel
theorem diagonalColumns : (G2.Oct.ys.all fun l => (List.range 3).all (compareDiag l)) = true := by
  decide +kernel
theorem packetRoots : (G2.Oct.ys.all fun l => (packet l).all fun r =>
      decide (dot r.2 r.2 = 2)) = true := by decide +kernel

section Scalar
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def rootValue (v : Slot → R) (x : X) : R := (Int.cast x.1 : R)*v (.root x.2)
def value (v : Slot → R) (p : Pair) (b : G2.Oct.O R) : R :=
  b.a*rootValue v (qRoot p 0) + b.b*rootValue v (qRoot p 1) +
  b.s₁*rootValue v (albertOff p true true) + b.s₂*rootValue v (albertOff p false true) +
  b.s₃*rootValue v (qRoot p 2) + b.t₁*rootValue v (albertOff p false false) +
  b.t₂*rootValue v (albertOff p true false) + b.t₃*rootValue v (qRoot p 3)

def castOct (b : G2.Oct.O Int) : G2.Oct.O R :=
  ⟨Int.cast b.a,Int.cast b.b,Int.cast b.s₁,Int.cast b.s₂,Int.cast b.s₃,
    Int.cast b.t₁,Int.cast b.t₂,Int.cast b.t₃⟩
def actOnFunctional (v : Slot → R) (l : Nat) (x : R) : Slot → R :=
  (packet l).foldl (fun f r => transposeAct r x f) v

theorem encodeEval (v : Slot → R) (x y : R) (p : Pair) (b : G2.Oct.O Int) (i : Nat) :
    eval v x y (encodeOct p b i) = x^i * value v p (castOct b) := by
  simp [encodeOct,offRoots,octCoords,encodeRoot,mono,eval,evalTerm,weight,
    rootValue,castOct,value,Semiring.pow_zero,Ring.intCast_mul,
    List.zip,List.zipWith]
  grind

theorem valueAdd (v : Slot → R) (p : Pair) (b c : G2.Oct.O R) :
    value v p (G2.Oct.add b c) = value v p b + value v p c := by
  unfold value G2.Oct.add
  grind
theorem valueScale (v : Slot → R) (p : Pair) (a : R) (b : G2.Oct.O R) :
    value v p (G2.Oct.sc a b) = a*value v p b := by
  unfold value G2.Oct.sc
  grind

theorem castY (l : Nat) (b : G2.Oct.O Int) :
    (castOct (G2.Oct.Y l b) : G2.Oct.O R) = G2.Oct.Y l (castOct b) ∧
    (castOct (G2.Oct.divTwo l b) : G2.Oct.O R) = G2.Oct.divTwo l (castOct b) := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [G2.Oct.Y,G2.Oct.D,G2.Oct.D',G2.Oct.E,G2.Oct.sComp,G2.Oct.tComp,
    G2.Oct.divTwo,G2.Oct.swapST,G2.Oct.sc,G2.Oct.neg,G2.Oct.zO,G2.Oct.S₁,G2.Oct.T₂,G2.Oct.T₃,
    castOct,G2.Oct.O.mk.injEq,Ring.intCast_mul,Ring.intCast_neg,Ring.intCast_add]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem wordFold (v : Slot → R) (l : Nat) (x y : R) (P : Poly) :
    eval v x y (wordN (packetWord l) P) =
      eval (actOnFunctional v l x) x y P := by
  rw [wordNCorrect,wordFunctional]
  have h (W : List X) (v0 : Slot → R) :
    ((W.map (·,t)).foldl (fun f (r,z) => transposeAct r (param x y z) f) v0) =
      W.foldl (fun f r => transposeAct r x f) v0 := by
    induction W generalizing v0 with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.foldl_cons,unitT]
      apply ih
  unfold packetWord actOnFunctional
  rw [h]

theorem basisCompatibility (v : Slot → R) (x y : R) (l : Nat) (hl : l ∈ G2.Oct.ys)
    (p : Pair) (hp : p ∈ G2.Albert.edges) (b : G2.Oct.O Int) (hb : b ∈ G2.Oct.basis) :
    value (actOnFunctional v l x) p (castOct b) =
      value v p (G2.Oct.expY l x (castOct b)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allColumns l hl) p hp) b hb
  have e := sound v x y _ _ h
  change eval v x y (wordN (packetWord l) (encodeOct p b 0)) =
    eval v x y (expected l p b) at e
  rw [wordFold,encodeEval] at e
  unfold expected at e
  rw [evalAppend,evalAppend,encodeEval,encodeEval,encodeEval] at e
  rw [(castY (R:=R) l b).1,(castY (R:=R) l b).2] at e
  unfold G2.Oct.expY
  rw [valueAdd,valueAdd,valueScale,valueScale]
  simp only [Semiring.pow_zero,Semiring.pow_succ] at e
  grind

theorem valueExpand (v : Slot → R) (p : Pair) (b : G2.Oct.O R) :
    value v p b =
       b.a * value v p (castOct G2.Oct.e) + b.b * value v p (castOct G2.Oct.f) +
       b.s₁ * value v p (castOct G2.Oct.S₁) + b.s₂ * value v p (castOct G2.Oct.S₂) +
       b.s₃ * value v p (castOct G2.Oct.S₃) + b.t₁ * value v p (castOct G2.Oct.T₁) +
       b.t₂ * value v p (castOct G2.Oct.T₂) + b.t₃ * value v p (castOct G2.Oct.T₃) := by
  simp [value,castOct,G2.Oct.e,G2.Oct.f,G2.Oct.S₁,G2.Oct.S₂,G2.Oct.S₃,G2.Oct.T₁,G2.Oct.T₂,G2.Oct.T₃]
  grind

theorem exponentLinear (v : Slot → R) (p : Pair) (b : G2.Oct.O R) (x : R) (l : Nat) :
    value v p (G2.Oct.expY l x b) =
       b.a * value v p (G2.Oct.expY l x (castOct G2.Oct.e)) +
       b.b * value v p (G2.Oct.expY l x (castOct G2.Oct.f)) +
       b.s₁ * value v p (G2.Oct.expY l x (castOct G2.Oct.S₁)) +
       b.s₂ * value v p (G2.Oct.expY l x (castOct G2.Oct.S₂)) +
       b.s₃ * value v p (G2.Oct.expY l x (castOct G2.Oct.S₃)) +
       b.t₁ * value v p (G2.Oct.expY l x (castOct G2.Oct.T₁)) +
       b.t₂ * value v p (G2.Oct.expY l x (castOct G2.Oct.T₂)) +
       b.t₃ * value v p (G2.Oct.expY l x (castOct G2.Oct.T₃)) := by
  rcases l with _|_|_|_|_|_|_|l <;>
  simp [G2.Oct.expY,G2.Oct.Y,G2.Oct.D,G2.Oct.D',G2.Oct.E,G2.Oct.sComp,G2.Oct.tComp,
    G2.Oct.divTwo,G2.Oct.swapST,G2.Oct.sc,G2.Oct.add,G2.Oct.neg,G2.Oct.zO,
    G2.Oct.e,G2.Oct.f,G2.Oct.S₁,G2.Oct.S₂,G2.Oct.S₃,G2.Oct.T₁,G2.Oct.T₂,G2.Oct.T₃,
    castOct,value]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem fullEntryCompatibility (v : Slot → R) (x : R) (l : Nat) (hl : l ∈ G2.Oct.ys)
    (p : Pair) (hp : p ∈ G2.Albert.edges) (b : G2.Oct.O R) :
    value (actOnFunctional v l x) p b = value v p (G2.Oct.expY l x b) := by
  rw [valueExpand,exponentLinear]
  have h (a : G2.Oct.O Int) (ha : a ∈ G2.Oct.basis) := basisCompatibility v x 0 l hl p hp a ha
  rw [h G2.Oct.e (by decide),h G2.Oct.f (by decide),
      h G2.Oct.S₁ (by decide),h G2.Oct.S₂ (by decide),h G2.Oct.S₃ (by decide),
      h G2.Oct.T₁ (by decide),h G2.Oct.T₂ (by decide),h G2.Oct.T₃ (by decide)]
end Scalar
end G2.Pin.AlbertPackets
