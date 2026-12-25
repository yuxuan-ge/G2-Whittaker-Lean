import G2.RootGroup

namespace G2.Pin.RootGroup
open G2.Pin
open Lean.Grind
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

section Action
variable {R : Type} [CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def lin (v : Slot → R) (F : List (Slot × Int)) : R :=
  F.foldr (fun (s,c) a => (Int.cast c : R)*v s + a) 0

def param (x y : R) (z : Param) : R :=
  (Int.cast z.2.2 : R)*x^z.1*y^z.2.1

-- The transpose action on arbitrary coordinate functionals.
def transposeAct (r : X) (a : R) (v : Slot → R) (s : Slot) : R :=
  v s + a*lin v (first r s) + a*a*lin v (second r s)

def shift (i j : Nat) (c : Int) (F : List (Slot × Int)) : Poly :=
  F.map fun (s,k) => mono s i j (c*k)

theorem evalShift (v : Slot → R) (x y : R) (i j : Nat) (c : Int)
    (F : List (Slot × Int)) :
    eval v x y (shift i j c F) =
      (Int.cast c : R)*x^i*y^j*lin v F := by
  induction F with
  | nil =>
    simp [eval,shift,lin]
    grind
  | cons w ws ih =>
    rcases w with ⟨s,k⟩
    change evalTerm v x y (mono s i j (c*k)) + eval v x y (shift i j c ws) =
      _ * _ * _ * ((Int.cast k : R)*v s + lin v ws)
    rw [ih]
    simp only [evalTerm,mono,weight,Ring.intCast_mul]
    grind

theorem evalExpand (v : Slot → R) (x y : R) (r : X) (z : Param) (m : Term) :
    eval v x y (expandTerm r z m) =
      evalTerm (transposeAct r (param x y z) v) x y m := by
  rcases m with ⟨⟨s,i,j⟩,c⟩
  rcases z with ⟨a,b,d⟩
  change eval v x y ([mono s i j c] ++ shift (i+a) (j+b) (c*d) (first r s) ++
    shift (i+2*a) (j+2*b) (c*d*d) (second r s)) = _
  rw [evalAppend,evalAppend,evalShift,evalShift]
  simp only [eval,List.foldr_cons,List.foldr_nil,evalTerm,mono,weight,transposeAct,param,
    Ring.intCast_mul,Semiring.pow_add]
  have ha : 2*a = a+a := by omega
  have hb : 2*b = b+b := by omega
  rw [ha,hb,Semiring.pow_add,Semiring.pow_add]
  grind

theorem evalRootOp (v : Slot → R) (x y : R) (r : X) (z : Param) (P : Poly) :
    eval v x y (rootOp r z P) =
      eval (transposeAct r (param x y z) v) x y P := by
  induction P with
  | nil => rfl
  | cons m ms ih =>
    change eval v x y (expandTerm r z m ++ rootOp r z ms) = _
    rw [evalAppend,evalExpand,ih]
    rfl

theorem wordFunctional (v : Slot → R) (x y : R) (w : List (X × Param)) (P : Poly) :
    eval v x y (word w P) =
      eval (w.foldl (fun f (r,z) => transposeAct r (param x y z) f) v) x y P := by
  induction w generalizing v with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨r,z⟩
    change eval v x y (rootOp r z (word as P)) = _
    rw [evalRootOp,ih]
    rfl

theorem evalAtom (v : Slot → R) (x y : R) (s : Slot) :
    eval v x y (atom s) = v s := by
  simp [eval,evalTerm,atom,weight,Semiring.pow_zero]
  grind

theorem evalWord (v : Slot → R) (x y : R) (w : List (X × Param)) (s : Slot) :
    eval v x y (word w (atom s)) =
      (w.foldl (fun f (r,z) => transposeAct r (param x y z) f) v) s := by
  rw [wordFunctional,evalAtom]

theorem unitT (x y : R) : param x y t = x := by
  simp [param,t,Semiring.pow_zero,Semiring.pow_succ]; grind
theorem unitU (x y : R) : param x y u = y := by
  simp [param,u,Semiring.pow_zero,Semiring.pow_succ]; grind
theorem productTU (x y : R) : param x y tu = x*y := by
  simp [param,tu,Semiring.pow_zero,Semiring.pow_succ]; grind

end Action
end G2.Pin.RootGroup
