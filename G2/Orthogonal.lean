import G2.Dictionary
import G2.AlbertOrth

/-! A2. Compare brackets computed by the action on both slots of a
hyperbolic bivector with the independent lattice cocycle. -/
namespace G2.Pin
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

/-- Projection of u∧v to the root spaces. Equal indices are diagonal
or zero. A negative pair in ascending order has the reverse sign. -/
def hyper (a b : Hyper.Dir) : X :=
  let i := a.2
  let j := b.2
  if i = j then zero
  else if a.1 != b.1 then (if a.1 then times (-1) (dif j i) else dif i j)
  else if a.1 then
    (if i < j then times (-1) (opp (biv (i,j))) else opp (biv (j,i)))
  else (if i < j then biv (i,j) else times (-1) (biv (j,i)))
def tag (x : Hyper.Gen) := hyper x.1 x.2

/-- Off-Cartan part of x·(u∧v)=(xu)∧v+u∧(xv).
At most one root slot can be nonzero. Test this too. -/
def commutes (x y : Hyper.Gen) : Bool :=
  let a := Hyper.act x y.1
  let b := Hyper.act x y.2
  let z := act (tag x) (tag y)
  let u := times a.1 (hyper a.2 y.2)
  let v := times b.1 (hyper y.1 b.2)
  ((u == z && v == zero) || (v == z && u == zero)) &&
  (torus (tag x) (tag y) == if Hyper.opp x = y then (tag x).2 else 0)

theorem hyperDictionary :
    Hyper.roots.map tag = orth ∧
    (Hyper.roots.all fun x => tag (Hyper.opp x) == opp (tag x) &&
      Hyper.dirs.all fun j =>
        Roots.dot4 (geom (tag x).2)
          (Roots.sc (if j.1 then -1 else 1) (rF j.2)) == 4 * Hyper.cor x j) = true := by
  decide +kernel

theorem orthogonalBrackets : (Hyper.roots.all fun x => Hyper.roots.all (commutes x)) = true := by
  decide +kernel

/-- Action on an arbitrary linear combination of the 32 columns, for
any elementary generator and any observable on a signed root slot.
The intended observable reads one signed coordinate after base change. -/
def columns {R : Type} [Lean.Grind.CommRing R] (v : Nat → R)
    (obs : X → R) (op : Spin.Blade → X) :=
  (Spin.oddBasis.map fun b => v b.2 * obs (op b)).foldr (· + ·) 0

theorem operatorColumns {R : Type} [Lean.Grind.CommRing R] (v : Nat → R)
    (obs : X → R) (x : Hyper.Gen) (hx : x ∈ Hyper.roots) :
    columns v obs (fun b => act (tag x) (image b)) =
    columns v obs (fun b => image (Hyper.represent x b)) := by
  have hb : (Hyper.roots.all fun g => Spin.oddBasis.all fun b =>
      decide (act (tag g) (image b) = image (Hyper.represent g b))) = true := by
    decide +kernel
  unfold columns
  refine congrArg (fun xs : List R => xs.foldr (· + ·) 0) (List.map_congr_left ?_)
  intro b h
  exact congrArg (fun t => v b.2 * obs t) (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb x hx) b h))
end G2.Pin
