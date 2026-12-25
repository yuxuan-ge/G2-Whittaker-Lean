import G2.Cocycle
import G2.Roots

/-! A1. The raw lattice bracket and the generators in the specified base.
A root slot is an integral coefficient times the raw lattice symbol. -/
namespace G2.Pin
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
def unpack (l : List Int) : L := match l with
  | [a,b,c,d,e,f,g] => ⟨a,b,c,d,e,f,g⟩
  | _ => 0
def lat (v : Roots.V) := unpack (Roots.coords v)
def geom (x : L) : Roots.V :=
  ⟨x.g,2*x.a-x.g,2*(x.b-x.a)-x.g,2*(x.c-x.b)-x.g,
    2*(x.c-x.d)+x.g,2*(x.d-x.e-x.f)+x.g,2*(x.e-x.f)-x.g⟩
def simple := Roots.simples.map lat
def deck := Roots.roots.map lat
theorem lattice :
    (Roots.roots.all fun r => geom (lat r) == r && dot (lat r) (lat r) == 2) = true ∧
    simple.map (fun x => simple.map (dot x)) = Roots.gram ∧
    simple = [⟨1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,
      ⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,1⟩] := by decide +kernel
abbrev X := Int × L
def zero : X := (0,0)
def opp (x : X) : X := (-x.1,-x.2)
def times (u : Int) (x : X) : X := if u = 0 then zero else (u*x.1,x.2)
def act (x y : X) : X :=
  if x.1 != 0 && y.1 != 0 && dot x.2 y.2 == -1 then
    (x.1*y.1*eps x.2 y.2, x.2+y.2) else zero
def torus (x y : X) : L := if x.2 == -y.2 then mul (-x.1*y.1) x.2 else 0
def H (h : L) (x : X) := times (dot h x.2) x
def rel (x y : L) (s : Int) : Bool :=
  let p := (s,mul s x)
  let q := (s,mul s y)
  let r := act p q
  (torus p (opp q) == if x = y then p.2 else 0) &&
  act p (opp q) == zero && torus p q == 0 &&
  H x q == times (s * dot x y) q &&
  (if dot x y == -1 then r.1.natAbs == 1 && act p r == zero && torus p r == 0
   else r == zero)
theorem serre : (simple.all fun x => simple.all fun y => rel x y 1 && rel x y (-1)) = true := by
  decide +kernel
end G2.Pin
