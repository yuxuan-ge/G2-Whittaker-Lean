import Std

/-! The zero-weight quaternion block and its integral coordinate lattice.
Indices start at zero, with v₀,v₁,v₂,w₀,w₁,w₂ as ordered ambient basis. -/
namespace G2.Spin.Q
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- A tuple of type Quat is in (e,f,S₃,T₃) order. A matrix tuple
is always row-major. -/
abbrev Quat (R : Type) := R × R × R × R
abbrev Mat (R : Type) := R × R × R × R

section Block
variable {R : Type} [Lean.Grind.CommRing R]

/-- Restriction of §9.1, with collinear S and T vectors. -/
def times : Quat R → Quat R → Quat R
  | (a,b,u,v), (c,d,w,l) => (a*c+u*l,b*d+v*w,a*w+d*u,b*l+c*v)
def bar : Quat R → Quat R
  | (a,b,u,v) => (b,a,-u,-v)
def phi : Quat R → Mat R
  | (a,b,u,v) => (b,v,u,a)
def adj : Mat R → Mat R
  | (a,b,c,d) => (d,-b,-c,a)
def tr : Mat R → Mat R
  | (a,b,c,d) => (a,c,b,d)
def sub : Mat R → Mat R → Mat R
  | (a,b,c,d), (e,f,g,h) => (a-e,b-f,c-g,d-h)
def mm : Mat R → Mat R → Mat R
  | (a,b,c,d), (e,f,g,h) => (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def jay : Mat R := (0,1,-1,0)
def block (q : Quat R) := mm (phi q) jay
def primed : Quat R → Quat R | (a,b,u,_) => (-u,u,0,a-b)
def negD : Quat R → Quat R | (a,b,_,v) => (v,-v,b-a,0)
def bracket (g A : Mat R) := sub (mm g A) (mm A g)

theorem quaternion (q r : Quat R) :
    phi (times q r) = mm (phi q) (phi r) ∧ phi (bar q) = adj (phi q) ∧
    block (bar q) = mm jay (tr (phi q)) ∧
    block (bar q) = sub (0,0,0,0) (tr (block q)) := by
  rcases q with ⟨a,b,u,v⟩
  rcases r with ⟨c,d,w,l⟩
  simp only [times,phi,bar,mm,jay,tr,block,adj,sub,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind

theorem congruence (q b r : Quat R) :
    block (times (times q b) (bar r)) =
      mm (mm (phi q) (block b)) (tr (phi r)) := by
  rcases q with ⟨a,b0,u,v⟩
  rcases b with ⟨c,d,w,l⟩
  rcases r with ⟨p,s,x,y⟩
  simp only [times,phi,bar,mm,jay,tr,block,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind

theorem pinActions (q : Quat R) :
    phi (primed q) = bracket (0,1,0,0) (phi q) ∧
    phi (negD q) = bracket (0,0,1,0) (phi q) ∧
    bracket ((0,1,0,0) : Mat R) (0,0,1,0) = (1,0,0,-1) ∧
    mm (jay (R:=R)) (0,-1,1,0) = (1,0,0,1) := by
  rcases q with ⟨a,b,u,v⟩
  simp only [primed,negD,phi,bracket,sub,mm,jay,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind

theorem quadraticEntry (a b u v x : R) :
    times (times (a,b,u,v) (x,x,0,0)) (bar (a,b,u,v)) =
       ((a*b-u*v)*x,(a*b-u*v)*x,0,0) := by
  simp only [times,bar,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
end Block

abbrev Column := Nat × Nat × Nat
abbrev Row := Nat × Nat
def three := List.range 3
def six := List.range 6
def columns : List Column :=
  (three.map fun i => (i,i,4)) ++
  [(0,1),(0,2),(1,2)].flatMap fun (i,j) =>
    (List.range 4).map fun k => (i,j,k)
def rows : List Row := six.flatMap fun i =>
  (six.filter (i < ·)).map (i, ·)
def unitQ : Nat → Quat Int
  | 0 => (1,0,0,0)
  | 1 => (0,1,0,0)
  | 2 => (0,0,1,0)
  | 3 => (0,0,0,1)
  | _ => (1,1,0,0)
def herm : Column → Nat → Nat → Quat Int
  | (i,j,k), a,b =>
      if (a,b) = (i,j) then unitQ k
      else if (b,a) = (i,j) then bar (unitQ k)
      else (0,0,0,0)
def read : Mat Int → Nat → Nat → Int
  | (a,b,c,d),i,j => if i=0 then (if j=0 then a else b)
                      else (if j=0 then c else d)
def coeff (c : Column) (r : Row) : Int :=
  read (block (herm c (r.1%3) (r.2%3))) (r.1/3) (r.2/3)

/-- The comparison table is separate from the block product. -/
def wedge (i j : Nat) (r : Row) : Int :=
  if (i,j) = r then 1 else if (j,i) = r then -1 else 0
def printed : Column → Row → Int
  | (i,j,0), r => -wedge (3+i) j r
  | (i,j,1), r => wedge i (3+j) r
  | (i,j,2), r => wedge (3+i) (3+j) r
  | (i,j,3), r => -wedge i j r
  | (i,_,_), r => wedge i (3+i) r

def det : List Column → List Row → Int
  | [], _ => 1
  | c::cs, rs => (rs.zipIdx.map fun (r,n) =>
    if coeff c r = 0 then 0
    else (if n % 2 = 0 then 1 else -1) * coeff c r *
      det cs (rs.eraseIdx n)).sum
theorem signedTable : columns.length = 15 ∧ rows.length = 15 ∧
    (columns.all fun c => six.all fun i => six.all fun j =>
      coeff c (i,j) == printed c (i,j) &&
      coeff c (i,j) == -coeff c (j,i)) = true := by
  decide +kernel
theorem integralDet : det columns rows = -1 := by decide +kernel

def initial : Column → Int
  | (2,2,4) => 1
  | (1,2,2) => -1
  | _ => 0

abbrev Vec (K : Type) := K × K × K
abbrev Ambient (K : Type) := Vec K × Vec K
def p {R : Type} [Lean.Grind.CommRing R] (x y : Ambient R) :=
  (x.1.2.2 - x.2.2.1)*y.2.2.2 - x.2.2.2*(y.1.2.2 - y.2.2.1)
def basis (i : Nat) : Ambient Int :=
  let d := fun j => if i = j then (1 : Int) else 0
  ((d 0,d 1,d 2),(d 3,d 4,d 5))

/-- Pull back the actual alternating covector on every D⁰ column. -/
theorem pullback : (columns.all fun c =>
    (rows.map fun (i,j) => coeff c (i,j) * p (basis i) (basis j)).sum == initial c)
    = true := by decide +kernel

section Radical
variable {R : Type} [Lean.Grind.CommRing R]
def radical (x : Ambient R) := ∀ y, p x y = 0
theorem exactRadical (x : Ambient R) :
    radical x ↔ x.2.2.2 = 0 ∧ x.1.2.2 = x.2.2.1 := by
  constructor
  · intro h
    have hv := h ((0,0,1),(0,0,0))
    have hw := h ((0,0,0),(0,0,1))
    simp only [p] at hv hw
    grind
  · rintro ⟨a,b⟩ y
    simp only [p]
    grind

def pairRow (r v : Vec R) := r.1*v.1 + r.2.1*v.2.1 + r.2.2*v.2.2
def point (a b c v : Vec R) : Ambient R :=
  (v,pairRow a v,pairRow b v,pairRow c v)
theorem graphRows (a b c : Vec R) :
    (∀ v, radical (point a b c v)) ↔ c = (0,0,0) ∧ b = (0,0,1) := by
  constructor
  · intro h
    have h₁ := (exactRadical _).mp (h (1,0,0))
    have h₂ := (exactRadical _).mp (h (0,1,0))
    have h₃ := (exactRadical _).mp (h (0,0,1))
    rcases b with ⟨b1,b2,b3⟩
    rcases c with ⟨c1,c2,c3⟩
    simp only [point,pairRow,Prod.mk.injEq] at h₁ h₂ h₃ ⊢
    repeat' apply And.intro
    all_goals grind
  · rintro ⟨rfl,rfl⟩ v
    apply (exactRadical _).mpr
    simp only [point,pairRow]
    grind
end Radical
end G2.Spin.Q
