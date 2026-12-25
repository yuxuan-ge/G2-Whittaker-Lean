import G2.Matrix
/-! §9.1. Coordinates in the ordered frame (S₁,T₂,T₃). -/
namespace G2.Coord
open Lean.Grind
set_option maxHeartbeats 1000000
variable {R : Type u} [CommRing R]

def frame (t u q : R) := mm (mm (h t 0 0) (h 0 (-u) 0)) (h 0 0 q)
def frameCoords (v : V R) : V R := (v.1,-v.2.1,v.2.2-v.1*v.2.1)
def frameDer (t u : R) : M R := ((1,0,0),(0,-1,0),(-u,-t,1))
theorem frameMatrix (t u q : R) :
    frame t u q = h t (-u) (q-t*u) ∧ t-(-u) = t+u := by
  simp only [frame,uniProduct]
  simp only [h,Prod.mk.injEq]
  grind

/-- Exact Taylor identity. The last vector is the complete quadratic remainder. -/
theorem frameJac (t u q z : R) (v : V R) :
    frameCoords (add (t,u,q) (smul z v)) =
      add (add (frameCoords (t,u,q)) (smul z (mv (frameDer t u) v)))
        (0,0,-z^2*v.1*v.2.1) ∧ det3 (frameDer t u) = -1 := by
  simp only [frameCoords,frameDer,smul,add,mv,dot,det3,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

/-- A scalar component of the traceless triple is the skew matrix
with upper entries x,-y,z. The scalar e₃₃ is separately fixed. -/
theorem tripleAction (x y z a b c : R) :
    mm (mm (tr3 (invH a b c)) (skew x (-y) z)) (invH a b c) =
       skew x (-(y+b*x)) (z+a*y+c*x) ∧
    mm (mm (tr3 (invH a b c)) ((0,0,0),(0,0,0),(0,0,1))) (invH a b c) =
       ((0,0,0),(0,0,0),(0,0,1)) := by
  simp only [invH,h,skew,mm,tr3,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

/-- Rows x,y,z are coordinates of the three octonions in the frame. -/
def fiber (d : R) (p : V R) : M R := ((d,0,0),(p.1,d,0),(p.2.2,p.2.1,1))
def actV (d l m n : R) (p : V R) : V R :=
  (p.1+d*l,p.2.1+m,p.2.2+n+p.2.1*l)
def actH (d a b c : R) (p : V R) : V R :=
  (p.1+b*d,p.2.1+a*d,p.2.2+a*p.1+c*d)
def rowOp (a b c : R) : M R := ((1,0,0),(b,1,0),(c,a,1))
theorem fromFrame (p : V R) (d l m n a b c : R) :
    mm (fiber d p) (tr3 (h l m n)) = fiber d (actV d l m n p) ∧
    mm (rowOp a b c) (fiber d p) = fiber d (actH d a b c p) ∧
    actV d l m n (actH d a b c p) = actH d a b c (actV d l m n p) := by
  simp only [fiber,actV,actH,rowOp,mm,mv,dot,h,tr3,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

def vDer (d w : R) : M R := ((d,0,0),(0,1,0),(w,0,1))
theorem orbitJac (p v : V R) (d l m n z : R) :
    actV d (l+z*v.1) (m+z*v.2.1) (n+z*v.2.2) p =
      add (actV d l m n p) (smul z (mv (vDer d p.2.1) v)) ∧
    det3 (vDer d p.2.1) = d := by
  simp only [actV,vDer,det3,mv,dot,add,smul,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

def joint (d l m n a b c : R) := actV d l m n (actH d a b c (0,0,0))
def chi (l m a b : R) := -l+m+a-b
theorem jointAction (d l m n a b c : R) :
    joint d l m n a b c = (d*(l+b),m+a*d,n+c*d+a*d*l) ∧
    chi (-b) (-a*d) a b = (1-d)*a := by
  simp only [joint,actV,actH,chi,Prod.mk.injEq]
  grind

section
variable {K : Type u} [Field K]
theorem transitive (p q : V K) (d : K) (hd : d ≠ 0) :
    ∃ l m n, actV d l m n p = q := by
  let l := d⁻¹*(q.1-p.1)
  refine ⟨l, q.2.1-p.2.1, q.2.2-p.2.2-p.2.1*l, ?_⟩
  have hi := Field.mul_inv_cancel hd
  simp only [actV,l]
  apply Prod.ext
  · dsimp; grind
  · apply Prod.ext <;> dsimp <;> grind

theorem stabilizer (d l m n a b c : K) (hd : d ≠ 0) :
    joint d l m n a b c = (0,0,0) ↔ (l,m,n) = (-b,-a*d,d*(a*b-c)) := by
  rw [(jointAction d l m n a b c).1]
  simp only [Prod.mk.injEq]
  constructor
  · intro he
    have hz := (Field.of_mul_eq_zero he.1).resolve_left hd
    grind
  · grind
end

theorem zeroFrequency (u w k l m n a b c : R) :
    actV 0 l m n (u,w,k) = (u,w+m,k+n+w*l) ∧
    actV 0 0 w k (u,0,0) = (u,w,k) ∧
    (actV 0 l m n (actH 0 a b c (u,0,0)) = (u,0,0) ↔ m=0 ∧ n = -a*u) ∧
    actH 0 0 b 0 (u,w,k) = (u,w,k) ∧ chi 0 0 0 b = -b := by
  simp only [actV,actH,chi,Prod.mk.injEq]
  grind

def sectionMap (a b c : R) (p : V R) : V R := (p.1-b,p.2.1-a,p.2.2+a*b-c-b*p.2.1)
def sectionDer (b : R) : M R := ((1,0,0),(0,1,0),(0,-b,1))
theorem sectionShear (a b c l m n z : R) (v : V R) :
    mm (h (-b) (-a) (a*b-c)) (h l m n) = h (l-b) (m-a) (n+a*b-c-b*m) ∧
    sectionMap a b c (add (l,m,n) (smul z v)) =
      add (sectionMap a b c (l,m,n)) (smul z (mv (sectionDer b) v)) ∧
    det3 (sectionDer b) = 1 := by
  rw [uniProduct]
  simp only [sectionMap,sectionDer,det3,mv,dot,add,smul,h,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)
end G2.Coord
