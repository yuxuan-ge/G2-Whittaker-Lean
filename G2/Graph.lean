import G2.Matrix

/-! §10.3. The horizontal and vertical copies of L are both in order 1,2,3.
All the parameters, including every entry of P, are arbitrary. -/
namespace G2.Coord
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {R : Type u} [CommRing R]

def alt (v : V R) := skew v.1 v.2.1 v.2.2
def upper (A : M R) : V R := (A.1.2.1,A.1.2.2,A.2.1.2.2)
def proj (P : M R) (x : V R × V R) := sub x.2 (mv P x.1)
def pull (P : M R) (y : V R) := (smul (-1) (mv (tr3 P) y), y)
def block (U D W : M R) (x : V R × V R) :=
  (add (mv U x.1) (mv D x.2),sub (mv W x.2) (mv (tr3 D) x.1))
def qP (P U D W : M R) :=
  plus (plus (minus (mm (mm P U) (tr3 P)) (mm P D)) (mm (tr3 D) (tr3 P))) W

theorem projection (P U D W : M R) (y : V R) :
    proj P (block U D W (pull P y)) = mv (qP P U D W) y := by
  simp only [proj,block,pull,qP,plus,minus,add,sub,smul,mm,tr3,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

theorem skewProjection (P D : M R) (u w : V R) :
    let Q := qP P (alt u) D (alt w)
    alt (upper Q) = Q := by
  simp only [qP,upper,alt,skew,plus,minus,add,sub,mm,tr3,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

/-- On a graph, take the dual component (-Pᵗy,y), apply the skew block,
then project the changed vector. The inverse is subtraction. -/
def shift (x z : V R × V R) := (sub x.1 z.1, sub x.2 z.2)
theorem inverseGraphAction (P U D W B : M R) (v y : V R) :
    proj P (shift (v, add (mv P v) (mv B y)) (block U D W (pull P y))) =
    mv (minus B (qP P U D W)) y := by
  have aux (x : V R × V R) :
      proj P (shift (v, add (mv P v) (mv B y)) x) = sub (mv B y) (proj P x) := by
    simp only [proj,shift,add,sub,mv,dot,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals grind (splits := 0)
  rw [aux, projection]
  generalize qP P U D W = Q
  simp only [sub,minus,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

/-- With U,D unchanged, the quotient coordinate is a translation of W.
The following inverse uses no denominators. -/
def offset (P D : M R) (u : V R) := upper (qP P (alt u) D (alt (0,0,0)))
def quotient3 (P D : M R) (u w : V R) := upper (qP P (alt u) D (alt w))
theorem splitQuotient (P D : M R) (u w y : V R) :
    quotient3 P D u w = add (offset P D u) w ∧
    (quotient3 P D u w = y ↔ w = sub y (offset P D u)) := by
  have hd : quotient3 P D u w = add (offset P D u) w := by
    simp only [quotient3,offset,upper,qP,plus,alt,skew,add,Prod.mk.injEq]
    grind
  rw [hd]
  generalize offset P D u = c
  rcases w with ⟨x₁,x₂,x₃⟩
  rcases y with ⟨y₁,y₂,y₃⟩
  simp only [add,sub,Prod.mk.injEq]
  grind

/-- Columns are (vᵢ,Pvᵢ) and (0,wᵢ). Congruence by this change of basis
takes D to UPᵗ+D and W to PUPᵗ+PD−DᵗPᵗ+W. -/
def graphD (P U D : M R) := plus (mm U (tr3 P)) D
def graphW (P U D W : M R) :=
  plus (minus (plus (mm (mm P U) (tr3 P)) (mm P D)) (mm (tr3 D) (tr3 P))) W
theorem adaptedProjection (P D : M R) (u w : V R) :
    qP P (alt u) (graphD P (alt u) D) (graphW P (alt u) D (alt w)) = alt w := by
  simp only [qP,graphD,graphW,alt,skew,plus,minus,add,sub,mm,tr3,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

/-- The character on (x,Px) ∧ (v,w), tested on *all* x,v,w. -/
def pWedge (P : M R) (x v w : V R) :=
  (x.2.2 - (mv P x).2.1)*w.2.2 - (mv P x).2.2*(v.2.2-w.2.1)
def shape (j s r p : R) : M R := ((j,s,r),(0,0,p),(0,0,0))
theorem radicalRows (P : M R) :
    (∀ x v w, pWedge P x v w = 0) ↔ P.2.1 = (0,0,1) ∧ P.2.2 = (0,0,0) := by
  rcases P with ⟨row,⟨a,b,c⟩,⟨d,e,f⟩⟩
  constructor
  · intro hp
    have h1 := hp (1,0,0) (0,0,0) (0,0,1)
    have h2 := hp (0,1,0) (0,0,0) (0,0,1)
    have h3 := hp (0,0,1) (0,0,0) (0,0,1)
    have h4 := hp (1,0,0) (0,0,1) (0,0,0)
    have h5 := hp (0,1,0) (0,0,1) (0,0,0)
    have h6 := hp (0,0,1) (0,0,1) (0,0,0)
    simp only [pWedge,mv,dot,Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 ⊢
    grind
  · intro h
    simp only [Prod.mk.injEq] at h
    intro x v w
    simp only [pWedge,mv,dot]
    grind

def actionPow (P : M R) : Nat → V R → V R
  | 0, x => x
  | n+1, x => mv P (actionPow P n x)
theorem onFirst (j s r : R) (n : Nat) :
    actionPow (shape j s r 1) n (1,0,0) = (j^n,0,0) := by
  induction n with
  | zero => simp only [actionPow,Semiring.pow_zero]
  | succ n ih =>
    rw [actionPow, ih]
    simp only [shape,mv,dot,Prod.mk.injEq,Semiring.pow_succ]
    grind

theorem nilShape {K : Type u} [Field K] (P : M K)
    (hp : ∀ x v w, pWedge P x v w = 0)
    (hn : ∃ n, ∀ x, actionPow P n x = (0,0,0)) :
    ∃ s r, P = shape 0 s r 1 := by
  rcases P with ⟨⟨j,s,r⟩,u,v⟩
  rcases (radicalRows _).mp hp with ⟨hu,hv⟩
  change u = _ at hu
  change v = _ at hv
  subst u; subst v
  obtain ⟨n,hn⟩ := hn
  have he := hn (1,0,0)
  change actionPow (shape j s r 1) n (1,0,0) = _ at he
  rw [onFirst] at he
  have hj := Field.of_pow_eq_zero j n (congrArg Prod.fst he)
  subst j
  exact ⟨s,r,rfl⟩
end G2.Coord
