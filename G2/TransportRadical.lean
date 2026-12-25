import G2.Quad

/-! Opposite radical coordinates for Lemma 12.4, in the *same* three-block
order as the tangent computation.  All determinant computations avoid 1/2. -/
namespace G2.Density
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

def posRad (V C : M R) := lie (sc 0) V C (sc 0) (sc 0) (sc 0)
def negRad (D F : M R) := lie (sc 0) (sc 0) (sc 0) D (sc 0) F
def corner (g : M R) (s : R) (C : M R) := sm s (leftRight g (adj g) C)
def levi (g h : M R) (t : R) := diag g h (sm (det h) (invM (adj g) t))

/-- Both graded actions come from actual matrix multiplication. This
intertwining statement even works for unrestricted corner matrices. -/
theorem positive_action (g h V C : M R) (s t : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    mm (levi g h t) (posRad V C) =
      mm (posRad (leftRight g (invM h s) V) (corner g s C)) (levi g h t) := by
  simp [mm,diag,levi,posRad,lie,corner,leftRight,invM,sc,dot,add,sub,mul,adj,sm,det,neg,tr] at *
  all_goals repeat' apply And.intro
  all_goals grind only

theorem opposite_action (g h D F : M R) (t : R) (ht : t * det g = 1) :
    mm (levi g h t) (negRad D F) =
      mm (negRad (leftRight h (invM g t) D)
        (corner (invM (adj g) t) (det h) F)) (levi g h t) := by
  simp [mm,diag,levi,negRad,lie,corner,leftRight,invM,sc,dot,add,sub,mul,adj,sm,det,neg,tr] at *
  all_goals repeat' apply And.intro
  all_goals grind only

/-- Trace form restricted to the two nilradicals. -/
def radPair (V C D F : M R) := 2 * tr (mul V D) + tr (mul C F)

theorem trace_pair (V C D F : M R) :
    tr6 (mm (posRad V C) (negRad D F)) = radPair V C D F := by
  simp [tr6,mm,posRad,negRad,lie,sc,dot,add,sub,mul,adj,neg,tr,radPair]
  grind only

/-- In the coordinate basis (V11,V12,V21,V22,x,y,z), the trace
matrix acts on the opposite coordinates by this weighted permutation. -/
abbrev Seven (R : Type) := M R × R × R × R
def dualMap (v : Seven R) : Seven R :=
  (sm 2 (tp v.1), 2*v.2.1,v.2.2.2,v.2.2.1)
def dualInv (k : R) (v : Seven R) : Seven R :=
  (sm k (tp v.1), k*v.2.1,v.2.2.2,v.2.2.1)
def dot7 (p q : Seven R) :=
  p.1.a*q.1.a + p.1.b*q.1.b + p.1.c*q.1.c + p.1.d*q.1.d +
    p.2.1*q.2.1 + p.2.2.1*q.2.2.1 + p.2.2.2*q.2.2.2

theorem dual_coordinates (V D : M R) (x y z u v w : R) :
    radPair V (tl x y z) D (tl u v w) = dot7 (V,x,y,z) (dualMap (D,u,v,w)) ∧
    radPair V (tl x y z) D (tl u v w) = dot7 (dualMap (V,x,y,z)) (D,u,v,w) := by
  simp [radPair,tl,tr,mul,dualMap,sm,tp,dot7]
  repeat' apply And.intro
  all_goals grind only

theorem perfect_after_two (k : R) (hk : k*2=1) (v : Seven R) :
    dualInv k (dualMap v) = v ∧ dualMap (dualInv k v) = v := by
  rcases v with ⟨⟨a,b,c,d⟩,x,y,z⟩
  simp [dualMap,dualInv,sm,tp]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem dual_lattice_index :
    laplace 7 ((List.range 7).map fun i =>
      let p := dualMap (blk i 0,coord i 4,coord i 5,coord i 6)
      entries p.1 ++ [p.2.1,p.2.2.1,p.2.2.2]) = 32 := by decide +kernel

theorem trace_cross (g h V D : M R) (s t : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    tr (mul (leftRight g (invM h s) V) (leftRight h (invM g t) D)) =
    tr (mul V D) := by
  simp [tr,mul,leftRight,invM,adj,sm,det] at *
  grind only

theorem trace_corner (g C F : M R) (s t l : R)
    (hs : s*l = 1) (ht : t * det g = 1) :
    tr (mul (corner g s C) (corner (invM (adj g) t) l F)) = tr (mul C F) := by
  simp [tr,mul,corner,leftRight,invM,adj,sm,det] at *
  grind only

theorem radical_duality (g h V C D F : M R) (s t : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    radPair (leftRight g (invM h s) V) (corner g s C)
      (leftRight h (invM g t) D) (corner (invM (adj g) t) (det h) F) =
    radPair V C D F := by
  rw [radPair, trace_cross g h V D s t hs ht, trace_corner g C F s t _ hs ht, radPair]

/-- The dual determinant is computed in primitive coordinates, without
using nondegeneracy of the trace form. -/
theorem opposite_jacobians (g h : M R) (t : R) (ht : t * det g = 1) :
    let u := det h * t
    let B₁ := jac4 (leftRight h (invM g t))
    let B₂ := jac3 (symAction (invM (adj g) t) (det h))
    B₁ = u^2 ∧ B₂ = u^3 ∧ B₁ * B₂ = u^5 := by
  have h' : t * det (adj g) = 1 := by simp [det,adj] at *; grind only
  simp [matrix_det,det_inv g t ht,symmetric_det,det_inv (adj g) t h']
  all_goals grind only

theorem flag_density_transport (g h A : M R) (s t : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    let r := det g * s
    let u := det h * t
    let G := leftRight g (invM h s)
    let base := jac4 (leftRight h (invM g t)) * jac3 (symAction (invM (adj g) t) (det h))
    let fiberJac := jac4 G * r
    let rad := jac4 G * jac3 (symAction g s)
    r*u = 1 ∧ rad * base = 1 ∧
    det (G A)^2 * (base * fiberJac) = det A^2 ∧
    det (G A)^3 * (base * jac4 G) = det A^3 := by
  have hu : det g * s * (det h * t) = 1 := by grind only
  have hb := (opposite_jacobians g h t ht).2.2
  have hc := levi_jacobians g h A s hs
  have hbal := (density_balance _ _ (det A) hu).1
  dsimp only at *
  rw [hb,hc.1,hc.2.2.2.2,hc.2.2.2.1,hc.2.1]
  exact ⟨hu,by grind only,hbal,by grind only⟩

/-- Base action of the unipotent on Lie(H)/Lie(P) is triangular,
with identity on each diagonal. -/
def uInv (V C : M R) := unip (neg V) (sub (neg C) (sc (det V)))
def baseProjection (L : B R) := (L.ba,L.ca,L.cb)

theorem unip_inverse (V C : M R) :
    mm (unip V C) (uInv V C) = diag (sc 1) (sc 1) (sc 1) ∧
    mm (uInv V C) (unip V C) = diag (sc 1) (sc 1) (sc 1) := by
  simp [mm,unip,uInv,diag,sc,dot,add,sub,mul,det,neg,adj]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem unip_base (V C a b c d e : M R) (x y z : R) :
    let F := tl x y z
    let D := sub d (mul (adj V) F)
    baseProjection (mm (mm (unip V C) (lie a b c d e F)) (uInv V C)) =
       (D,F,neg (adj D)) := by
  simp [mm,unip,uInv,baseProjection,lie,tl,sc,dot,add,sub,mul,neg,adj]
  all_goals repeat' apply And.intro
  all_goals grind only

def leviInv (g h : M R) (s t : R) := diag (invM g t) (invM h s) (sm s (adj g))

theorem levi_similitude (g h : M R) (t : R) (ht : t * det g = 1) :
    mm (mm (trans (levi g h t)) gram) (levi g h t) =
      mm gram (diag (sc (det h)) (sc (det h)) (sc (det h))) := by
  simp [mm,levi,diag,gram,J₂,trans,tp,invM,sc,dot,add,mul,det,sm,adj] at *
  all_goals repeat' apply And.intro
  all_goals grind only

theorem levi_inverse (g h : M R) (s t : R)
    (hs : s * det h = 1) (ht : t * det g = 1) :
    mm (levi g h t) (leviInv g h s t) = diag (sc 1) (sc 1) (sc 1) ∧
    mm (leviInv g h s t) (levi g h t) = diag (sc 1) (sc 1) (sc 1) := by
  simp [mm,levi,leviInv,diag,invM,sc,dot,add,mul,det,sm,adj] at *
  all_goals repeat' apply And.intro
  all_goals grind only

theorem levi_base (g h a b c d e F : M R) (s t : R)
    (hs : s * det h = 1) :
    let D := leftRight h (invM g t) d
    let L := lie a b c d e F
    baseProjection (mm (mm (levi g h t) L) (leviInv g h s t)) =
      (D,corner (invM (adj g) t) (det h) F,neg (adj D)) := by
  simp [mm,levi,leviInv,diag,invM,sc,dot,add,mul,det,sm,adj,
    baseProjection,lie,corner,leftRight,neg] at *
  all_goals repeat' apply And.intro
  all_goals grind only

end G2.Density
