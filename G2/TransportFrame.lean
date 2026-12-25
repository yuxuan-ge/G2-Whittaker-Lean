import G2.Frame

/-! The open frame orbit of Lemma 11.1, in the a₃=1 chart.  A chart
is specified by a linear split-octonion automorphism, not a transitivity
assertion. -/
namespace G2.Oct
open Lean.Grind
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

structure Action (R : Type) [CommRing R] where
  g : O R → O R
  k : O R → O R
  left : ∀ x, k (g x) = x
  right : ∀ x, g (k x) = x
  additive : ∀ x y, g (add x y) = add (g x) (g y)
  scalar : ∀ r x, g (sc r x) = sc r (g x)
  product : ∀ x y, g (mul x y) = mul (g x) (g y)
  star : ∀ x, g (cj x) = cj (g x)
  trace : ∀ x, tr (g x) = tr x

theorem preserves_pairing (G : Action R) (x y : O R) : B (G.g x) (G.g y) = B x y := by
  rw [B,← G.star,← G.product,G.trace,B]

theorem preserves_mixed (G : Action R) (x y : O R) :
    mixed (G.g x) (G.g y) = mixed x y := by
  rw [mixed,← G.star,← G.star,← G.product,G.trace,mixed]

theorem preserves_norm (G : Action R) (x : O R) : norm (G.g x) = norm x := by
  have h : G.g oneO = oneO := by
    have a : ∀ y : O R, mul oneO y = y := by
      rintro ⟨_,_,_,_,_,_,_,_⟩
      simp [mul,oneO,AddCommGroup.sub_eq_add_neg]
    have b : ∀ y : O R, mul y oneO = y := by
      rintro ⟨_,_,_,_,_,_,_,_⟩
      simp [mul,oneO,AddCommGroup.sub_eq_add_neg]
    have t := G.product oneO (G.k oneO)
    rw [a,G.right,b] at t
    exact t.symm
  have h1 := normProduct (G.g x)
  rw [← G.star,← G.product,normProduct,G.scalar,h] at h1
  simpa [sc,oneO] using congrArg O.a h1.symm

theorem frame_on_orbit (G : Action R) :
    cone 0 0 1 (G.g S₁) (G.g T₂) (G.g T₃) ∧
    tr (G.g S₁) = 0 ∧ tr (G.g T₂) = 0 ∧ tr (G.g T₃) = 0 := by
  have h := (chartUnit (0:R) 0 1 1 S₁ T₂ T₃ (Semiring.one_mul 1)).mp frameRank
  rw [chartUnit _ _ _ (1:R) _ _ _ (Semiring.one_mul 1)]
  rw [preserves_norm,preserves_norm,← G.star,← G.star,← G.product,← G.scalar,
    ← h.2.2,G.trace,G.trace,G.trace]
  exact ⟨⟨h.1,h.2.1,rfl⟩,by simp [tr,S₁],by simp [tr,T₂],by simp [tr,T₃]⟩

def dAt (u v : O R) (s : R) (y z : O R) : List R :=
  [B u y, B v z, s, mixed y v + mixed u z, tr y, tr z]

theorem dmu_transport (G : Action R) (s : R) (y z : O R) :
    dAt (G.g T₂) (G.g T₃) s (G.g y) (G.g z) = dmu s y z := by
  simp only [dAt,dmu,mixedLinear,preserves_pairing,preserves_mixed,G.trace]

theorem frame_section (G : Action R) (a b s c d f : R) :
    dAt (G.g T₂) (G.g T₃) s (G.g ⟨d,0,0,-a,c,0,0,0⟩)
      (G.g ⟨f,0,0,0,-b,0,0,0⟩) = [a,b,s,c,d,f] := by
  rw [dmu_transport,dmuFormula]
  simp

/-- Torus H12,H23, then the four moving long roots and five moving
short roots, followed by the three stationary roots E12,E13,D1. -/
structure LieFrame (R : Type) where
  h : R
  k : R
  e21 : R
  e23 : R
  e31 : R
  e32 : R
  d2 : R
  d3 : R
  p1 : R
  p2 : R
  p3 : R
  e12 : R
  e13 : R
  d1 : R

def inf (L : LieFrame R) (x : O R) : O R :=
  let u := L.d1*x.t₁ + L.d2*x.t₂ + L.d3*x.t₃ + L.p1*x.s₁ + L.p2*x.s₂ + L.p3*x.s₃
  ⟨-u,u,
   L.h*x.s₁+L.e12*x.s₂+L.e13*x.s₃ + L.d1*(x.a-x.b) - L.p2*x.t₃ + L.p3*x.t₂,
   L.e21*x.s₁+(L.k-L.h)*x.s₂+L.e23*x.s₃ + L.d2*(x.a-x.b) - L.p3*x.t₁ + L.p1*x.t₃,
   L.e31*x.s₁+L.e32*x.s₂-L.k*x.s₃ + L.d3*(x.a-x.b) - L.p1*x.t₂ + L.p2*x.t₁,
   -L.h*x.t₁-L.e21*x.t₂-L.e31*x.t₃ + L.p1*(x.a-x.b) - L.d2*x.s₃ + L.d3*x.s₂,
   -L.e12*x.t₁-(L.k-L.h)*x.t₂-L.e32*x.t₃ + L.p2*(x.a-x.b) - L.d3*x.s₁ + L.d1*x.s₃,
   -L.e13*x.t₁-L.e23*x.t₂+L.k*x.t₃ + L.p3*(x.a-x.b) - L.d1*x.s₂ + L.d2*x.s₁⟩

theorem inf_root_sum (L : LieFrame R) (x : O R) :
    inf L x =
    add (sc L.h (add (E 1 1 x) (neg (E 2 2 x))))
    (add (sc L.k (add (E 2 2 x) (neg (E 3 3 x))))
    (add (sc L.e21 (E 2 1 x)) (add (sc L.e23 (E 2 3 x))
    (add (sc L.e31 (E 3 1 x)) (add (sc L.e32 (E 3 2 x))
    (add (sc L.d2 (D 2 x)) (add (sc L.d3 (D 3 x))
    (add (sc L.p1 (D' 1 x)) (add (sc L.p2 (D' 2 x)) (add (sc L.p3 (D' 3 x))
    (add (sc L.e12 (E 1 2 x)) (add (sc L.e13 (E 1 3 x)) (sc L.d1 (D 1 x)))))))))))))) := by
  simp [inf,add,sc,neg,D,D',swapST,E,sComp,tComp]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem inf_derivation (L : LieFrame R) (x y : O R) :
    inf L (mul x y) = add (mul (inf L x) y) (mul x (inf L y)) := by
  simp only [inf,mul,add,O.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

def frameLift (y z : O R) : LieFrame R :=
  ⟨y.t₂+z.t₃,z.t₃,-y.t₁,-y.t₃,-z.t₁,-z.t₂,y.b,z.b,z.s₂,-z.s₁,y.s₁,0,0,0⟩
def adjInf (G : Action R) (L : LieFrame R) (x : O R) := G.g (inf L (G.k x))

theorem adj_inf (G : Action R) (L : LieFrame R) (x : O R) :
    adjInf G L (G.g x) = G.g (inf L x) := by
  rw [adjInf,G.left]

theorem adj_derivation (G : Action R) (L : LieFrame R) (x y : O R) :
    adjInf G L (mul x y) = add (mul (adjInf G L x) y) (mul x (adjInf G L y)) := by
  have h : G.k (mul x y) = mul (G.k x) (G.k y) := by
    rw [← G.left (mul (G.k x) (G.k y)),G.product,G.right,G.right]
  simp only [adjInf,h,inf_derivation,G.additive,G.product,G.right]

theorem zero_preserved (G : Action R) : G.g zO = zO := by
  have h := G.scalar 0 zO
  simpa [sc,zO] using h

theorem zero_reflected (G : Action R) (x : O R) : G.g x = zO ↔ x = zO := by
  constructor
  · intro e
    have h := congrArg G.k (e.trans (zero_preserved G).symm)
    rwa [G.left,G.left] at h
  · intro e
    rw [e,zero_preserved]

theorem frame_stabilizer (G : Action R) (L : LieFrame R) :
    (adjInf G L (G.g T₂) = zO ∧ adjInf G L (G.g T₃) = zO) ↔
    (L.h = 0 ∧ L.k = 0 ∧ L.e21 = 0 ∧ L.e23 = 0 ∧ L.e31 = 0 ∧ L.e32 = 0 ∧
      L.d2 = 0 ∧ L.d3 = 0 ∧ L.p1 = 0 ∧ L.p2 = 0 ∧ L.p3 = 0) := by
  rw [adj_inf,adj_inf,zero_reflected,zero_reflected]
  simp [inf,T₂,T₃,zO]
  constructor
  · intro h
    repeat' apply And.intro
    all_goals grind only
  · intro h
    repeat' apply And.intro
    all_goals grind only

theorem frame_orbit_in_kernel (G : Action R) (L : LieFrame R) :
    dAt (G.g T₂) (G.g T₃) 0 (adjInf G L (G.g T₂)) (adjInf G L (G.g T₃)) =
      [0,0,0,0,0,0] := by
  rw [adj_inf,adj_inf,dmu_transport,dmuFormula]
  simp [inf,T₂,T₃]
  repeat' apply And.intro
  all_goals grind only

theorem frame_kernel_lift (s : R) (y z : O R)
    (h : dmu s y z = [0,0,0,0,0,0]) :
    s = 0 ∧ y = inf (frameLift y z) T₂ ∧ z = inf (frameLift y z) T₃ := by
  rw [dmuFormula] at h
  cases y; cases z
  simp [frameLift,inf,T₂,T₃] at *
  all_goals repeat' apply And.intro
  all_goals grind only

theorem frame_exact (G : Action R) (s : R) (y z : O R) :
    dAt (G.g T₂) (G.g T₃) s y z = [0,0,0,0,0,0] ↔
    ∃ L : LieFrame R, s = 0 ∧ y = adjInf G L (G.g T₂) ∧ z = adjInf G L (G.g T₃) := by
  constructor
  · intro h
    have hj := dmu_transport G s (G.k y) (G.k z)
    rw [G.right,G.right,h] at hj
    obtain ⟨ha,hb,hc⟩ := frame_kernel_lift _ _ _ hj.symm
    refine ⟨frameLift (G.k y) (G.k z),ha,?_,?_⟩
    · rw [adj_inf,← hb,G.right]
    · rw [adj_inf,← hc,G.right]
  · rintro ⟨L,rfl,rfl,rfl⟩
    exact frame_orbit_in_kernel G L

/-- Taking determinants in the preserved Gram form gives the first
hypothesis. The other two are the ambient/quotient and target determinant
line identifications in the indicated bases. -/
theorem frame_volume (dg dGram dKer dTarget : R)
    (h : dg*dGram*dg = dGram) (hGram : dGram = 1)
    (hAmb : dTarget*dKer = 1*(dg*dg)) (hFixed : dTarget = 1) :
    dg*dg = 1 ∧ dKer = 1 := by
  grind only

/-- Direct first jet in the moved Schur chart. All six entries,
including the nonzero constant in the third one, are retained. -/
theorem frame_jet_transport (G : Action R) (s : R) (y z : O R) (ε : R)
    (hε : ε*ε=0) :
    let Y := add (G.g T₂) (sc ε (G.g y))
    let Z := add (G.g T₃) (sc ε (G.g z))
    let r := 1-ε*s
    (1+ε*s)*r = 1 ∧
    [r*norm Y,r*norm Z,1+ε*s,r*mixed Y Z,tr Y,tr Z] =
    [ε*B T₂ y, ε*B T₃ z, 1+ε*s, ε*mixedLinear y z, ε*tr y, ε*tr z] := by
  obtain ⟨a,b,c,d,_⟩ := frameConstants (R:=R)
  dsimp only
  rw [← G.scalar,← G.scalar,← G.additive,← G.additive,
      preserves_norm,preserves_norm,preserves_mixed,G.trace,G.trace,
      inverseJet,normJet _ _ _ _ a,normJet _ _ _ _ b,mixedJet,
      traceJet,traceJet,hε,c,d]
  simp [AddCommGroup.sub_eq_add_neg]

theorem frame_open (G : Action R) (h : (1:R) ≠ 0) : G.g S₁ ≠ zO := by
  intro e
  have h1 := (zero_reflected G S₁).mp e
  exact h (congrArg O.s₁ h1)

end G2.Oct
