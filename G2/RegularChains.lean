import G2.TransportNil

/-! Construct the two normalized length-three chains from X³=0 and
X²≠0. All coordinates use the exact anti-diagonal J₂ block convention. -/
namespace G2.Density.Chains
open Lean.Grind G2.Density
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R]
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add AddCommMonoid.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

structure V (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  deriving DecidableEq

def z : V R := ⟨0,0,0,0,0,0⟩
def va (v w : V R) : V R := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e,v.f+w.f⟩
def vs (s : R) (v : V R) : V R := ⟨s*v.a,s*v.b,s*v.c,s*v.d,s*v.e,s*v.f⟩
def form (v w : V R) : R :=
  v.a*w.f-v.b*w.e+v.c*w.d-v.d*w.c+v.e*w.b-v.f*w.a
def act (X : B R) (v : V R) : V R :=
  ⟨X.aa.a*v.a+X.aa.b*v.b+X.ab.a*v.c+X.ab.b*v.d+X.ac.a*v.e+X.ac.b*v.f,
   X.aa.c*v.a+X.aa.d*v.b+X.ab.c*v.c+X.ab.d*v.d+X.ac.c*v.e+X.ac.d*v.f,
   X.ba.a*v.a+X.ba.b*v.b+X.bb.a*v.c+X.bb.b*v.d+X.bc.a*v.e+X.bc.b*v.f,
   X.ba.c*v.a+X.ba.d*v.b+X.bb.c*v.c+X.bb.d*v.d+X.bc.c*v.e+X.bc.d*v.f,
   X.ca.a*v.a+X.ca.b*v.b+X.cb.a*v.c+X.cb.b*v.d+X.cc.a*v.e+X.cc.b*v.f,
   X.ca.c*v.a+X.ca.d*v.b+X.cb.c*v.c+X.cb.d*v.d+X.cc.c*v.e+X.cc.d*v.f⟩

theorem form_alt (u : V R) : form u u = 0 := by simp [form]; grind only
theorem form_skew (u v : V R) : form v u = -form u v := by simp [form]; grind only
theorem form_add (u v w : V R) :
    form u (va v w) = form u v + form u w := by simp [form,va]; grind only
theorem form_smul (u v : V R) (s : R) : form u (vs s v) = s*form u v := by
  simp [form,vs]; grind only
theorem form_zero (u : V R) : form u z = 0 := by simp [form,z]; grind only
theorem act_add (X : B R) (v w : V R) : act X (va v w) = va (act X v) (act X w) := by
  simp [act,va]
  all_goals repeat' apply And.intro
  all_goals grind only
theorem act_smul (X : B R) (s : R) (v : V R) : act X (vs s v) = vs s (act X v) := by
  simp [act,vs]
  all_goals repeat' apply And.intro
  all_goals grind only
theorem act_zero (X : B R) : act X z = z := by simp [act,z]
theorem act_mul (X Y : B R) (v : V R) : act (mm X Y) v = act X (act Y v) := by
  simp [act,mm,dot,mul,add]
  all_goals repeat' apply And.intro
  all_goals grind only
theorem act_zeroMat (v : V R) : act (scalar6 0) v = z := by simp [act,scalar6,sc,z]
theorem sym_adj (A B D : M R) (c e f : R) (u v : V R) :
    form (act (sym A B c D e f) u) v = form u (act (sym A B c D e f) v) := by
  simp [form,act,sym,sc,adj]; grind only
theorem sym_alt (A B D : M R) (c e f : R) (u : V R) :
    form u (act (sym A B c D e f) u) = 0 := by
  simp [form,act,sym,sc,adj]; grind only

/-- Nondegeneracy by the six actual test columns. -/
theorem detect (u : V R) (h : ∀ w : V R, form u w = 0) : u = z := by
  have a := h ⟨0,0,0,0,0,1⟩
  have b := h ⟨0,0,0,0,1,0⟩
  have c := h ⟨0,0,0,1,0,0⟩
  have d := h ⟨0,0,1,0,0,0⟩
  have e := h ⟨0,1,0,0,0,0⟩
  have f := h ⟨1,0,0,0,0,0⟩
  cases u
  simp [form,z] at *
  all_goals grind only

def cols (u v w x y q : V R) : B R :=
  ⟨⟨u.a,v.a,u.b,v.b⟩,⟨w.a,x.a,w.b,x.b⟩,⟨y.a,q.a,y.b,q.b⟩,
   ⟨u.c,v.c,u.d,v.d⟩,⟨w.c,x.c,w.d,x.d⟩,⟨y.c,q.c,y.d,q.d⟩,
   ⟨u.e,v.e,u.f,v.f⟩,⟨w.e,x.e,w.f,x.f⟩,⟨y.e,q.e,y.f,q.f⟩⟩

theorem left_columns (X : B R) (u v w x y q : V R) :
    mm X (cols u v w x y q) = cols (act X u) (act X v) (act X w) (act X x) (act X y) (act X q) := by
  simp [mm,cols,dot,mul,add,act]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem shift_columns (u v w x y q : V R) :
    mm (cols u v w x y q) x0 = cols z z u v w x := by
  simp [x0,sym,mm,cols,dot,mul,add,sc,adj,z]

theorem columns_pairing (u v w x y q : V R) :
    mm (mm (trans (cols u v w x y q)) gram) (cols u v w x y q) =
    (⟨⟨form u u,form u v,form v u,form v v⟩,
      ⟨form u w,form u x,form v w,form v x⟩,
      ⟨form u y,form u q,form v y,form v q⟩,
      ⟨form w u,form w v,form x u,form x v⟩,
      ⟨form w w,form w x,form x w,form x x⟩,
      ⟨form w y,form w q,form x y,form x q⟩,
      ⟨form y u,form y v,form q u,form q v⟩,
      ⟨form y w,form y x,form q w,form q x⟩,
      ⟨form y y,form y q,form q y,form q q⟩⟩ : B R) := by
  simp [mm,cols,trans,gram,J₂,dot,mul,add,sc,tp,form]
  all_goals repeat' apply And.intro
  all_goals grind only

theorem nonzero_action (X : B R) (h : X ≠ scalar6 0) : ∃ v : V R, act X v ≠ z := by
  apply Classical.byContradiction
  intro hn
  have hh (v : V R) : act X v = z := Classical.byContradiction (fun h => hn ⟨v,h⟩)
  have a := hh ⟨1,0,0,0,0,0⟩
  have b := hh ⟨0,1,0,0,0,0⟩
  have c := hh ⟨0,0,1,0,0,0⟩
  have d := hh ⟨0,0,0,1,0,0⟩
  have e := hh ⟨0,0,0,0,1,0⟩
  have f := hh ⟨0,0,0,0,0,1⟩
  apply h
  rcases X with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [act,z,scalar6,sc] at *
  all_goals grind only


/-- Normalize the second cyclic generator using the unit top pairing.
Works over rings, so a primitive top pairing over a DVR is sufficient. -/
def normalize (X : B R) (v w : V R) (a : R) : V R :=
  let b := -(a*a*form (act X v) w)
  let c := -(a*(a*form v w + b*form (act X v) w))
  va (va (vs a w) (vs b (act X w))) (vs c (act X (act X w)))

theorem normalize_pairs (X : B R) (v w : V R) (a : R)
    (adj : ∀ u q, form (act X u) q = form u (act X q))
    (nil : ∀ u, act X (act X (act X u)) = z)
    (hu : a * form (act X (act X v)) w = 1) :
    let y := normalize X v w a
    form v y = 0 ∧ form (act X v) y = 0 ∧ form (act X (act X v)) y = 1 := by
  have h3 : form (act X (act X v)) (act X w) = 0 := by
    rw [← adj, nil]
    have h := form_skew w (z : V R)
    rw [form_zero] at h
    simpa using h
  have h4 : form (act X v) (act X (act X w)) = 0 := by
    rw [adj, nil, form_zero]
  have h5 : form (act X (act X v)) (act X (act X w)) = 0 := by
    rw [adj, nil, form_zero]
  have h1 : form v (act X w) = form (act X v) w := (adj _ _).symm
  have h2 : form v (act X (act X w)) = form (act X (act X v)) w := by
    rw [← adj, ← adj]
  have h21 : form (act X v) (act X w) = form (act X (act X v)) w := (adj _ _).symm
  dsimp [normalize]
  simp only [form_add,form_smul,h1,h2,h21,h3,h4,h5]
  repeat' apply And.intro
  all_goals grind only

/-- Once the three cross-pairings have been normalized, the six descending
chains have precisely the anti-diagonal J₂ Gram matrix and the standard
nilpotent intertwining equation. -/
theorem chain_certificate (X : B R) (v y : V R)
    (adj : ∀ u q, form (act X u) q = form u (act X q))
    (alt : ∀ u, form u (act X u) = 0)
    (nil : ∀ u, act X (act X (act X u)) = z)
    (h0 : form v y = 0)
    (h1 : form (act X v) y = 0)
    (h2 : form (act X (act X v)) y = 1) :
    let g := cols (act X (act X v)) (act X (act X y)) (act X v) (act X y) v y
    mm (mm (trans g) gram) g = gram ∧ mm X g = mm g x0 := by
  have vv1 : form (act X v) v = 0 := by rw [adj,alt]
  have vv2 : form (act X (act X v)) v = 0 := by rw [adj,form_alt]
  have vv3 : form (act X (act X v)) (act X v) = 0 := by rw [← adj, nil, form_skew, form_zero]; simp
  have yy1 : form (act X y) y = 0 := by rw [adj,alt]
  have yy2 : form (act X (act X y)) y = 0 := by rw [adj,form_alt]
  have yy3 : form (act X (act X y)) (act X y) = 0 := by rw [← adj, nil, form_skew, form_zero]; simp
  have c01 : form v (act X y) = 0 := by rw [← adj,h1]
  have c02 : form v (act X (act X y)) = 1 := by rw [← adj,← adj,h2]
  have c11 : form (act X v) (act X y) = 1 := by rw [← adj,h2]
  have c12 : form (act X v) (act X (act X y)) = 0 := by rw [adj,nil,form_zero]
  have c21 : form (act X (act X v)) (act X y) = 0 := by rw [← adj,nil,form_skew,form_zero]; simp
  have c22 : form (act X (act X v)) (act X (act X y)) = 0 := by rw [adj,nil,form_zero]
  dsimp only
  constructor
  · rw [columns_pairing]
    -- First use skewness to orient the reversed entries.
    simp only [form_alt,h0,h1,h2,vv1,vv2,vv3,yy1,yy2,yy3,c01,c02,c11,c12,c21,c22]
    -- use the known (descending) entries to determine ascending entries
    have z01 := form_skew (act X v) v
    have z02 := form_skew (act X (act X v)) v
    have z12 := form_skew (act X (act X v)) (act X v)
    have t01 := form_skew (act X y) y
    have t02 := form_skew (act X (act X y)) y
    have t12 := form_skew (act X (act X y)) (act X y)
    have q00 := form_skew v y
    have q01 := form_skew v (act X y)
    have q02 := form_skew v (act X (act X y))
    have q10 := form_skew (act X v) y
    have q11 := form_skew (act X v) (act X y)
    have q12 := form_skew (act X v) (act X (act X y))
    have q20 := form_skew (act X (act X v)) y
    have q21 := form_skew (act X (act X v)) (act X y)
    have q22 := form_skew (act X (act X v)) (act X (act X y))
    simp only [h0,h1,h2,vv1,vv2,vv3,yy1,yy2,yy3,c01,c02,c11,c12,c21,c22,AddCommGroup.neg_zero] at *
    simp [gram,J₂,sc]
    all_goals repeat' apply And.intro
    all_goals grind only
  · rw [left_columns,shift_columns,nil,nil]

/-- A regular nilpotent in the actual symmetric chart admits a symplectic
chain matrix intertwining it with X₀ over the field itself. -/
theorem rational_chain {K : Type} [Field K] (A B D : M K) (c e f : K)
    (h3 : mm (mm (sym A B c D e f) (sym A B c D e f)) (sym A B c D e f) = scalar6 0)
    (h2 : mm (sym A B c D e f) (sym A B c D e f) ≠ scalar6 0) :
    let X := sym A B c D e f
    ∃ g : G2.Density.B K, mm (mm (trans g) gram) g = gram ∧ mm X g = mm g x0 := by
  dsimp only
  let X := sym A B c D e f
  have nil (u : V K) : act X (act X (act X u)) = z := by
    rw [← act_mul,← act_mul]
    exact (congrArg (fun M => act M u) h3).trans (act_zeroMat u)
  obtain ⟨v,hv⟩ := nonzero_action _ h2
  rw [act_mul] at hv
  have h : ∃ w : V K, form (act X (act X v)) w ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    apply hv
    apply detect
    intro w
    exact Classical.byContradiction (fun e => hn ⟨w,e⟩)
  obtain ⟨w,hw⟩ := h
  let a := (form (act X (act X v)) w)⁻¹
  have hu : a * form (act X (act X v)) w = 1 := by
    change _⁻¹ * _ = 1
    rw [CommRing.mul_comm]
    exact Field.mul_inv_cancel hw
  have sa : ∀ u q, form (act X u) q = form u (act X q) := sym_adj A B D c e f
  have sl : ∀ u, form u (act X u) = 0 := sym_alt A B D c e f
  have hp := normalize_pairs X v w a sa nil hu
  let y := normalize X v w a
  have hc := chain_certificate X v y sa sl nil hp.1 hp.2.1 hp.2.2
  exact ⟨_,hc⟩


/-- Existence of normalized chains over a ring, assuming one unit
top cross pairing. This is the constructive DVR case. -/
theorem ring_chain (A B D : M R) (c e f : R)
    (h3 : mm (mm (sym A B c D e f) (sym A B c D e f)) (sym A B c D e f) = scalar6 0)
    (v w : V R) (a : R)
    (h : a * form (act (sym A B c D e f) (act (sym A B c D e f) v)) w = 1) :
    let X := sym A B c D e f
    ∃ g : G2.Density.B R, mm (mm (trans g) gram) g = gram ∧ mm X g = mm g x0 := by
  dsimp only
  let X := sym A B c D e f
  have nil (u : V R) : act X (act X (act X u)) = z := by
    rw [← act_mul,← act_mul]
    exact (congrArg (fun M => act M u) h3).trans (act_zeroMat u)
  have sa : ∀ u q, form (act X u) q = form u (act X q) := sym_adj A B D c e f
  have sl : ∀ u, form u (act X u) = 0 := sym_alt A B D c e f
  have hp := normalize_pairs X v w a sa nil h
  let y := normalize X v w a
  exact ⟨_,chain_certificate X v y sa sl nil hp.1 hp.2.1 hp.2.2⟩

def coordinates (v : V R) := [v.a,v.b,v.c,v.d,v.e,v.f]
def stdBasis : List (V R) :=
  [⟨1,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,
   ⟨0,0,0,1,0,0⟩,⟨0,0,0,0,1,0⟩,⟨0,0,0,0,0,1⟩]

theorem dualUnit (x : V R) (v a : R) (hm : v ∈ coordinates x) (hu : a*v=1) :
    ∃ w : V R, a*form x w=1 := by
  simp [coordinates] at hm
  rcases hm with h|h|h|h|h|h
  · refine ⟨⟨0,0,0,0,0,1⟩,?_⟩; simp [form,← h] at *; grind only
  · refine ⟨⟨0,0,0,0,-1,0⟩,?_⟩; simp [form] at *; grind only
  · refine ⟨⟨0,0,0,1,0,0⟩,?_⟩; simp [form,← h] at *; grind only
  · refine ⟨⟨0,0,-1,0,0,0⟩,?_⟩; simp [form] at *; grind only
  · refine ⟨⟨0,1,0,0,0,0⟩,?_⟩; simp [form,← h] at *; grind only
  · refine ⟨⟨-1,0,0,0,0,0⟩,?_⟩; simp [form] at *; grind only

/-- The ordinary primitive-matrix-entry criterion: a column of X² in
the standard basis contains a unit. No halving is needed. -/
theorem primitive_chain (A B D : M R) (c e f : R)
    (h3 : mm (mm (sym A B c D e f) (sym A B c D e f)) (sym A B c D e f) = scalar6 0)
    (h : ∃ v ∈ (stdBasis : List (V R)), ∃ q ∈ coordinates (act (mm (sym A B c D e f) (sym A B c D e f)) v),
          ∃ a : R, a*q=1) :
    let X := sym A B c D e f
    ∃ g : G2.Density.B R, mm (mm (trans g) gram) g = gram ∧ mm X g = mm g x0 := by
  dsimp only
  obtain ⟨v,_,q,hq,a,ha⟩ := h
  rw [act_mul] at hq
  obtain ⟨w,hw⟩ := dualUnit _ q a hq ha
  exact ring_chain A B D c e f h3 v w a hw

def negGram : B R := ⟨sc 0,sc 0,neg J₂,sc 0,neg J₂,sc 0,neg J₂,sc 0,sc 0⟩
def chainInverse (g : B R) := mm (mm negGram (trans g)) gram
theorem gram_inverse : mm (negGram : B R) gram = scalar6 1 := by
  simp [mm,negGram,gram,scalar6,sc,J₂,neg,dot,add,mul]
  all_goals grind only
theorem chain_left_inverse (g : B R) (h : mm (mm (trans g) gram) g = gram) :
    mm (chainInverse g) g = scalar6 1 := by
  unfold chainInverse
  rw [mm_assoc,mm_assoc,← mm_assoc (trans g),h,gram_inverse]

end G2.Density.Chains
