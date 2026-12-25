import G2.Pinning
namespace G2.Pin
set_option maxHeartbeats 4000000
theorem isometry (x y : L) : Roots.dot4 (geom x) (geom y) = 4 * dot x y := by
  simp only [geom,Roots.dot4,dot,half]
  grind
theorem geomAdd (x y : L) : geom (x+y) = geom x + geom y := by
  change geom ⟨_,_,_,_,_,_,_⟩ = Roots.V.mk _ _ _ _ _ _ _
  simp only [geom,Roots.V.mk.injEq]
  repeat' apply And.intro
  all_goals grind
theorem positive (x : L) : 0 ≤ dot x x ∧ (dot x x = 0 → x = 0) := by
  have sq (u : Int) : 0 ≤ u*u ∧ (u*u = 0 → u = 0) := by
    exact ⟨(by
      rcases Int.le_total 0 u with g|g
      · exact Int.mul_nonneg g g
      · exact Int.mul_nonneg_of_nonpos_of_nonpos g g),fun h => (Int.mul_eq_zero.mp h).elim id id⟩
  have h := isometry x x
  have ht := sq (geom x).t
  have hu := sq (geom x).u
  have hv := sq (geom x).v
  have hw := sq (geom x).w
  have hi := sq (geom x).x
  have hj := sq (geom x).y
  have hk := sq (geom x).z
  unfold Roots.dot4 at h
  rw [Int.mul_assoc] at h
  constructor
  · omega
  intro hn
  have he : (geom x).t = 0 ∧ (geom x).u = 0 ∧ (geom x).v = 0 ∧ (geom x).w = 0 ∧
      (geom x).x = 0 ∧ (geom x).y = 0 ∧ (geom x).z = 0 := by omega
  cases x
  simp only [geom] at he
  change L.mk _ _ _ _ _ _ _ = L.mk 0 0 0 0 0 0 0
  simp only [L.mk.injEq]
  repeat' apply And.intro
  all_goals omega

theorem normSum (x y : L) :
    dot (x+y) (x+y) = dot x x + 2 * dot x y + dot y y := by
  rw [(bilinear x y (x+y)).2.2,(cartanDerivation x x y).1,(cartanDerivation y x y).1]
  unfold dot
  omega
theorem zeroSum (x y : L) (h : x+y = 0) : y = -x := by
  change L.mk _ _ _ _ _ _ _ = L.mk 0 0 0 0 0 0 0 at h
  cases x; cases y
  change L.mk _ _ _ _ _ _ _ = mul (-1) _
  simp only [mul,L.mk.injEq] at *
  repeat' apply And.intro
  all_goals omega
theorem edges (x y : L) (hx : dot x x = 2) (hy : dot y y = 2) : good x y := by
  have a := positive (x+y)
  have b := positive (x + -y)
  have n : dot (-y) (-y) = 2 := by
    rw [(cartanDerivation (-y) y y).2.1,show dot (-y) y = dot y (-y) from Int.add_comm ..,
      (cartanDerivation y y y).2.1,hy]
    decide
  rw [normSum,hx,hy] at a
  rw [normSum,hx,n,(cartanDerivation x y y).2.1] at b
  refine ⟨?_,fun h => zeroSum x y (a.2 (by omega)),fun h => ?_⟩
  · simp only [edgeValues,List.mem_cons,List.not_mem_nil]; omega
  · have := zeroSum (-y) x (by
      rw [show -y+x = x + -y from by
        change L.mk _ _ _ _ _ _ _ = L.mk _ _ _ _ _ _ _
        simp only [L.mk.injEq]
        repeat' apply And.intro
        all_goals omega]
      exact b.2 (by omega))
    rw [this]
    cases y
    change L.mk _ _ _ _ _ _ _ = mul (-1) (mul (-1) _)
    simp only [mul,L.mk.injEq]
    repeat' apply And.intro
    all_goals omega

theorem jacobiOnRoots (x y z : L) (hx : dot x x = 2) (hy : dot y y = 2)
    (hz : dot z z = 2) :
    rootTerm x y z + rootTerm y z x + rootTerm z x y = 0 ∧
    (dot x y = -1 → dot (x+y) z = -2 →
      mul (factor x y z) (x+y) + mul (factor y z x) (y+z) + mul (factor z x y) (z+x) = 0) := by
  have a := edges x y hx hy
  have b := edges y z hy hz
  have c := edges z x hz hx
  refine ⟨rootJacobi x y z hx hy hz a b c,?_⟩
  intro u v
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp jacobiCases _ a.1) _ b.1) _ c.1
  have w : dot y z + dot z x = -2 := by
    rw [(bilinear x y z).2.2] at v
    unfold dot at *; omega
  simp only [jacTable,admissible,edgeLaw x y z a,edgeLaw y z x b,edgeLaw z x y c,
    Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have hh := h.2
  simp only [tor,u,w,beq_self_eq_true,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq] at hh
  apply cartanJacobi x y z u hh.1 hh.2
  apply (positive _).2
  rw [normSum,normSum,hx,hy,hz,u,v]
  decide

theorem unitString (x y : L) (h : dot x y = -1) (hx : dot x x = 2) (hy : dot y y = 2) :
    dot (x+y) (x+y) = 2 ∧ eps x y * eps x y = 1 ∧
    (-eps (-x) (x+y)) * eps x y = 1 ∧ dot x (x+y) = 1 := by
  have hm : half (-x) y = -half x y := by
    change half (mul (-1) x) y = _
    simp only [half,mul]; grind
  have hp : eps (-x) y = eps x y := by
    rw [eps,eps,hm]; unfold sgn; split <;> split <;> omega
  have hn : eps (-x) x = -1 := by
    have hd : dot x (-x) = -2 := by rw [(cartanDerivation x x x).2.1,hx]
    rw [transposeSign,hd,opposite x hx]
    decide
  rw [normSum,hx,hy,h,(bilinear x y (-x)).2.1,hp,hn,(cartanDerivation x x y).1,hx,h]
  have hs : eps x y * eps x y = 1 := signSq _
  exact ⟨by decide,hs,by grind,by decide⟩
end G2.Pin
