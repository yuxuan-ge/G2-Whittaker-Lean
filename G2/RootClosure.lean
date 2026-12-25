import G2.PinLaws

/-! A1. Classify all norm-two lattice points by descent in ℓ¹ height.
Only the simple neighbours are subject to finite enumeration. -/
namespace G2.Pin
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
def basis7 : List L :=
  [⟨1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,
   ⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,1⟩]
def signed7 := basis7 ++ basis7.map Neg.neg
def hit (r : L) := deck.any fun x => decide (r = x)
theorem findRoot (r : L) : hit r = true ↔ r ∈ deck := by
  simp [hit,List.any_eq_true]
theorem neighbours :
    simple = basis7 ∧ (signed7.all fun s =>
      hit s && decide (dot s s = 2) &&
      deck.all fun y => dot s y != -1 || hit (y+s)) = true ∧
    (deck.all fun x => decide (dot x x = 2)) = true := by
  decide +kernel
def height (x : L) := x.a.natAbs + x.b.natAbs + x.c.natAbs + x.d.natAbs +
    x.e.natAbs + x.f.natAbs + x.g.natAbs
def lowers (x : L) := ∃ s ∈ signed7, 0 < dot x s ∧ height (x + -s) < height x

theorem descent (x : L) (hx : dot x x = 2) : lowers x := by
  have slot (p : L) (n : Int) (hp : p ∈ basis7)
      (a : 0 < n → height (x + -p) < height x)
      (b : n < 0 → height (x + -(-p)) < height x)
      (h : ¬lowers x) : n * dot x p ≤ 0 := by
    by_cases h₁ : 0 < n
    · have h₂ : dot x p ≤ 0 := Int.le_of_not_gt fun he =>
        h ⟨p,List.mem_append_left _ hp,he,a h₁⟩
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h₂
    by_cases h₂ : n < 0
    · have h₃ : 0 ≤ dot x p := Int.le_of_not_gt fun he =>
        h ⟨-p,List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩),
          by rw [(cartanDerivation x p p).2.1]; omega,b h₂⟩
      exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) h₃
    rw [show n = 0 by omega,Int.zero_mul]
    exact Int.le_refl _
  apply Classical.byContradiction
  intro h
  have ha := slot ⟨1,0,0,0,0,0,0⟩ x.a (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+(-1),x.b+0,x.c+0,x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+1,x.b+0,x.c+0,x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have hb := slot ⟨0,1,0,0,0,0,0⟩ x.b (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+(-1),x.c+0,x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+1,x.c+0,x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have hc := slot ⟨0,0,1,0,0,0,0⟩ x.c (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+(-1),x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+1,x.d+0,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have hd := slot ⟨0,0,0,1,0,0,0⟩ x.d (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+(-1),x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+1,x.e+0,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have he := slot ⟨0,0,0,0,1,0,0⟩ x.e (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+(-1),x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+1,x.f+0,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have hf := slot ⟨0,0,0,0,0,1,0⟩ x.f (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+0,x.f+(-1),x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+0,x.f+1,x.g+0⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have hg := slot ⟨0,0,0,0,0,0,1⟩ x.g (by simp [basis7]) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+0,x.f+0,x.g+(-1)⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) (by
    intro hn
    change height ⟨x.a+0,x.b+0,x.c+0,x.d+0,x.e+0,x.f+0,x.g+1⟩ < _
    simp only [height,Int.add_zero]
    repeat' first | apply Nat.add_lt_add_right | apply Nat.add_lt_add_left
    omega) h
  have exp : dot x x = x.a * dot x ⟨1,0,0,0,0,0,0⟩ +
      x.b * dot x ⟨0,1,0,0,0,0,0⟩ +
      x.c * dot x ⟨0,0,1,0,0,0,0⟩ +
      x.d * dot x ⟨0,0,0,1,0,0,0⟩ +
      x.e * dot x ⟨0,0,0,0,1,0,0⟩ +
      x.f * dot x ⟨0,0,0,0,0,1,0⟩ +
      x.g * dot x ⟨0,0,0,0,0,0,1⟩ := by
    simp only [dot,half]
    grind only
  omega

theorem normTwo (x : L) : dot x x = 2 ↔ x ∈ deck := by
  refine ⟨?_, fun h => of_decide_eq_true (List.all_eq_true.mp neighbours.2.2 x h)⟩
  suffices aux : ∀ n : Nat, ∀ y : L, height y < n → dot y y = 2 → y ∈ deck from
    aux (height x + 1) x (by omega)
  intro n
  induction n with
  | zero => intro y h; omega
  | succ n ih =>
    intro y h hy
    obtain ⟨s,hs,hp,hl⟩ := descent y hy
    have hn := List.all_eq_true.mp neighbours.2.1 _ hs
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hn
    have he := edges y s hy hn.1.2
    by_cases hq : dot y s = 2
    · rw [← he.2.2 hq]
      exact (findRoot _).mp hn.1.1
    have h1 : dot y s = 1 := by
      have hu := positive (y + -s)
      have hneg : dot (-s) (-s) = 2 := by
        rw [(cartanDerivation (-s) s s).2.1,show dot (-s) s = dot s (-s) from Int.add_comm ..,
          (cartanDerivation s s s).2.1,hn.1.2]; decide
      rw [normSum,hy,hneg,(cartanDerivation y s s).2.1] at hu
      omega
    have hs2 : dot (-s) (-s) = 2 := by
      rw [(cartanDerivation (-s) s s).2.1,show dot (-s) s = dot s (-s) from Int.add_comm ..,
        (cartanDerivation s s s).2.1,hn.1.2]; decide
    have h3 : dot (y + -s) (y + -s) = 2 := by
      rw [normSum,hy,(cartanDerivation y s s).2.1,h1,hs2]; decide
    have hm := ih (y + -s) (by omega) h3
    have h4 : dot s (y + -s) = -1 := by
      rw [(cartanDerivation s y (-s)).1,show dot s y = dot y s from Int.add_comm ..,
        (cartanDerivation s s s).2.1,h1,hn.1.2]; decide
    have hv := List.all_eq_true.mp hn.2 _ hm
    have hr : y + -s + s = y := by
      cases y; cases s
      simp only [HAdd.hAdd,Add.add,Neg.neg,mul,L.mk.injEq]
      repeat' apply And.intro
      all_goals grind
    simpa only [h4,hr,bne_self_eq_false,Bool.false_or,findRoot] using hv

theorem closedStrings (x y : L) (hx : x ∈ deck) (hy : y ∈ deck) :
    x+y ∈ deck ↔ dot x y = -1 := by
  rw [← normTwo,normSum,(normTwo x).mpr hx,(normTwo y).mpr hy]
  omega
end G2.Pin
