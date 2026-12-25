import Std

/-! Finite coordinate model of §§9.2, A.1–A.3. All seven entries are DOUBLED.
The inner product before division by four has matrix diag(2,1,1,1,1,1,1).
The indices on e, f and on the pairs in the paper are one-based. -/
namespace G2.Roots
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure V where
  t : Int
  u : Int
  v : Int
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, BEq
instance : Zero V := ⟨⟨0,0,0,0,0,0,0⟩⟩
instance : Add V := ⟨fun a b => ⟨a.t+b.t,a.u+b.u,a.v+b.v,a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
def sc (k : Int) (a : V) : V := ⟨k*a.t,k*a.u,k*a.v,k*a.w,k*a.x,k*a.y,k*a.z⟩
instance : Neg V := ⟨sc (-1)⟩
instance : Sub V := ⟨fun a b => a + -b⟩
def dot4 (a b : V) : Int := 2*a.t*b.t+a.u*b.u+a.v*b.v+a.w*b.w+a.x*b.x+a.y*b.y+a.z*b.z
def sum (l : List V) := l.foldl (· + ·) 0
def θ : V := ⟨2,0,0,0,0,0,0⟩
def e (i : Nat) : V :=
  let h := fun j => if i = j then (2 : Int) else 0
  ⟨0,h 1,h 2,h 3,h 4,h 5,h 6⟩
def f (i : Nat) := if i ≤ 3 then e i else -e i
def six := [1,2,3,4,5,6]
def pairs := six.flatMap fun i => (six.filter (i < ·)).map (i, ·)
def signs : List Int := [-1,1]
def d6 := pairs.flatMap fun (i,j) => signs.flatMap fun a =>
  signs.map fun b => sc a (e i) + sc b (e j)
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i::xs => let s := subsets xs; s ++ s.map (i :: ·)
def β : V := ⟨1,-1,-1,-1,-1,-1,-1⟩
def γ (s : List Nat) := β + sum (s.map e)
def evenSets := (subsets six).filter (fun s => s.length % 2 == 0)
def spin := evenSets.map γ
def roots := d6 ++ [θ,-θ] ++ spin ++ spin.map Neg.neg
def d : V := ⟨0,1,1,1,-1,-1,-1⟩
def degree (h : V) (k : Int) (rs := roots) := rs.filter fun r => dot4 r h == 4*k
def same (a b : List V) := a.length == b.length && a.all b.contains && b.all a.contains
def graded (h : V) (rs := roots) := ([-2,-1,0,1,2] : List Int).map fun k => (degree h k rs).length
def fromF (s : List Nat) := (⟨1,0,0,0,0,0,0⟩ : V) - d + sum (s.map f)
def oddSets := (subsets six).filter fun s => s.length % 2 == 1

theorem populations : (d6.length, spin.length, roots.length) = (60,32,126) ∧
    roots.all (fun r => dot4 r r == 8) = true ∧ roots.eraseDups.length = 126 := by
  decide +kernel

theorem parityChange : sc 2 d = sum (six.map f) ∧ sc 2 β = θ - sum (six.map e) ∧
    same spin (oddSets.map fromF) = true ∧
    oddSets.all (fun s => dot4 d (fromF s) == 2*((s.length : Int)-3)) = true ∧
    evenSets.all (fun s => dot4 β (γ s) == 8-2*(s.length : Int)) = true := by
  decide +kernel

theorem gradingCounts : graded θ = [1,32,60,32,1] ∧ graded β = [1,32,60,32,1] ∧
    graded d = [0,27,72,27,0] ∧ graded d d6 = [0,15,30,15,0] ∧
    graded d spin = [0,6,20,6,0] ∧ same (degree θ 1) spin = true := by
  decide +kernel

def ρ : V := ⟨1,-1,-1,-1,1,1,-1⟩
def simples := ([1,2,3,4,5].map fun i => f i - f (i+1)) ++ [f 5 + f 6,ρ]
def gram := simples.map fun a => simples.map fun b => dot4 a b / 4
/-- Laplace expansion on row one, skipping zero entries. -/
def laplace : Nat → List (List Int) → Int
  | _, [] => 1
  | 0, _::_ => 0
  | n+1, r::rs => (List.range r.length).foldl (fun z j =>
      let c := r[j]?.getD 0
      if c == 0 then z else z + (-1 : Int)^j * c * laplace n (rs.map (·.eraseIdx j))) 0
def det (m : List (List Int)) := laplace m.length m
def coords (r : V) : List Int :=
  let b := r - sc r.t ρ
  let y := six.map fun i => dot4 b (f i) / 4
  let h := y.sum / 2
  ([1,2,3,4].map fun i => (y.take i).sum) ++ [h - y[5]!, h, r.t]
def reconstruct (c : List Int) := sum (List.zipWith sc c simples)
def coherent (cs : List Int) := cs.all (· ≥ 0) || cs.all (· ≤ 0)
theorem simpleSystem : simples.all roots.contains = true ∧
    simples.all (fun a => simples.all fun b => dot4 a b % 4 == 0) = true ∧
    gram = [[2,-1,0,0,0,0,0],[-1,2,-1,0,0,0,0],[0,-1,2,-1,0,0,0],
            [0,0,-1,2,-1,-1,0],[0,0,0,-1,2,0,-1],[0,0,0,-1,0,2,0],[0,0,0,0,-1,0,2]] ∧
    det gram = 2 ∧ ρ + (f 4 + f 5) = β := by decide +kernel

theorem simpleExpansions :
    roots.all (fun r => (reconstruct (coords r) == r) && coherent (coords r)) = true := by
  decide +kernel

def δ := e 3 - e 6
def κ := -e 5 - e 6
def r₁ := δ - κ
def r₂ := κ - β
def reflect (r a : V) := a - sc (dot4 a r / 4) r
def weyl (a : V) := reflect r₂ (reflect r₁ a)
def d' := weyl d

theorem weylChain : [δ,κ,β,r₁,r₂].all roots.contains = true ∧
    (dot4 κ δ,dot4 κ β,dot4 d r₁,dot4 d r₂) = (4,4,0,4) ∧
    reflect r₁ δ = κ ∧ reflect r₂ κ = β ∧
    d' = d - κ + β ∧ sc 2 d' = θ - sc 2 (e 4) := by decide +kernel

theorem reflectionsPermute :
    [r₁, r₂].all (fun r => roots.all fun a =>
      dot4 a r % 4 == 0 && roots.contains (reflect r a) && reflect r (reflect r a) == a) = true ∧
    same ((degree d 1).map weyl) (degree d' 1) = true := by decide +kernel

/-- Construct both polarizations by filtering all degree-one roots. -/
def top := degree β 1
def LA := degree d' 1 top
def LC := top.filter (fun a => dot4 θ a > 0)
def common := LC.filter LA.contains
def switched := LC.filter (fun a => !LA.contains a)
def partner (a : V) := β - a
def γpair (p : Nat × Nat) := γ [p.1,p.2]
def negPair (p : Nat × Nat) := -e p.1 - e p.2
def p4 := pairs.filter fun (i,j) => i == 4 || j == 4
def others := pairs.filter fun p => !p4.contains p
def drow (a : V) := (dot4 d' a, dot4 d' (partner a))
theorem pairTable :
    (top.length,LC.length,LA.length,common.length,switched.length) = (32,16,16,11,5) ∧
    same top (LC ++ LC.map partner) = true ∧
    same top (LA ++ LA.map partner) = true ∧
    same LC (θ :: pairs.map γpair) = true ∧
    (drow θ, (others.map γpair).map drow, (p4.map γpair).map drow) =
      ((4,0), List.replicate 10 (4,0), List.replicate 5 (0,4)) ∧
    pairs.all (fun p => partner (γpair p) == negPair p) = true ∧
    p4 = [(1,4),(2,4),(3,4),(4,5),(4,6)] ∧
    same common (θ :: others.map γpair) = true ∧
    same switched (p4.map γpair) = true ∧
    same LA (common ++ p4.map negPair) = true := by decide +kernel

def extras := ((six.filter (· != 4)).map (fun i => e i - e 4)) ++
  ((evenSets.filter (fun s => s.length == 4 && !s.contains 4)).map γ)
theorem movedRadical : degree β 2 = [β] ∧ extras.length = 10 ∧
    extras.all (fun a => dot4 β a == 0) = true ∧
    same (degree d' 1) (β :: (LA ++ extras)) = true := by decide +kernel

/-- The grading reduces all 32² tests to membership in the degree-two
slice. This also rules out higher sums by the grading bound. -/
theorem sumCriterion {x y : V} (hx : x ∈ top) (hy : y ∈ top) :
    x + y ∈ roots ↔ x + y = β := by
  have degreeOne (a : V) (ha : a ∈ top) : dot4 a β = 4 := by
    exact eq_of_beq (List.mem_filter.mp ha).2
  have addDot : dot4 (x+y) β = dot4 x β + dot4 y β := by
    change dot4 ⟨x.t+y.t,x.u+y.u,x.v+y.v,x.w+y.w,x.x+y.x,x.y+y.y,x.z+y.z⟩ β = _
    simp only [dot4]
    grind
  have hsum : dot4 (x+y) β = 8 := by rw [addDot,degreeOne x hx,degreeOne y hy]; decide
  have hmem : x+y ∈ degree β 2 ↔ x+y ∈ roots := by
    simp only [degree,List.mem_filter,hsum]
    exact and_iff_left (by decide)
  rw [← hmem, movedRadical.1,List.mem_singleton]

theorem noHigher (x y : V) (hx : x ∈ top) (hy : y ∈ top) (n m : Nat)
    (h : n + m > 2) : sc n x + sc m y ∉ roots := by
  have bound : roots.all (fun a => decide (dot4 a β ≤ 8)) = true := by decide +kernel
  intro hr
  have hb : dot4 (sc n x + sc m y) β ≤ 8 := of_decide_eq_true (List.all_eq_true.mp bound _ hr)
  have oneX : dot4 x β = 4 := eq_of_beq (List.mem_filter.mp hx).2
  have oneY : dot4 y β = 4 := eq_of_beq (List.mem_filter.mp hy).2
  have bil : dot4 (sc n x + sc m y) β = n * dot4 x β + (m : Int) * dot4 y β := by
    let a := sc n x
    let b := sc m y
    change dot4 ⟨a.t+b.t,a.u+b.u,a.v+b.v,a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩ β = _
    dsimp [a,b]
    simp only [sc,dot4]
    grind
  rw [bil,oneX,oneY] at hb
  omega

def noPartners (xs : List V) := xs.all fun a => xs.all fun b => decide (a+b ≠ β)
theorem incidence :
    noPartners LA = true ∧ noPartners LC = true ∧
    p4.all (fun p => p4.all (fun q =>
      (negPair p + γpair q == β) == (p == q))) = true ∧
    p4.all (fun p => top.contains (negPair p) && top.contains (γpair p)) = true := by
  decide +kernel

theorem abelianSums {x y : V} (h : (x ∈ LA ∧ y ∈ LA) ∨ (x ∈ LC ∧ y ∈ LC)) :
    x + y ∉ roots := by
  have aux (l : List V) (hn : noPartners l = true)
      (hx : x ∈ l) (hy : y ∈ l) (ht : x ∈ top) (hu : y ∈ top) : x+y ∉ roots := by
    have he : x+y ≠ β := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hn x hx) y hy)
    exact fun hr => he ((sumCriterion ht hu).mp hr)
  rcases h with h | h
  · exact aux LA incidence.1 h.1 h.2 (List.mem_filter.mp h.1).1 (List.mem_filter.mp h.2).1
  · exact aux LC incidence.2.1 h.1 h.2 (List.mem_filter.mp h.1).1 (List.mem_filter.mp h.2).1

theorem weightSums : sum LC = sc 6 θ + sc 5 β ∧ sum (degree θ 1) = sc 16 θ := by
  decide +kernel

/-- Components of the signed coordinate lists of Appendix A.3.
Each inner list is one parameter line, even when several ambient roots occur. -/
def a (i : Nat) := f i - f (i+3)
def three := [1,2,3]
def b (s : List Nat) := β + sum (s.map a)
def hLines := [(1,2),(2,3),(1,3)].map fun (i,j) => [f i - f j, f (i+3) - f (j+3)]
def yLines := [three.map a] ++ ([0,1,2,3].map fun k =>
  ((subsets three).filter fun s => s.length == k).map b) ++ [[θ]]
def dZero := pairs.map fun (i,j) => f i + f j
def dOff (s : Int) := six.map fun k => (⟨s,0,0,0,0,0,0⟩ : V) + d - f k
def dPlus := dOff 1
def dMinus := dOff (-1)
def lines := (dPlus ++ dZero).map (fun r => [r]) ++ yLines ++ hLines
def homogeneous (l : List V) := match l with
  | [] => false
  | r::rs => rs.all fun a => dot4 θ a == dot4 θ r
def positive (l : List V) := l.all (fun r => dot4 θ r > 0)
def central (l : List V) := l == [θ]
theorem coordinateLines :
    same (degree d 1) (dPlus ++ dZero ++ dMinus) = true ∧
    (dPlus.length,dZero.length,dMinus.length) = (6,15,6) ∧
    [dPlus,dZero,dMinus].map (fun l => l.map (dot4 θ)) =
      [List.replicate 6 4,List.replicate 15 0,List.replicate 6 (-4)] ∧
    lines.flatten.all roots.contains = true ∧
    lines.flatten.eraseDups.length = lines.flatten.length ∧
    lines.all homogeneous = true ∧
    yLines.map List.length = [3,1,3,3,1,1] ∧ hLines.map List.length = [2,2,2] ∧
    yLines.map (fun l => dot4 θ (l.headD 0)) = [0,4,4,4,4,8] ∧
    (lines.length,(lines.filter positive).length,
      (lines.filter fun l => positive l && !central l).length,
      (lines.filter fun l => !positive l).length) = (30,11,10,19) := by decide +kernel

theorem bIncidence :
    (spin.filter (fun r => dot4 r (sum (three.map a)) == -12)) = [β] ∧
    (subsets three).all (fun s => (subsets three).all fun t =>
      let complementary := three.all (fun i => s.contains i != t.contains i)
      (roots.contains (b s + b t) == complementary) &&
      ((b s + b t == θ) == complementary)) = true := by decide +kernel
end G2.Roots
