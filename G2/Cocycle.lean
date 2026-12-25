import Std

/-! A1. The lattice is in simple-root coordinates, *not* doubled Euclidean
coordinates. B is the lower triangular half of the E7 Cartan matrix.
For raw basis symbols use [H_x,X_y]=(x,y)X_y, [H_x,H_y]=0,
[X_x,X_y]=eps(x,y) X_(x+y) for inner product -1, and
[X_x,X_(-x)]=-H_x. The opposite to X_x is therefore -X_(-x).
The tests for Jacobi below are coefficient tests on homogeneous triples. -/
namespace G2.Pin
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
structure L where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  deriving DecidableEq, BEq, Repr
instance : Add L := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g⟩⟩
def mul (k : Int) (x : L) : L := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g⟩
instance : Neg L := ⟨mul (-1)⟩
instance : Zero L := ⟨⟨0,0,0,0,0,0,0⟩⟩
def half (x y : L) : Int :=
  x.a*y.a + x.b*(y.b-y.a) + x.c*(y.c-y.b) + x.d*(y.d-y.c) +
  x.e*(y.e-y.d) + x.f*(y.f-y.d) + x.g*(y.g-y.e)
def dot (x y : L) := half x y + half y x
def sgn (u : Int) : Int := if u%2 = 0 then 1 else -1
def eps (x y : L) := sgn (half x y)
theorem signSum (u v : Int) : sgn (u+v) = sgn u * sgn v := by
  unfold sgn
  split <;> split <;> split <;> omega
theorem signSq (v : Int) : sgn v * sgn v = 1 := by
  unfold sgn
  split <;> decide
theorem halfAdd (x y z : L) :
    half (x+y) z = half x z + half y z ∧
    half z (x+y) = half z x + half z y := by
  change half ⟨_,_,_,_,_,_,_⟩ z = _ ∧ half z ⟨_,_,_,_,_,_,_⟩ = _
  simp only [half]
  constructor <;> grind
theorem bilinear (x y z : L) :
    eps (x+y) z = eps x z * eps y z ∧ eps z (x+y) = eps z x * eps z y ∧
    dot (x+y) z = dot x z + dot y z := by
  constructor
  · exact (congrArg sgn (halfAdd x y z).1).trans (signSum _ _)
  constructor
  · exact (congrArg sgn (halfAdd x y z).2).trans (signSum _ _)
  simp only [dot,(halfAdd x y z).1,(halfAdd x y z).2]
  omega
theorem cocycle (x y z : L) :
    eps x y * eps (x+y) z = eps y z * eps x (y+z) := by
  rw [(bilinear x y z).1,(bilinear y z x).2.1]
  grind
theorem transposeSign (x y : L) : eps y x = sgn (dot x y) * eps x y := by
  unfold eps dot
  rw [signSum]
  have := signSq (half x y)
  grind
theorem skew (x y : L) (h : dot x y = -1) : eps y x = -eps x y := by
  rw [transposeSign,h]
  have : sgn (-1) = -1 := by decide
  rw [this,Int.neg_one_mul]
theorem opposite (x : L) (h : dot x x = 2) : eps x (-x) = -1 := by
  have hx : half x x = 1 := by unfold dot at h; omega
  have hm : half x (-x) = -half x x := by
    change half x (mul (-1) x) = _
    simp only [half,mul]
    grind
  rw [eps,hm,hx]
  decide
theorem cartanDerivation (h x y : L) :
    dot h (x+y) = dot h x + dot h y ∧ dot h (-x) = -dot h x ∧
    dot h x * dot y x = dot y x * dot h x := by
  have hn : dot h (-x) = -dot h x := by
    change dot h (mul (-1) x) = _
    simp only [dot,half,mul]
    grind
  exact ⟨by simp only [dot,(halfAdd x y h).1,(halfAdd x y h).2]; omega, hn, Int.mul_comm ..⟩

/- Jacobi for [[X_x,X_y],X_z]+cyclic. If no pair cancels, the
root-space contribution has coefficient eps(x,y)eps(x+y,z)
when u=(x,y)=-1 and v+w=-1. The same factor is -1 for a cancelling
pair y=-x, and [-H_x,X_z]=-w X_z. The Cartan case occurs when
u=-1,v+w=-2, x+y=-z. -/
def row (u v w : Int) : Int :=
  if u = -2 then w else if u = -1 && v+w == -1 then 1 else 0
def allowed (u v w : Int) : Bool :=
  (u != -2 || v == -w) && (u != 2 || v == w)
def edgeValues : List Int := [-2,-1,0,1,2]
def admissible (u v w : Int) :=
  allowed u v w && allowed v w u && allowed w u v
def tor (u v w : Int) := u == -1 && v+w == -2
def jacTable (u v w : Int) : Bool :=
  !admissible u v w ||
    ((row u v w + sgn (u+w)*row v w u + sgn (w+v)*row w u v == 0) &&
     (!tor u v w || (v == -1 && w == -1)))
theorem jacobiCases : (edgeValues.all fun u => edgeValues.all fun v =>
    edgeValues.all fun w => jacTable u v w) = true := by decide +kernel
def factor (x y z : L) := eps x y * eps (x+y) z
theorem cyclicSigns (x y z : L) :
    factor y z x = sgn (dot x y + dot z x) * factor x y z ∧
    factor z x y = sgn (dot z x + dot y z) * factor x y z := by
  have rev : dot z x = dot x z := Int.add_comm .. 
  unfold factor
  rw [(bilinear x y z).1,(bilinear y z x).1,(bilinear z x y).1,
      transposeSign x y, transposeSign x z, transposeSign y z,rev,signSum,signSum]
  constructor <;> grind
theorem cancelFactor (x z : L) (h : dot x x = 2) : factor x (-x) z = -1 := by
  have hz : half (x + -x) z = 0 := by
    change half ⟨_,_,_,_,_,_,_⟩ z = 0
    simp only [half, show -x = mul (-1) x from rfl, mul]
    grind
  rw [factor,opposite x h,eps,hz]
  decide
def rootTerm (x y z : L) : Int :=
  if dot x y = -2 then -(dot z x)
  else if dot x y = -1 && dot (x+y) z == -1 then factor x y z else 0
theorem rootFormula (x y z : L) (h : dot x x = 2) (opp : dot x y = -2 → y = -x) :
    rootTerm x y z = factor x y z * row (dot x y) (dot y z) (dot z x) := by
  have hs : dot (x+y) z = dot y z + dot z x := by
    rw [(bilinear x y z).2.2]; unfold dot; omega
  by_cases e : dot x y = -2
  · have hf : factor x y z = -1 := by rw [opp e, cancelFactor x z h]
    simp [rootTerm,row,e,hf]
  · simp only [rootTerm,row,hs,if_neg e]
    split <;> simp
def good (x y : L) := dot x y ∈ edgeValues ∧ (dot x y = -2 → y = -x) ∧
  (dot x y = 2 → y = x)
theorem edgeLaw (x y z : L) (h : good x y) :
    allowed (dot x y) (dot y z) (dot z x) = true := by
  have hr : dot z x = dot x z := Int.add_comm ..
  have hn : dot (-x) z = -dot x z := by
    rw [show dot (-x) z = dot z (-x) from Int.add_comm ..,(cartanDerivation z x x).2.1,hr]
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · by_cases e : dot x y = -2
    · exact Or.inr (by rw [h.2.1 e,hn,hr])
    · exact Or.inl e
  · by_cases e : dot x y = 2
    · exact Or.inr (by rw [h.2.2 e,hr])
    · exact Or.inl e
theorem rootJacobi (x y z : L) (hx : dot x x = 2) (hy : dot y y = 2)
    (hz : dot z z = 2) (a : good x y) (b : good y z) (c : good z x) :
    rootTerm x y z + rootTerm y z x + rootTerm z x y = 0 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp jacobiCases _ a.1) _ b.1) _ c.1
  simp only [jacTable,admissible,edgeLaw x y z a,edgeLaw y z x b,edgeLaw z x y c,
    Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at t
  rw [rootFormula x y z hx a.2.1,rootFormula y z x hy b.2.1,rootFormula z x y hz c.2.1,
      (cyclicSigns x y z).1,(cyclicSigns x y z).2]
  have hm := congrArg (fun i => factor x y z * i) t.1
  dsimp only at hm
  grind
theorem cartanJacobi (x y z : L) (a : dot x y = -1) (b : dot y z = -1)
    (c : dot z x = -1) (hz : x+y+z = 0) :
    mul (factor x y z) (x+y) + mul (factor y z x) (y+z) + mul (factor z x y) (z+x) = 0 := by
  rw [(cyclicSigns x y z).1,(cyclicSigns x y z).2,a,b,c,
    show sgn (-1 + -1) = 1 from by decide,Int.one_mul]
  cases x; cases y; cases z
  simp only [HAdd.hAdd,Add.add,OfNat.ofNat,Zero.zero,mul,L.mk.injEq] at *
  repeat' apply And.intro
  all_goals grind
end G2.Pin
