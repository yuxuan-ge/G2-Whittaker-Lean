import G2.BlockPf
import G2.Bridge

/-! §10.3. Reduced Cayley–Hamilton in the full 15-dimensional self-adjoint
chart. The bottom-left block is still free. The argument does not square
the Pfaffian or invoke a choice of a stable Lagrangian. -/
namespace G2.Pure
open Lean.Grind G2.Coord
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {R : Type} [CommRing R]

abbrev W (S : Type) := V S × V S
def zeroV : V R := (0,0,0)
def zeroW : W R := (zeroV,zeroV)
def act (P : M R) (b c : V R) (x : W R) : W R :=
  (add (mv P x.1) (mv (alt b) x.2), add (mv (alt c) x.1) (mv (tr3 P) x.2))

def traceP (P : M R) := P.1.1+P.2.1.2.1+P.2.2.2.2
def minors (P : M R) :=
  P.1.1*P.2.1.2.1 - P.1.2.1*P.2.1.1 +
  P.1.1*P.2.2.2.2 - P.1.2.2*P.2.2.1 +
  P.2.1.2.1*P.2.2.2.2 - P.2.1.2.2*P.2.2.2.1
def quad (P : M R) (b c : V R) := minors P + dot b c
def Xfull (P : M R) (b c : V R) :=
  BlockPf.regroup P (alt b) (alt c) (tr3 P)
def pencil (P : M R) (b c : V R) (T : R) :=
  let I := BlockPf.regroup (BlockPf.scalar T) (BlockPf.scalar 0)
          (BlockPf.scalar 0) (BlockPf.scalar T)
  Density.mm BlockPf.J (Density.diff I (Xfull P b c))
def cubic (P : M R) (b c : V R) :=
  -Density.pf6 (BlockPf.regroup (alt c) (tr3 P) (minus (BlockPf.scalar 0) P)
    (minus (BlockPf.scalar 0) (alt b)))
def charPoly (u v w T : R) := T^3 - u*T^2 + v*T - w
/-- Equality to the vacuum *coefficient by coefficient* in decreasing order
    after cancelling the common leading unit. -/
def moments (P : M R) (b c : V R) : Prop :=
  traceP P = 0 ∧ quad P b c = 0 ∧ cubic P b c = 0

attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

theorem pfPencil (P : M R) (b c : V R) (T : R) :
    Density.pf6 (pencil P b c T) = Density.pf6 (BlockPf.J : Density.B R) *
      charPoly (traceP P) (quad P b c) (cubic P b c) T := by
  simp [pencil,Xfull,BlockPf.regroup,BlockPf.J,BlockPf.scalar,Density.mm,Density.diff,
    Density.dot,Density.mul,Density.add,Density.neg,Density.sub,Density.pf6,Density.pf4,
    charPoly,traceP,quad,minors,dot,cubic,alt,skew,tr3,minus,sub]
  grind

theorem polynomialTest (P : M R) (b c : V R) (no2 : ∀ x : R, x+x=0 → x=0) :
    (∀ T : R, Density.pf6 (pencil P b c T) = Density.pf6 (BlockPf.J : Density.B R) * T^3)
      ↔ moments P b c := by
  have hJ : Density.pf6 (BlockPf.J : Density.B R) = -1 :=
    (BlockPf.blockPfaffian P b 0).1
  simp only [pfPencil,hJ,moments,charPoly]
  generalize traceP P = u
  generalize quad P b c = v
  generalize cubic P b c = w
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm := h (-1)
    have hu := no2 u (by grind)
    grind
  · rintro ⟨rfl,rfl,rfl⟩ T
    grind

def combine (u v w : R) (x y z : V R) :=
  add (sub (smul u x) (smul v y)) (smul w z)

/-- The reduced cubic kills every column, even before the D⁺ test. -/
theorem reducedCH (P : M R) (b c : V R) (x : W R) :
    let y := act P b c x
    let z := act P b c y
    let f := combine (traceP P) (quad P b c) (cubic P b c)
    act P b c z = (f z.1 y.1 x.1, f z.2 y.2 x.2) := by
  simp only [act,combine,traceP,quad,minors,cubic,BlockPf.regroup,BlockPf.scalar,
     Density.pf6,Density.pf4,minus,alt,skew,add,sub,smul,mv,dot,tr3,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

theorem cubeZero (P : M R) (b c : V R) (h : moments P b c) (x : W R) :
    act P b c (act P b c (act P b c x)) = zeroW := by
  have he := reducedCH P b c x
  simp only [h.1,h.2.1,h.2.2] at he
  rw [he]
  simp [combine,add,sub,smul,zeroW,zeroV]
  all_goals grind

/-- The upper triangular specialization, coupled to the original R1 Pfaffian. -/
theorem blockCoefficients (P : M R) (b : V R) (T : R) :
    pencil P b zeroV T = BlockPf.test T P b ∧
    Density.pf6 (pencil P b zeroV T) =
      Density.pf6 (BlockPf.J : Density.B R) * det3 (minus (BlockPf.scalar T) P) ∧
    quad P b zeroV = minors P ∧ cubic P b zeroV = det3 P ∧
    det3 (minus (BlockPf.scalar T) P) = charPoly (traceP P) (minors P) (det3 P) T := by
  have ha : alt (zeroV : V R) = BlockPf.scalar 0 := by
    simp [zeroV,alt,skew,BlockPf.scalar]
  have he : pencil P b zeroV T = BlockPf.test T P b := by
    unfold pencil Xfull
    rw [ha]
    rfl
  refine ⟨he,he.symm ▸ (BlockPf.blockPfaffian P b T).2, ?_⟩
  simp [cubic,quad,zeroV,dot,BlockPf.regroup,BlockPf.scalar,Density.pf6,Density.pf4,
    det3,minus,sub,tr3,charPoly,traceP,minors,alt,skew]
  all_goals repeat' apply And.intro
  all_goals grind

theorem cayley3 (P : M R) (x : V R) :
    actionPow P 3 x = combine (traceP P) (minors P) (det3 P) (mv P (mv P x)) (mv P x) x := by
  simp only [actionPow,combine,traceP,minors,det3,add,sub,smul,mv,dot,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind (splits := 0)

theorem blockCube (P : M R) (b : V R) (hm : moments P b zeroV) (x : V R) :
    actionPow P 3 x = zeroV := by
  obtain ⟨_,_,h₂,h₃,_⟩ := blockCoefficients P b 0
  rw [cayley3,← h₂,← h₃,hm.1,hm.2.1,hm.2.2]
  simp [combine,add,sub,smul,zeroV]
  all_goals grind

theorem sliceFromMoments {K : Type} [Field K] (P : M K) (b : V K)
    (hm : moments P b zeroV) :
    (killsKernel P ∧ (∀ a d t, orbitShift P.1.2.1 1 a d t = 0 → linearChi a d t = 0))
      ↔ ∃ r, P = sliceP 1 r 1 := by
  exact twoTests P ⟨3,blockCube P b hm⟩

end G2.Pure
