import G2.Density
import G2.Graph

/-! §10.3, end of "The two restrictions on the graph". Keep L before L*.
The general upper skew block has no effect on the monic Pfaffian. -/
namespace G2.BlockPf
open Lean.Grind
variable {R : Type} [CommRing R]
set_option maxHeartbeats 3000000

/-- Regroup a 2 by 2 array of 3 by 3 matrices in consecutive pairs
without permuting any row or column. -/
def regroup (A B C D : Coord.M R) : Density.B R :=
  ⟨⟨A.1.1,A.1.2.1,A.2.1.1,A.2.1.2.1⟩,
   ⟨A.1.2.2,B.1.1,A.2.1.2.2,B.2.1.1⟩,
   ⟨B.1.2.1,B.1.2.2,B.2.1.2.1,B.2.1.2.2⟩,
   ⟨A.2.2.1,A.2.2.2.1,C.1.1,C.1.2.1⟩,
   ⟨A.2.2.2.2,B.2.2.1,C.1.2.2,D.1.1⟩,
   ⟨B.2.2.2.1,B.2.2.2.2,D.1.2.1,D.1.2.2⟩,
   ⟨C.2.1.1,C.2.1.2.1,C.2.2.1,C.2.2.2.1⟩,
   ⟨C.2.1.2.2,D.2.1.1,C.2.2.2.2,D.2.2.1⟩,
   ⟨D.2.1.2.1,D.2.1.2.2,D.2.2.2.1,D.2.2.2.2⟩⟩
def scalar (s : R) : Coord.M R := ((s,0,0),(0,s,0),(0,0,s))
def J : Density.B R := regroup (scalar 0) (scalar 1) (scalar (-1)) (scalar 0)
def X (P : Coord.M R) (b : Coord.V R) :=
  regroup P (Coord.alt b) (scalar 0) (Coord.tr3 P)
def test (T : R) (P : Coord.M R) (b : Coord.V R) :=
  let I := regroup (scalar T) (scalar 0) (scalar 0) (scalar T)
  Density.mm J (Density.diff I (X P b))

open G2.Density
attribute [local simp] Semiring.zero_mul Semiring.mul_zero Semiring.one_mul Semiring.mul_one
  AddCommMonoid.zero_add Semiring.add_zero AddCommGroup.neg_zero AddCommGroup.neg_neg

theorem blockPfaffian (P : Coord.M R) (b : Coord.V R) (T : R) :
    pf6 (J : Density.B R) = -1 ∧
    pf6 (test T P b) = pf6 (J : Density.B R) * Coord.det3 (Coord.minus (scalar T) P) := by
  simp [test, J, X, regroup, scalar, mm, dot, diff, mul, add, sub, neg, pf6, pf4,
        Coord.tr3, Coord.alt, Coord.skew, Coord.det3, Coord.minus, Coord.sub]
  all_goals repeat' apply And.intro
  all_goals grind

end G2.BlockPf
