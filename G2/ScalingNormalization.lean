import G2.ChartNormalization
import G2.GraphCoordinates

/-! Algebraic powers entering the Fourier change of variables, and the
independent symplectic coordinate map X=-J_W Z. No analytic Fourier or
Haar measure theorem is postulated here. -/
namespace G2.ScalingNormalization
open Lean.Grind G2.ExteriorDet
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {R : Type} [CommRing R]

def diagonal (a : R) : G2.ExteriorDet.Mat R := fun i j => if i = j then a else 0

theorem diagonalDet (a : R) (n : Nat) : determinant n (diagonal a) = a^n := by
  induction n with
  | zero => simp [determinant,Semiring.pow_zero]
  | succ n ih =>
    have h : minor (diagonal a) 0 = diagonal a := by
      funext i j
      simp [minor,diagonal]
    rw [determinant,h,ih,sum_zero]
    · simp [diagonal,Semiring.pow_succ]
      grind
    · intro i hi
      have he : 0 ≠ i+1 := by omega
      simp [diagonal,he,Semiring.mul_zero,Semiring.zero_mul]

theorem negativeScale16 (a : R) : determinant 16 (diagonal (-a)) = a^16 := by
  rw [diagonalDet]
  grind only

theorem inverseScale5 (a b : R) (hab : a*b=1) :
    determinant 5 (diagonal a) * determinant 5 (diagonal b) = 1 := by
  rw [diagonalDet,diagonalDet]
  grind only

theorem chartDet17 (q : G2.Oct.O R) :
    determinant 17 (G2.ChartNormalization.matY q) = 1 ∧
    determinant 17 (G2.ChartNormalization.matZ q) = 1 := by
  open G2.ChartNormalization in
  constructor <;> apply det_lower <;> constructor
  · intro i hi
    rw [G2.ChartNormalization.noChangeUpperY _ _ _ (by omega) (by omega),
      G2.ChartNormalization.readColumn _ _ (by omega)]
    simp [G2.ChartNormalization.kr]
  · intro i j hi hj
    rw [G2.ChartNormalization.noChangeUpperY _ _ _ (by omega) (by omega),
      G2.ChartNormalization.readColumn _ _ (by omega)]
    simp [G2.ChartNormalization.kr,Nat.ne_of_lt hi]
  · intro i hi
    rw [G2.ChartNormalization.noChangeUpperZ _ _ _ (by omega) (by omega),
      G2.ChartNormalization.readColumn _ _ (by omega)]
    simp [G2.ChartNormalization.kr]
  · intro i j hi hj
    rw [G2.ChartNormalization.noChangeUpperZ _ _ _ (by omega) (by omega),
      G2.ChartNormalization.readColumn _ _ (by omega)]
    simp [G2.ChartNormalization.kr,Nat.ne_of_lt hi]

/-- Independent alternating entries exactly as labeled in Spin.graph. -/
abbrev Six := Fin 6
def alt (z : Nat → R) (i j : Six) : R :=
  if i < j then z (G2.Spin.label (i.val,j.val)) else
  if j < i then -z (G2.Spin.label (j.val,i.val)) else 0

def partner (i : Six) : Six :=
  if h : i.val < 3 then ⟨i.val+3,by omega⟩ else ⟨i.val-3,by omega⟩

def sign (i : Six) : R := if i.val < 3 then 1 else -1

theorem partnerInv : ∀ i : Six, partner (partner i) = i := by
  decide +kernel

theorem signPartner (i : Six) : sign (partner i) = -(sign i : R) := by
  unfold partner sign
  split <;> split <;> first | omega | rfl | (simp_all; grind)

theorem signSquare (i : Six) : sign i * (sign i : R) = 1 := by
  unfold sign
  split <;> grind

theorem altSkew (z : Nat → R) (i j : Six) : alt z j i = -alt z i j := by
  unfold alt
  by_cases hi : i < j
  · have hj : ¬j<i := by
      intro h
      change j.val < i.val at h
      change i.val < j.val at hi
      omega
    simp [hi,hj]
  · by_cases hj : j < i
    · simp [hi,hj]
      grind
    · simp [hi,hj]
      grind

def graphX (z : Nat → R) (i j : Six) : R := -sign i * alt z (partner i) j
def leftJ (X : Six → Six → R) (i j : Six) : R := sign i * X (partner i) j
def rightJTranspose (X : Six → Six → R) (i j : Six) : R := -sign j * X (partner j) i

theorem graphCoordinateInverse (z : Nat → R) (i j : Six) :
    leftJ (graphX z) i j = alt z i j := by
  unfold leftJ graphX
  rw [partnerInv,signPartner]
  have h := signSquare (R:=R) i
  grind

theorem graphSelfAdjoint (z : Nat → R) (i j : Six) :
    leftJ (graphX z) i j = rightJTranspose (graphX z) i j := by
  rw [graphCoordinateInverse]
  unfold rightJTranspose graphX
  rw [partnerInv,signPartner,altSkew z i j]
  have h := signSquare (R:=R) j
  grind

theorem recoverEntries (z : Nat → R) (i j : Six) (h : i < j) :
    leftJ (graphX z) i j = z (G2.Spin.label (i.val,j.val)) := by
  rw [graphCoordinateInverse]
  simp [alt,h]

end G2.ScalingNormalization
