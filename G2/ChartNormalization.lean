import G2.Frame
import G2.ExteriorDet
import G2.Roots

/-! Integral algebra behind the chart-measure normalizations. The statements
check the actual pivot translations and their determinants; weights and
powers are formal character identities, not assertions about Haar measures. -/
namespace G2.ChartNormalization
open Lean.Grind G2.Oct
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

variable {R : Type} [CommRing R]

structure Point (R : Type) where
  a : R
  y : O R
  z : O R
  x : O R
  a1 : R
  a2 : R
  deriving DecidableEq, Repr

def chart (a u : R) (y z : O R) : Point R :=
  ⟨a,y,z,sc u (mul (cj y) (cj z)),u*norm y,u*norm z⟩

def moveY (q : O R) (p : Point R) : Point R :=
  ⟨p.a,add p.y (sc p.a q),p.z,add p.x (mul (cj q) (cj p.z)),
   p.a1+B q p.y+p.a*norm q,p.a2⟩

def moveZ (q : O R) (p : Point R) : Point R :=
  ⟨p.a,p.y,add p.z (sc p.a q),add p.x (mul (cj p.y) (cj q)),
   p.a1,p.a2+B q p.z+p.a*norm q⟩

theorem chartMoveY (a u : R) (y z q : O R) (h : u*a = 1) :
    moveY q (chart a u y z) = chart a u (add y (sc a q)) z := by
  simp only [moveY,chart,add,sc,mul,cj,B,tr,norm,Point.mk.injEq,O.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | grind only

theorem chartMoveZ (a u : R) (y z q : O R) (h : u*a = 1) :
    moveZ q (chart a u y z) = chart a u y (add z (sc a q)) := by
  simp only [moveZ,chart,add,sc,mul,cj,B,tr,norm,Point.mk.injEq,O.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | grind only

theorem moveYInv (p : Point R) (q : O R) :
    moveY (neg q) (moveY q p) = p := by
  rcases p with ⟨a,⟨ya,yb,ys1,ys2,ys3,yt1,yt2,yt3⟩,⟨za,zb,zs1,zs2,zs3,zt1,zt2,zt3⟩,⟨xa,xb,xs1,xs2,xs3,xt1,xt2,xt3⟩,a1,a2⟩
  simp only [moveY,neg,sc,add,mul,cj,B,tr,norm,Point.mk.injEq,O.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | grind only

theorem moveZInv (p : Point R) (q : O R) :
    moveZ (neg q) (moveZ q p) = p := by
  rcases p with ⟨a,⟨ya,yb,ys1,ys2,ys3,yt1,yt2,yt3⟩,⟨za,zb,zs1,zs2,zs3,zt1,zt2,zt3⟩,⟨xa,xb,xs1,xs2,xs3,xt1,xt2,xt3⟩,a1,a2⟩
  simp only [moveZ,neg,sc,add,mul,cj,B,tr,norm,Point.mk.injEq,O.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | grind only

theorem frameToPivot :
    moveZ (neg (T₃ : O R)) (moveY (neg T₂)
      (⟨1,T₂,T₃,S₁,0,0⟩ : Point R)) = ⟨1,zO,zO,zO,0,0⟩ := by
  simp only [moveY,moveZ,T₂,T₃,S₁,zO,neg,sc,add,mul,cj,B,tr,norm,Point.mk.injEq,O.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | grind only

/-- Differential columns in the actual ordered coordinates
(a,y_1..y_8,z_1..z_8,x_1..x_8,a1,a2). -/
def coord (x : O R) (i : Nat) : R :=
  match i with
  | 0 => x.a | 1 => x.b | 2 => x.s₁ | 3 => x.s₂ | 4 => x.s₃
  | 5 => x.t₁ | 6 => x.t₂ | 7 => x.t₃ | _ => 0

def fromCoord (v : Nat → R) : O R :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩

def read (p : Point R) (i : Nat) : R :=
  if i = 0 then p.a else if i < 9 then coord p.y (i-1)
  else if i < 17 then coord p.z (i-9) else if i < 25 then coord p.x (i-17)
  else if i = 25 then p.a1 else if i = 26 then p.a2 else 0

def kr (i j : Nat) : R := if i = j then 1 else 0

def column (j : Nat) : Point R :=
  ⟨kr 0 j,fromCoord (fun i => kr (i+1) j),fromCoord (fun i => kr (i+9) j),
   fromCoord (fun i => kr (i+17) j),kr 25 j,kr 26 j⟩

theorem coordFrom (v : Nat → R) (i : Nat) (h : i < 8) :
    coord (fromCoord v) i = v i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with h|h|h|h|h|h|h|h <;> subst i <;> rfl

theorem readColumn (i j : Nat) (hi : i < 27) :
    read (column j : Point R) i = kr i j := by
  unfold read column
  split
  · rename_i h
    subst i
    rfl
  · split
    · rw [coordFrom _ _ (by omega)]
      congr 1
      omega
    · split
      · rw [coordFrom _ _ (by omega)]
        congr 1
        omega
      · split
        · rw [coordFrom _ _ (by omega)]
          congr 1
          omega
        · split
          · rename_i h
            subst i
            rfl
          · have h : i = 26 := by omega
            subst i
            rfl

theorem colZeroA (j : Nat) (h : j > 0) : (column j : Point R).a = 0 := by
  simp [column,kr,show 0 ≠ j from by omega]
theorem colZeroY (j : Nat) (h : j ≥ 9) : (column j : Point R).y = zO := by
  simp [column,fromCoord,kr,zO] <;> omega
theorem colZeroZ (j : Nat) (h : j ≥ 17) : (column j : Point R).z = zO := by
  simp [column,fromCoord,kr,zO] <;> omega

theorem scZero (x : O R) : sc 0 x = zO := by
  simp [sc,zO,Semiring.zero_mul]
theorem addZero (x : O R) : add x zO = x := by
  cases x
  simp [add,zO,Semiring.add_zero]
theorem cjZero : cj (zO : O R) = zO := by simp [cj,zO,AddCommGroup.neg_zero]
theorem mulZero (x : O R) : mul x zO = zO ∧ mul zO x = zO := by
  simp [mul,zO,Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero,AddCommGroup.sub_eq_add_neg,
   AddCommMonoid.zero_add,AddCommGroup.neg_zero]
theorem Bzero (x : O R) : B x zO = 0 := by
  rw [B,cjZero,(mulZero x).1]
  simp [tr,zO,Semiring.add_zero]

def matY (q : O R) : G2.ExteriorDet.Mat R := fun i j => read (moveY q (column j)) i
def matZ (q : O R) : G2.ExteriorDet.Mat R := fun i j => read (moveZ q (column j)) i

theorem noChangeUpperY (q : O R) (i j : Nat) (hi : i ≤ j) (hj : j < 27) :
    matY q i j = read (column j) i := by
  unfold matY read moveY
  split
  · rfl
  · split
    · rw [colZeroA j (by omega),scZero,addZero]
    · split
      · rfl
      · split
        · rw [colZeroZ j (by omega),cjZero,(mulZero (cj q)).1,addZero]
        · split
          · rw [colZeroY j (by omega),Bzero,colZeroA j (by omega),Semiring.zero_mul,Semiring.add_zero,Semiring.add_zero]
          · rfl

theorem noChangeUpperZ (q : O R) (i j : Nat) (hi : i ≤ j) (hj : j < 27) :
    matZ q i j = read (column j) i := by
  unfold matZ read moveZ
  split
  · rfl
  · split
    · rfl
    · split
      · rw [colZeroA j (by omega),scZero,addZero]
      · split
        · rw [colZeroY j (by omega),cjZero,(mulZero (cj q)).2,addZero]
        · split
          · rfl
          · split
            · rw [colZeroZ j (by omega),Bzero,colZeroA j (by omega),Semiring.zero_mul,Semiring.add_zero,Semiring.add_zero]
            · rfl

theorem translationDet (q : O R) :
    G2.ExteriorDet.determinant 27 (matY q) = 1 ∧
    G2.ExteriorDet.determinant 27 (matZ q) = 1 := by
  constructor <;> apply G2.ExteriorDet.det_lower <;> constructor
  · intro i hi
    rw [noChangeUpperY _ _ _ (by omega) hi,readColumn _ _ hi]
    simp [kr]
  · intro i j hi hj
    rw [noChangeUpperY _ _ _ (by omega) hj,readColumn _ _ (by omega)]
    simp [kr,Nat.ne_of_lt hi]
  · intro i hi
    rw [noChangeUpperZ _ _ _ (by omega) hi,readColumn _ _ hi]
    simp [kr]
  · intro i j hi hj
    rw [noChangeUpperZ _ _ _ (by omega) hj,readColumn _ _ (by omega)]
    simp [kr,Nat.ne_of_lt hi]

/-- Character exponent accounting in the mixed polarization. -/
def oldA := Roots.p4.map Roots.negPair
def newC := Roots.p4.map Roots.γpair

theorem torusWeightAccount :
    Roots.sum Roots.LA + Roots.sc 2 (Roots.sum newC) =
        Roots.sum Roots.LC + Roots.sc 5 Roots.β ∧
    Roots.sum Roots.LA + Roots.sc 2 (Roots.sum newC) =
        Roots.sc 6 Roots.θ + Roots.sc 10 Roots.β ∧
    Roots.sc 6 (Roots.sum (Roots.degree Roots.θ 1)) = Roots.sc 32 (Roots.sc 3 Roots.θ) := by
  decide +kernel

end G2.ChartNormalization
