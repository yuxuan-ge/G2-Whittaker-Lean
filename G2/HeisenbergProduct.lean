import G2.CommonGroup
/-! Normal-ordered product law of the 22 signed root directions.
The 11 common directions are spectators; the 5+5 directions form
the paired Heisenberg block with one additional beta center. -/
namespace G2.Pin.RootGroup
open G2.Pin Lean.Grind
noncomputable section
variable {R : Type} [CommRing R]

def normalAct (f : X → R) (x y : G2.Spin.Five R) (z : R) (v : Coord R) :=
  aF x (cF y (iF f (zF z v)))

/-- Full multi-parameter product formula: the only correction is
the scalar dot product of the crossed A'/C' parameters. -/
theorem normalMultiply (f g : X → R) (x y a b : G2.Spin.Five R) (z w : R) (v : Coord R) :
    normalAct g a b w (normalAct f x y z v) =
      normalAct (fun r => f r+g r) (fiveAdd x a) (fiveAdd y b)
        (z+w+G2.Spin.dot x b) v := by
  unfold normalAct
  rw [zAF,zCF,iZF,← iAF,← iCF,iFAdd,zFAdd,exchangeF]
  rw [zCF,iZF,zFAdd,cFAdd,aFAdd]

def zeroFive : G2.Spin.Five R := (0,0,0,0,0)
def negFive (x : G2.Spin.Five R) : G2.Spin.Five R :=
  (-x.1,-x.2.1,-x.2.2.1,-x.2.2.2.1,-x.2.2.2.2)

theorem foldZero (L : List X) (v : Coord R) :
    foldF (L.map fun r => (r, (0:R))) v = v := by
  induction L generalizing v with
  | nil => rfl
  | cons r rs ih =>
    change foldF (rs.map fun r => (r,(0:R))) (actF r 0 v) = v
    rw [rootFZero,ih]

theorem aFZero (v : Coord R) : aF zeroFive v = v := by
  unfold aF az aWord pairRows zeroFive
  simp only [List.map_cons,List.map_nil,foldF,List.foldl_cons,List.foldl_nil,rootFZero]
theorem cFZero (v : Coord R) : cF zeroFive v = v := by
  unfold cF cz cWord pairRows zeroFive
  simp only [List.map_cons,List.map_nil,foldF,List.foldl_cons,List.foldl_nil,rootFZero]
theorem iFZero (v : Coord R) : iF (fun _ => 0) v = v := foldZero I v
theorem normalIdentity (v : Coord R) : normalAct (fun _ => 0) zeroFive zeroFive 0 v = v := by
  unfold normalAct zF
  rw [rootFZero,iFZero,cFZero,aFZero]

theorem fiveCancel (x : G2.Spin.Five R) :
    fiveAdd x (negFive x) = zeroFive ∧ fiveAdd (negFive x) x = zeroFive := by
  simp only [fiveAdd,negFive,zeroFive,Prod.mk.injEq]
  repeat' apply And.intro
  all_goals grind
theorem dotNeg (x y : G2.Spin.Five R) :
    G2.Spin.dot x (negFive y) = -G2.Spin.dot x y ∧
    G2.Spin.dot (negFive x) y = -G2.Spin.dot x y := by
  unfold G2.Spin.dot negFive
  constructor <;> grind

theorem normalInverse (f : X → R) (x y : G2.Spin.Five R) (z : R) (v : Coord R) :
    normalAct (fun r => -f r) (negFive x) (negFive y) (-z+G2.Spin.dot x y)
      (normalAct f x y z v) = v ∧
    normalAct f x y z (normalAct (fun r => -f r) (negFive x) (negFive y)
      (-z+G2.Spin.dot x y) v) = v := by
  rw [normalMultiply,normalMultiply,(fiveCancel x).1,(fiveCancel y).1,
    (fiveCancel x).2,(fiveCancel y).2,(dotNeg x y).1,(dotNeg x y).2]
  rw [show (fun r => f r + -f r) = (fun _ => (0:R)) from funext (fun _ => by grind),
    show (fun r => -f r + f r) = (fun _ => (0:R)) from funext (fun _ => by grind)]
  have h₁ : z+(-z+G2.Spin.dot x y)+ -G2.Spin.dot x y = 0 := by grind
  have h₂ : -z+G2.Spin.dot x y+z+ -G2.Spin.dot x y = 0 := by grind
  rw [h₁,h₂,normalIdentity]
  exact ⟨rfl,rfl⟩

/-- A direct corollary in the order used when exchanging Fourier
integrals: central phase for the complete commutator. -/
theorem fiveCommutator (x y : G2.Spin.Five R) (v : Coord R) :
    cF (negFive y) (aF (negFive x) (cF y (aF x v))) =
      zF (G2.Spin.dot x y) v := by
  rw [exchangeF x y v,aFAdd,(fiveCancel x).1,aFZero,cFAdd,(fiveCancel y).1,cFZero]

end
end G2.Pin.RootGroup
