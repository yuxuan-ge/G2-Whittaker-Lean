import G2.PureRank

/-! Construction, uniqueness, and normalization at arbitrary nonzero
leading coefficient for the graph model in (A.6). -/
namespace G2.Build
open Lean.Grind G2.Coord G2.Entry
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable {K : Type} [Field K]

def unpack (x : Rank.Arr 6 K) : Col K := ((x 0,x 1,x 2),(x 3,x 4,x 5))
def mix (x y : Col K) (t : K) : Col K :=
  (add x.1 (smul t y.1),add x.2 (smul t y.2))

omit [Field K] in
theorem packBack (x : Rank.Arr 6 K) : Rank.pack (unpack x) = x := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl

theorem packMix (x y : Col K) (t : K) :
    Rank.pack (mix x y t) = Rank.sum (Rank.pack x) (Rank.pack y) t := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl

theorem linearApp (A : Mat K) :
    Rank.linear (fun x => Rank.pack (app A (unpack x))) := by
  intro x y t i
  have he : app A (unpack (Rank.sum x y t)) = mix (app A (unpack x)) (app A (unpack y)) t := by
    simp only [app,unpack,Rank.sum,mix,mv,dot,smul,add,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals grind (splits := 0)
  simp only [he,packMix]
  rfl

/-- In coefficient order JX. The two-form evaluates with transposed
    arguments, hence has matrix -JX on the isotropic locus. -/
def carrier (A : Mat K) : Mat K := ⟨A.c,A.d,minusM A.p,minusM A.b⟩
def formOf (A : Mat K) : Even K :=
  let g := fun x y => dot6 (app (carrier A) x) y
  ⟨carrier A,pfFour g,pfSix g⟩

theorem doubleMinus (P : M K) : minusM (minusM P) = P := by
  rcases P with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  simp only [minusM,smul,Prod.mk.injEq]
  grind

theorem readForm (A : Mat K) : readX (formOf A) = A := by
  simp only [readX,formOf,carrier,doubleMinus]

theorem uniqueForm (F : Even K) (h : Rank.pure F) : formOf (readX F) = F := by
  have hd := (coefficients F).mp (Rank.projects F h)
  have hc : carrier (readX F) = F.coeff := by
    simp only [carrier,readX,doubleMinus]
  unfold formOf
  rw [hc]
  change Even.mk F.coeff (pfFour (f2 F)) (pfSix (f2 F)) = F
  rw [← hd.1,← hd.2]

theorem formKernel (A : Mat K) (s y : Col K) :
    ann (formOf A) s y ↔ y = app A s := by
  have h : divided (formOf A) := ⟨rfl,rfl⟩
  rw [exactGraph _ ((coefficients _).mpr h),readForm]

theorem formPure (A : Mat K) : Rank.pure (formOf A) := by
  refine ⟨unpack,fun x => app A (unpack x),?_,linearApp A,?_,?_⟩
  · intro x y t i
    simp only [packBack]
    rfl
  · intro x he _ i
    rw [← packBack x,he]
    unfold Rank.pack
    split <;> rfl
  · intro x
    exact (formKernel _ _ _).mpr rfl

theorem formAlternating (A : Mat K) :
    (∀ u, f2 (formOf A) u u = 0) ↔ isotropic A := by
  simp only [isotropic,fun u => (readTwo (formOf A) u u).2,readForm]

def scaledM (t : K) (A : M K) : M K := (smul t A.1,smul t A.2.1,smul t A.2.2)
def scaled (t : K) (F : Even K) : Even K :=
  let A := F.coeff
  ⟨⟨scaledM t A.p,scaledM t A.b,scaledM t A.c,scaledM t A.d⟩,
    fun s a b c => t*F.f4 s a b c, fun s a b c d e => t*F.f6 s a b c d e⟩

theorem scaledTwo (t : K) (F : Even K) (s a : Col K) :
    f2 (scaled t F) s a = t * f2 F s a := by
  simp only [scaled,scaledM,f2,dot6,app,add,smul,mv,dot]
  grind (splits := 0)

/-- The scalar q is kept separate from the positive even components.
    Only the λ_y ∧ scalar component depends explicitly on q. -/
def rawAnn (q : K) (F : Even K) (s y : Col K) : Prop :=
  (∀ a, f2 F s a + q*lam y a = 0) ∧ (∀ a b c, tri F s y a b c = 0) ∧
  (∀ a b c d e, five F s y a b c d e = 0)
def rawPure (q : K) (F : Even K) : Prop :=
  ∃ a b : Rank.Arr 6 K → Col K,
    Rank.linear (fun x => Rank.pack (a x)) ∧ Rank.linear (fun x => Rank.pack (b x)) ∧
    (∀ x, a x = (z,z) → b x = (z,z) → ∀ i, x i = 0) ∧ (∀ x, rawAnn q F (a x) (b x))

theorem normalizeAnn (q : K) (hq : q ≠ 0) (F : Even K) (s y : Col K) :
    rawAnn q F s y ↔ ann (scaled q⁻¹ F) s y := by
  have hi := Field.mul_inv_cancel hq
  have h3 (a b c : Col K) :
      tri (scaled q⁻¹ F) s y a b c = q⁻¹ * tri F s y a b c := by
    simp only [tri,scaledTwo]
    simp only [scaled]
    grind
  have h5 (a b c d e : Col K) :
      five (scaled q⁻¹ F) s y a b c d e = q⁻¹ * five F s y a b c d e := by
    simp only [five,scaled]
    grind
  unfold rawAnn ann
  simp only [lin,scaledTwo,h3,h5]
  have hz (x : K) : q⁻¹*x = 0 ↔ x = 0 := by grind
  have h1 (x y : K) : x + q*y = 0 ↔ q⁻¹*x + y = 0 := by grind
  simp only [hz,h1]

theorem normalizePure (q : K) (hq : q ≠ 0) (F : Even K) :
    rawPure q F ↔ Rank.pure (scaled q⁻¹ F) := by
  unfold rawPure Rank.pure
  simp only [normalizeAnn q hq]

theorem leadingChart (q : K) (hq : q ≠ 0) (F : Even K)
    (hp : rawPure q F) (ha : ∀ u, f2 F u u = 0) :
    let N := scaled q⁻¹ F
    let A := readX N
    formOf A = N ∧ isotropic A ∧ selfAdjoint A ∧
    (∀ s y, rawAnn q F s y ↔ y = app A s) := by
  have hn := (normalizePure q hq F).mp hp
  have hN := Rank.pureNormalForm _ hn (by intro u; rw [scaledTwo,ha,Semiring.mul_zero])
  exact ⟨uniqueForm _ hn,hN.2.2.1,hN.2.2.2,fun s y => (normalizeAnn q hq F s y).trans (hN.2.1 s y)⟩
end G2.Build
