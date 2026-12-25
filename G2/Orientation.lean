import G2.Roots
import G2.Spin

/-! Compatibility of the finite weights, alternating pairing, and polynomial labels. -/
namespace G2.Spin
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem weightLabels :
    pairs.map (fun (i,j) => (i+1,j+1)) = Roots.pairs ∧
    p4.map (fun (i,j) => (i+1,j+1)) = Roots.p4 ∧
    (List.range 8).all (fun m =>
      Roots.fromF ((bits (B m).2).map (·+1)) == Roots.b ((bits m).map (·+1))) = true ∧
    Roots.same (oddBasis.map (fun a => Roots.fromF ((bits a.2).map (·+1)))) Roots.spin = true := by
  decide +kernel

/-- Direct wedge comparison, with no restriction on complementary supports. -/
def rawTop (a b : Blade) : Int :=
  let k := (bits a.2).length
  let c := (bits a.2).foldr eps b
  if c.2 = 63 then -(parity (k*(k-1)/2)) * a.1 * c.1 else 0

theorem directPairing :
    (oddBasis.all fun a => oddBasis.all fun b => rawTop a b == topPair a b) = true ∧
    ((List.range 8).all fun i => (List.range 8).all fun j =>
      rawTop (B i) (B j) ==
        (if j = 7-i then parity ((bits i).length + 1) else 0)) = true := by
  decide +kernel

theorem labelSeparation : (pairs.map label).length = 15 ∧
    (pairs.map label).eraseDups.length = 15 ∧ 0 ∉ pairs.map label := by decide +kernel

theorem insertPerm (i : Nat) (l : List Nat) : (insertLabel i l).Perm (i::l) := by
  induction l with
  | nil => exact .rfl
  | cons j l ih =>
    rw [insertLabel]
    split
    · exact .rfl
    · exact (List.Perm.cons j ih).trans (List.Perm.swap i j l)

theorem orderPerm (l : List Nat) : (orderVars l).Perm l := by
  induction l with
  | nil => exact .rfl
  | cons j l ih =>
    exact (insertPerm j (orderVars l)).trans (List.Perm.cons j ih)

variable {R : Type} [Lean.Grind.CommRing R]
def monVal (z : Nat → R) (l : List Nat) := l.foldr (fun i v => z i * v) 1
theorem monPerm (z : Nat → R) {l r : List Nat} (h : l.Perm r) :
    monVal z l = monVal z r := by
  unfold monVal
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap => simp only [List.foldr_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem orderedProduct (z : Nat → R) (l r : List Nat) :
    monVal z (orderVars (l++r)) = monVal z l * monVal z r := by
  rw [monPerm z (orderPerm _)]
  induction l with
  | nil => simp only [List.nil_append,monVal,List.foldr_nil]; grind
  | cons i l ih =>
    simp only [monVal,List.cons_append,List.foldr_cons] at *
    rw [ih]
    grind

end G2.Spin
