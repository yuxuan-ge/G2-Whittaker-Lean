import G2.WeylConjugation
import G2.Frequency
import G2.Orientation

/-! Actual 15-parameter graph frequency. Independently expand the inverse
opposite-pair root word in pinned adjoint coordinates; compare its central
frequency with the exterior polynomial exp(-J_W X), on all 32 root lines. -/
namespace G2.Pin.GraphCoordinates
open G2.Pin G2.Spin Lean.Grind
open G2.Pin.RootGroup (Slot first second transposeAct lin)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

abbrev Term := (Slot × Int) × List Nat
abbrev Polynomial := List Term

def expand (p : Pair) (m : Term) : Polynomial :=
  let ((s,c),vs) := m
  let r := opp (U p)
  m :: (first r s).map (fun (q,k) => ((q,-c*k),orderVars (label p :: vs))) ++
    (second r s).map (fun (q,k) => ((q,c*k),orderVars (label p :: label p :: vs)))

def step (p : Pair) (P : Polynomial) : Polynomial := P.flatMap (expand p)
def rootWord (L : List Pair) (P : Polynomial) : Polynomial := L.foldr step P

def initial (b : Blade) : Polynomial :=
  [((.root (eImage b).2,(eImage b).1),[])]

/-- The vacuum frequency is -1 on the signed beta basis; beta itself is
minus its raw root slot. -/
def rawFrequency (b : Blade) : G2.Spin.Poly :=
  (rootWord pairs (initial b)).filterMap fun ((s,c),vs) =>
    if s == .root eBeta.2 && c != 0 then some (c,vs) else none

def exteriorFrequency (b : Blade) : G2.Spin.Poly :=
  graph.filterMap fun (q,vs) =>
    let c := pair (eImage b) (dual q)
    if c == 0 then none else some (c,vs)

theorem graphWordColumns : (evens.all fun b =>
    (rawFrequency b).isPerm (exteriorFrequency b)) = true := by decide +kernel

theorem vacuumAndDegreeTwo : rawFrequency vac = [(-1,[])] ∧
    (pairs.all fun p => rawFrequency (up p vac) == [(1,[label p])]) = true := by
  decide +kernel

variable {R : Type} [CommRing R]
local instance graphIntCast : IntCast R := Ring.intCast

def weight (z : Nat → R) (v : Slot → R) (m : Term) : R :=
  (Int.cast m.1.2 : R) * v m.1.1 * monVal z m.2

def evaluate (z : Nat → R) (v : Slot → R) (P : Polynomial) : R :=
  P.foldr (fun m a => weight z v m + a) 0

theorem evaluateAppend (z : Nat → R) (v : Slot → R) (P Q : Polynomial) :
    evaluate z v (P++Q) = evaluate z v P + evaluate z v Q := by
  induction P with
  | nil => simp [evaluate]; grind
  | cons m ms ih =>
    change weight z v m + evaluate z v (ms++Q) = _
    rw [ih]
    change _ = (weight z v m + evaluate z v ms) + evaluate z v Q
    grind

theorem evaluateMap (z : Nat → R) (v : Slot → R) (L : List (Slot × Int))
    (c : Int) (vs : List Nat) :
    evaluate z v (L.map fun (q,k) => ((q,c*k),vs)) =
      (Int.cast c : R) * monVal z vs * lin v L := by
  induction L with
  | nil => simp [evaluate,lin]; grind
  | cons a as ih =>
    rcases a with ⟨q,k⟩
    change weight z v ((q,c*k),vs) + evaluate z v
      (as.map fun (q,k) => ((q,c*k),vs)) = _
    rw [ih]
    simp only [weight,lin,List.foldr_cons,Ring.intCast_mul]
    grind

theorem expandEval (z : Nat → R) (v : Slot → R) (p : Pair) (m : Term) :
    evaluate z v (expand p m) =
      weight z (transposeAct (opp (U p)) (-z (label p)) v) m := by
  rcases m with ⟨⟨s,c⟩,vs⟩
  change evaluate z v ([((s,c),vs)] ++
    (first (opp (U p)) s).map (fun (q,k) => ((q,-c*k),orderVars (label p :: vs))) ++
    (second (opp (U p)) s).map (fun (q,k) => ((q,c*k),orderVars (label p :: label p :: vs)))) = _
  rw [evaluateAppend,evaluateAppend,evaluateMap,evaluateMap]
  rw [monPerm z (orderPerm _),monPerm z (orderPerm _)]
  simp only [evaluate,List.foldr_cons,List.foldr_nil,weight,monVal,transposeAct,Ring.intCast_neg]
  grind

theorem stepEval (z : Nat → R) (v : Slot → R) (p : Pair) (P : Polynomial) :
    evaluate z v (step p P) = evaluate z (transposeAct (opp (U p)) (-z (label p)) v) P := by
  induction P with
  | nil => rfl
  | cons m ms ih =>
    change evaluate z v (expand p m ++ step p ms) = _
    rw [evaluateAppend,expandEval,ih]
    rfl

def acted (z : Nat → R) (L : List Pair) (v : Slot → R) :=
  L.foldl (fun f p => transposeAct (opp (U p)) (-z (label p)) f) v

theorem wordEval (z : Nat → R) (v : Slot → R) (L : List Pair) (P : Polynomial) :
    evaluate z v (rootWord L P) = evaluate z (acted z L v) P := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih =>
    change evaluate z v (step p (rootWord ps P)) = _
    rw [stepEval,ih]
    rfl

def vacuumFunctional (R : Type) [CommRing R] (s : Slot) : R :=
  if s == .root eBeta.2 then 1 else 0

theorem vacuumProjection (z : Nat → R) (P : Polynomial) :
    evaluate z (vacuumFunctional R) P =
      evalPoly z (P.filterMap fun ((s,c),vs) =>
        if s == .root eBeta.2 && c != 0 then some (c,vs) else none) := by
  induction P with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨⟨s,c⟩,vs⟩
    simp only [evaluate,List.foldr_cons,List.filterMap_cons,weight] at *
    rw [ih]
    unfold vacuumFunctional
    by_cases hs : s == .root eBeta.2
    · by_cases hc : c = 0
      · simp [hs,hc,evalPoly]
        grind
      · simp [hs,hc,evalPoly,evalMono,monVal]
        grind
    · simp [hs,evalPoly]
      grind

/-- The graph character really is the pullback of the vacuum by the
15 independently parametrized pinned negative root groups, not just
a formal exterior candidate. Each coordinate is checked. -/
theorem graphCharacter (z : Nat → R) (b : Blade) (hb : b ∈ evens) :
    (Int.cast (eImage b).1 : R) *
      acted z pairs (vacuumFunctional R) (.root (eImage b).2) =
      evalPoly z (exteriorFrequency b) := by
  have h := List.isPerm_iff.mp (List.all_eq_true.mp graphWordColumns b hb)
  have h1 := permEval z h
  change evalPoly z (rawFrequency b) = _ at h1
  unfold rawFrequency at h1
  rw [← vacuumProjection,wordEval] at h1
  simp only [initial,evaluate,List.foldr_cons,List.foldr_nil,weight,monVal] at h1
  grind

end G2.Pin.GraphCoordinates
