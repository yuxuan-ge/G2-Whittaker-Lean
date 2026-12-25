import G2.AlbertPacketsFull
import G2.CommonGroup
import G2.WeylConjugation
import G2.Orientation

/-! The full Albert translation deck under the actual six-factor Weyl word.
All coordinate lines are taken from the octonion/Albert dictionary.
The target is independently selected by the two gradings. -/
namespace G2.Pin.AlbertCoordinates
open G2.Pin G2.Pin.RootGroup G2.Pin.AlbertPackets Lean.Grind
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def incident : List X := offRoots (0,2) ++ offRoots (1,2)
def complement : List X := [diagRoot 0,diagRoot 1] ++ offRoots (0,1)
def sourceDeck := diagRoot 2 :: (incident ++ complement)
def targetDeck := eBeta :: (I ++ G2.Pin.RootGroup.A ++ Roots.extras.map (fun r => (1,lat r)))
def wLit := n r2Lit 1 ++ n r1Lit (-1)
theorem wordLiteral : wA = wLit := by
  rcases weylLiteral with ⟨h1,h2,_,_⟩
  simp [wA,firstW,secondW,wLit,n,h1,h2]

def signedCoordinate (r q : X) : Int :=
  if r.2 == q.2 then r.1*q.1 else 0

def coordinateMatrix (src dst : List X) : List (List Int) :=
  src.map fun r => dst.map (signedCoordinate r)

def movedLit : List X := [(-1,⟨0,0,0,1,1,1,1⟩),
 (1,⟨0,0,0,1,1,1,0⟩),
 (1,⟨1,1,1,2,1,1,1⟩),
 (1,⟨1,2,2,3,2,2,1⟩),
 (1,⟨0,0,-1,0,0,0,0⟩),
 (1,⟨0,0,0,1,0,1,0⟩),
 (-1,⟨0,-1,-1,0,0,0,0⟩),
 (-1,⟨1,1,2,3,2,2,1⟩),
 (1,⟨1,1,1,2,2,1,1⟩),
 (-1,⟨0,0,1,2,2,1,1⟩),
 (1,⟨0,1,1,2,1,1,1⟩),
 (1,⟨1,2,3,4,3,2,2⟩),
 (-1,⟨0,0,0,1,1,0,1⟩),
 (-1,⟨0,0,1,2,1,1,1⟩),
 (1,⟨-1,-1,-1,0,0,0,0⟩),
 (-1,⟨0,1,2,3,2,2,1⟩),
 (1,⟨0,1,1,2,2,1,1⟩),
 (-1,⟨1,1,1,2,1,1,0⟩),
 (-1,⟨0,1,2,3,2,1,1⟩),
 (-1,⟨0,1,1,2,1,1,0⟩),
 (-1,⟨1,1,2,3,2,1,1⟩),
 (-1,⟨1,2,3,4,3,2,1⟩),
 (-1,⟨0,0,0,1,1,0,0⟩),
 (-1,⟨0,0,1,2,1,1,0⟩),
 (-1,⟨0,0,0,1,0,0,0⟩),
 (-1,⟨1,2,3,4,2,2,1⟩),
 (-1,⟨1,2,2,3,2,1,1⟩)]
def srcLit : List X := [(1,⟨0,0,1,1,0,1,0⟩),
 (-1,⟨0,0,1,2,1,1,0⟩),
 (1,⟨1,1,1,1,0,1,0⟩),
 (-1,⟨1,2,3,4,2,2,1⟩),
 (1,⟨0,0,0,0,-1,0,-1⟩),
 (1,⟨0,0,0,1,0,1,0⟩),
 (1,⟨0,-1,-1,-1,-1,0,-1⟩),
 (-1,⟨1,1,2,3,2,2,1⟩),
 (1,⟨1,1,2,2,1,1,0⟩),
 (-1,⟨0,0,1,1,1,1,0⟩),
 (1,⟨0,1,1,1,0,1,0⟩),
 (-1,⟨1,2,3,3,2,2,1⟩),
 (-1,⟨0,0,0,-1,-1,0,-1⟩),
 (1,⟨0,0,0,0,0,1,0⟩),
 (-1,⟨-1,-1,-1,-1,-1,0,-1⟩),
 (-1,⟨0,1,2,3,2,2,1⟩),
 (1,⟨0,1,2,2,1,1,0⟩),
 (-1,⟨1,1,1,2,1,1,0⟩),
 (-1,⟨0,1,1,1,1,1,0⟩),
 (-1,⟨0,1,1,2,1,1,0⟩),
 (-1,⟨1,1,1,1,1,1,0⟩),
 (-1,⟨1,2,3,4,3,2,1⟩),
 (-1,⟨0,0,0,0,0,0,-1⟩),
 (-1,⟨0,0,0,1,1,1,0⟩),
 (-1,⟨0,0,-1,-1,-1,0,-1⟩),
 (-1,⟨1,2,2,3,2,2,1⟩),
 (1,⟨1,2,2,2,1,1,0⟩)]
def dstLit : List X := [(-1,⟨0,0,0,1,1,1,1⟩),
 (1,⟨1,2,3,4,3,2,2⟩),
 (1,⟨1,2,2,3,2,2,1⟩),
 (1,⟨1,1,2,3,2,2,1⟩),
 (1,⟨1,1,1,2,1,1,1⟩),
 (1,⟨1,1,1,2,2,1,1⟩),
 (1,⟨0,1,2,3,2,2,1⟩),
 (1,⟨0,1,1,2,1,1,1⟩),
 (1,⟨0,1,1,2,2,1,1⟩),
 (1,⟨0,0,1,2,1,1,1⟩),
 (1,⟨0,0,1,2,2,1,1⟩),
 (-1,⟨0,0,0,1,1,0,1⟩),
 (-1,⟨-1,-1,-1,0,0,0,0⟩),
 (-1,⟨0,-1,-1,0,0,0,0⟩),
 (-1,⟨0,0,-1,0,0,0,0⟩),
 (1,⟨0,0,0,1,1,1,0⟩),
 (-1,⟨0,0,0,1,0,1,0⟩),
 (1,⟨1,1,1,2,1,1,0⟩),
 (1,⟨0,1,1,2,1,1,0⟩),
 (1,⟨0,0,1,2,1,1,0⟩),
 (1,⟨0,0,0,1,0,0,0⟩),
 (1,⟨0,0,0,1,1,0,0⟩),
 (1,⟨0,1,2,3,2,1,1⟩),
 (1,⟨1,1,2,3,2,1,1⟩),
 (1,⟨1,2,2,3,2,1,1⟩),
 (1,⟨1,2,3,4,3,2,1⟩),
 (1,⟨1,2,3,4,2,2,1⟩)]

theorem literalDecks : sourceDeck = srcLit ∧ targetDeck = dstLit := by decide +kernel

theorem sourceDeckCorrect :
    sourceDeck.length = 27 ∧
    (sourceDeck.map Prod.snd).eraseDups.length = 27 ∧
    Roots.same (sourceDeck.map fun r => geom r.2) (Roots.degree Roots.d 1) = true ∧
    (incident.all fun r => Roots.dot4 (geom r.2) Roots.δ == 4) = true ∧
    (complement.all fun r => Roots.dot4 (geom r.2) Roots.δ == 0) = true := by decide +kernel

theorem targetDeckCorrect :
    targetDeck.length = 27 ∧ (targetDeck.map Prod.snd).eraseDups.length = 27 ∧
    Roots.same (targetDeck.map fun r => geom r.2) (Roots.degree Roots.d' 1) = true := by decide +kernel

def rootTable := srcLit.zip movedLit

def rowCheck (p : X × X) : Bool :=
  equalPoly (wordN wLit [encodeRoot p.1 1 0]) [encodeRoot p.2 1 0]

theorem wordSignedPermutation : rootTable.all rowCheck = true := by
  decide +kernel

theorem imageDegrees :
    ((srcLit.zip movedLit).all fun (r,q) =>
      q.1.natAbs == 1 && geom q.2 == Roots.weyl (geom r.2) &&
      (dstLit.map Prod.snd).contains q.2) = true ∧
    (movedLit.map Prod.snd).eraseDups.length = 27 := by decide +kernel

theorem actualPivot : (rootTable.head? == some (diagRoot 2,eBeta)) = true := by decide +kernel

theorem incidentImage :
    Roots.same ((movedLit.drop 1 |>.take 16).map fun r => geom r.2) Roots.LA = true ∧
    Roots.same ((movedLit.drop 17).map fun r => geom r.2) Roots.extras = true := by
  decide +kernel

theorem determinant27 :
    (Roots.det (coordinateMatrix movedLit dstLit)).natAbs = 1 := by decide +kernel

theorem determinant17 :
    (Roots.det (coordinateMatrix (movedLit.take 17) (dstLit.take 17))).natAbs = 1 := by
  decide +kernel

-- Trace-dual basis (e,f,S1,S2,S3,T1,T2,T3); norm polarization is
-- evaluated directly from the split octonions, not the root signs.
def traceDual (i : Nat) : Nat :=
  ([1,0,5,6,7,2,3,4] : List Nat)[i]?.getD 0
def dualSign (i : Nat) : Int := if i < 2 then 1 else -1
def traceIncident : List X :=
  (List.range 8).map (fun i => times (dualSign i) ((offRoots (0,2))[traceDual i]?.getD zero)) ++
  (List.range 8).map (fun i => times (dualSign i) ((offRoots (1,2))[traceDual i]?.getD zero))

theorem traceDeck :
    ((List.range 8).all fun i => (List.range 8).all fun j =>
      dualSign i * G2.Oct.B (G2.Oct.basis[traceDual i]?.getD G2.Oct.zO)
        (G2.Oct.basis[j]?.getD G2.Oct.zO) == if i == j then 1 else 0) = true := by decide +kernel

def traceMovedLit : List X := movedLit.take 1 ++
  (List.range 8).map (fun i => times (dualSign i) (movedLit[traceDual i+1]?.getD zero)) ++
  (List.range 8).map (fun i => times (dualSign i) (movedLit[traceDual i+9]?.getD zero))

def traceSrcLit : List X := srcLit.take 1 ++
  (List.range 8).map (fun i => times (dualSign i) (srcLit[traceDual i+1]?.getD zero)) ++
  (List.range 8).map (fun i => times (dualSign i) (srcLit[traceDual i+9]?.getD zero))

def traceTable := traceSrcLit.zip traceMovedLit

theorem traceSourceCheck : diagRoot 2 :: traceIncident = traceSrcLit := by decide +kernel

theorem traceWordCheck : traceTable.all rowCheck = true := by decide +kernel

theorem traceCoordinateDet :
    (Roots.det (coordinateMatrix traceMovedLit (dstLit.take 17))).natAbs = 1 := by
  decide +kernel

section Scalar
variable {R : Type} [CommRing R]
local instance albertCoordinateCast : IntCast R := Ring.intCast

theorem encodeValue (v : Slot → R) (r : X) :
    eval v 0 0 [encodeRoot r 1 0] = rootValue v r := by
  simp [encodeRoot,mono,eval,evalTerm,weight,rootValue,Semiring.pow_zero]
  grind

theorem checkedRowValue (v : Slot → R) (p : X × X) (h : rowCheck p = true) :
    rootValue (foldRaw (weylParams R) v) p.1 = rootValue v p.2 := by
  have e := sound v 0 0 _ _ h
  change eval v 0 0 (wordN wLit [encodeRoot p.1 1 0]) =
    eval v 0 0 [encodeRoot p.2 1 0] at e
  rw [← wordLiteral,wordNCorrect,wordFunctional,rawWeyl,encodeValue,encodeValue] at e
  exact e

theorem rawWeylValue (v : Slot → R) (p : X × X) (hp : p ∈ rootTable) :
    rootValue (foldRaw (weylParams R) v) p.1 = rootValue v p.2 :=
  checkedRowValue v p (List.all_eq_true.mp wordSignedPermutation p hp)

theorem traceWeylValue (v : Slot → R) (p : X × X) (hp : p ∈ traceTable) :
    rootValue (foldRaw (weylParams R) v) p.1 = rootValue v p.2 :=
  checkedRowValue v p (List.all_eq_true.mp traceWordCheck p hp)

end Scalar
end G2.Pin.AlbertCoordinates
