import G2.PureCubic
import G2.Orientation

/-! A4/B2. Evaluate the universal exterior Pfaffian in the independent
upper entries of JX. Identify coefficients, not just values of polynomials. -/
namespace G2.Pencil
open Lean.Grind G2.Spin G2.Coord
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
variable {R : Type} [CommRing R]

/-- List in the recursion order of pf. It is only a reduction intermediate,
checked below against first-row expansion. -/
def expanded : Poly :=
  [(-1, [0, 0, 0, 2, 16, 30]),
   (1, [0, 0, 0, 2, 17, 24]),
   (1, [0, 0, 2, 23]),
   (-1, [0, 0, 0, 2, 18, 23]),
   (1, [0, 0, 0, 3, 10, 30]),
   (1, [0, 0, 3, 24]),
   (-1, [0, 0, 0, 3, 11, 24]),
   (1, [0, 0, 0, 3, 12, 23]),
   (1, [0, 0, 9, 30]),
   (-1, []),
   (1, [0, 18]),
   (1, [0, 11]),
   (-1, [0, 0, 11, 18]),
   (1, [0, 0, 12, 17]),
   (-1, [0, 0, 0, 4, 9, 30]),
   (1, [0, 4]),
   (-1, [0, 0, 4, 18]),
   (-1, [0, 0, 4, 11]),
   (1, [0, 0, 0, 4, 11, 18]),
   (-1, [0, 0, 0, 4, 12, 17]),
   (1, [0, 0, 0, 5, 9, 24]),
   (1, [0, 0, 5, 10]),
   (-1, [0, 0, 0, 5, 10, 18]),
   (1, [0, 0, 0, 5, 12, 16]),
   (-1, [0, 0, 0, 6, 9, 23]),
   (1, [0, 0, 0, 6, 10, 17]),
   (1, [0, 0, 6, 16]),
   (-1, [0, 0, 0, 6, 11, 16])]

theorem expand : pf true 3 six = expanded := by decide +kernel

/-- Entry 0 stores t, the other variables have label 1+6i+j, i<j.
The four blocks of JX are alt c, Pᵗ, -P, -alt b. -/
def var (P : M R) (b c : V R) (t : R) : Nat → R
  | 0 => t
  | 2 => c.1
  | 3 => c.2.1
  | 4 => P.1.1
  | 5 => P.2.1.1
  | 6 => P.2.2.1
  | 9 => c.2.2
  | 10 => P.1.2.1
  | 11 => P.2.1.2.1
  | 12 => P.2.2.2.1
  | 16 => P.1.2.2
  | 17 => P.2.1.2.2
  | 18 => P.2.2.2.2
  | 23 => -b.1
  | 24 => -b.2.1
  | 30 => -b.2.2
  | _ => 0

theorem upperEntries (P : M R) (b c : V R) (t : R) :
    let z := var P b c t
    let A := Density.mm BlockPf.J (Pure.Xfull P b c)
    pairs.map (fun p => z (label p)) =
      [A.aa.b,A.ab.a,A.ab.b,A.ac.a,A.ac.b,A.ab.c,A.ab.d,A.ac.c,A.ac.d,
       A.bb.b,A.bc.a,A.bc.b,A.bc.c,A.bc.d,A.cc.b] := by
  have ps : pairs.map label = [2,3,4,5,6,9,10,11,12,16,17,18,23,24,30] := by decide +kernel
  change List.map ((var P b c t) ∘ label) pairs = _
  rw [← List.map_map,ps]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,var,Pure.Xfull,BlockPf.J,
    BlockPf.regroup,BlockPf.scalar,Density.mm,Density.dot,Density.add,Density.mul,
    alt,skew,tr3]
  repeat' apply And.intro
  all_goals grind

def byDegree (q : Poly) (n : Nat) := q.filter fun m => m.2.count 0 == n
def read (q : Poly) (P : M R) (b c : V R) (n : Nat) :=
  evalPoly (var P b c 1) (byDegree q n)
theorem permRead (q r : Poly) (h : q.Perm r) (P : M R) (b c : V R) (n : Nat) :
    read q P b c n = read r P b c n :=
  permEval _ (List.Perm.filter _ h)

theorem degree0 (P : M R) (b c : V R) :
    read expanded P b c 0 = (-1 : R) := by
  have h : byDegree expanded 0 = [(-1, [])] := by
    decide +kernel
  rw [read,h]
  simp only [evalPoly,evalMono,List.foldr_cons,List.foldr_nil,var]
  grind

theorem degree1 (P : M R) (b c : V R) :
    read expanded P b c 1 = Pure.traceP P := by
  have h : byDegree expanded 1 = [(1, [0, 18]), (1, [0, 11]), (1, [0, 4])] := by
    decide +kernel
  rw [read,h]
  simp only [evalPoly,evalMono,List.foldr_cons,List.foldr_nil,var,Pure.traceP]
  grind

theorem degree2 (P : M R) (b c : V R) :
    read expanded P b c 2 = -Pure.quad P b c := by
  have h : byDegree expanded 2 = [(1, [0, 0, 2, 23]), (1, [0, 0, 3, 24]), (1, [0, 0, 9, 30]), (-1, [0, 0, 11, 18]), (1, [0, 0, 12, 17]), (-1, [0, 0, 4, 18]), (-1, [0, 0, 4, 11]), (1, [0, 0, 5, 10]), (1, [0, 0, 6, 16])] := by
    decide +kernel
  rw [read,h]
  simp only [evalPoly,evalMono,List.foldr_cons,List.foldr_nil,var,Pure.quad,Pure.minors,Coord.dot]
  grind

theorem degree3 (P : M R) (b c : V R) :
    read expanded P b c 3 = Pure.cubic P b c := by
  have h : byDegree expanded 3 = [(-1, [0, 0, 0, 2, 16, 30]), (1, [0, 0, 0, 2, 17, 24]), (-1, [0, 0, 0, 2, 18, 23]), (1, [0, 0, 0, 3, 10, 30]), (-1, [0, 0, 0, 3, 11, 24]), (1, [0, 0, 0, 3, 12, 23]), (-1, [0, 0, 0, 4, 9, 30]), (1, [0, 0, 0, 4, 11, 18]), (-1, [0, 0, 0, 4, 12, 17]), (1, [0, 0, 0, 5, 9, 24]), (-1, [0, 0, 0, 5, 10, 18]), (1, [0, 0, 0, 5, 12, 16]), (-1, [0, 0, 0, 6, 9, 23]), (1, [0, 0, 0, 6, 10, 17]), (-1, [0, 0, 0, 6, 11, 16])] := by
    decide +kernel
  rw [read,h]
  simp only [evalPoly,evalMono,List.foldr_cons,List.foldr_nil,var,Pure.cubic,BlockPf.regroup,BlockPf.scalar,Density.pf6,Density.pf4,tr3,minus,sub,alt,skew]
  grind
end G2.Pencil
