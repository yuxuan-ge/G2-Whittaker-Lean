import G2.Deriv

/-! The frame differential in Lemma 11.1. -/
namespace G2.Oct
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {R : Type} [CommRing R]

/-- At a₃=1 the linear term of its inverse in the direction s is -s. -/
theorem inverseJet (t s : R) :
    (1+t*s)*(1-t*s) = 1 - t*t*(s*s) := by grind only

/-- Expansion of the two norm entries in the Schur chart using the
    inverse mod t². The linear term is the polar pairing. -/
theorem normJet (t s : R) (q h : O R) (hn : norm q = 0) :
    (1-t*s) * norm (add q (sc t h)) =
    t * B q h + t*t * (norm h - s * B q h - t*s*norm h) := by
  have hb : B q (sc t h) = t * B q h := by
    simp only [B, tr, cj, mul, sc]
    grind only
  rw [polarization, normScale, hn] at hb
  grind only

/-- Mixed entry x = a₃⁻¹ (bar y)(bar z).
    Use the trace of the product, without an extra factor of 2. -/
def mixed (y z : O R) : R := tr (mul (cj y) (cj z))
def mixedLinear (y z : O R) : R := mixed y T₃ + mixed T₂ z

theorem mixedJet (t s : R) (y z : O R) :
    (1-t*s) * mixed (add T₂ (sc t y)) (add T₃ (sc t z)) =
    t * mixedLinear y z +
      t*t * (mixed y z - s * mixedLinear y z - t*s*mixed y z) := by
  simp only [mixedLinear, mixed, T₂, T₃, tr, mul, cj, sc, add]
  grind only

theorem traceJet (t : R) (q h : O R) :
    tr (add q (sc t h)) = tr q + t * tr h := by
  simp only [tr, add, sc]
  grind only

theorem frameConstants :
    norm (T₂ : O R) = 0 ∧ norm (T₃ : O R) = 0 ∧
    tr (T₂ : O R) = 0 ∧ tr (T₃ : O R) = 0 ∧ mixed (T₂ : O R) T₃ = 0 := by
  simp only [norm, tr, mixed, mul, cj, T₂, T₃]
  repeat' apply And.intro
  all_goals grind only

def dmu (s : R) (y z : O R) : List R :=
  [B T₂ y, B T₃ z, s, mixedLinear y z, tr y, tr z]

theorem dmuFormula (s : R) (y z : O R) :
    dmu s y z = [-y.s₂, -z.s₃, s, y.s₃ + z.s₂, y.a+y.b, z.a+z.b] := by
  simp only [dmu, mixedLinear, mixed, B, tr, mul, cj, T₂, T₃, List.cons.injEq]
  repeat' apply And.intro
  all_goals grind only

abbrev Tangent := Int × O Int × O Int

def transverse : List Tangent :=
  [(0,neg S₂,zO), (0,zO,neg S₃), (1,zO,zO), (0,S₃,zO), (0,e,zO), (0,zO,e)]

/-- Two trace-zero diagonal cocharacters. -/
def H (i j : Nat) (x : O Int) : O Int := add (E i i x) (neg (E j j x))

/-- For each infinitesimal operator take its two moving columns at T₂,T₃.
    Orbit directions are given for the action. Inverting the action
    negates its eleven tangent columns. -/
def orbitOps : List (O Int → O Int) :=
  [H 1 2, H 2 3, E 2 1, E 2 3, E 3 1, E 3 2, D 2, D 3, D' 1, D' 2, D' 3]

def orbit : List Tangent := orbitOps.map fun op => (0,op T₂,op T₃)

def imageD (v : Tangent) := dmu v.1 v.2.1 v.2.2

def coords (x : O Int) := [x.a,x.b,x.s₁,x.s₂,x.s₃,x.t₁,x.t₂,x.t₃]
def flat (v : Tangent) := v.1 :: (coords v.2.1 ++ coords v.2.2)

def tangentTranspose := (transverse ++ orbit).map flat

theorem transverseIdentity : transverse.map imageD =
    [[1,0,0,0,0,0], [0,1,0,0,0,0], [0,0,1,0,0,0],
     [0,0,0,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]] := by decide +kernel

theorem orbitKernel : orbit.map imageD = List.replicate 11 [0,0,0,0,0,0] := by
  decide +kernel

theorem shortColumns : orbit.drop 8 =
    [(0,neg S₃,S₂), (0,zO,neg S₁), (0,S₁,zO)] := by decide +kernel

theorem frameUnimodular : tangentTranspose.length = 17 ∧
    det tangentTranspose = -1 := by
  decide +kernel

def inverseOrbit : List Tangent :=
  orbit.map fun v => (-v.1, neg v.2.1, neg v.2.2)

theorem inverseFrameUnimodular : det ((transverse ++ inverseOrbit).map flat) = 1 := by
  decide +kernel

end G2.Oct
