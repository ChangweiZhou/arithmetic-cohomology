module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentCartierPointEuler
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineLogEuler

/-!
# Original vertical finite-place Euler increment for actual Cartier 0-cycles

The original arithmetic surface and its exact finite base prime v
are retained. On the genuine proper fibre component C_v, take an
ACTUAL affine Cartier closed subscheme a : Z ⟶ C_v with its true
invertible immersion ideal, and any line sheaf L.

The previous six-term/rank-nullity theorem gives
  χ(C_v,L) − χ(C_v,L(-Z)) = dim_κ H⁰(Z,L|_Z).

The actual general log-absNorm normalization, also proved in the
preceding iteration, turns this into the real-valued finite-place
Euler increment

  (log|H⁰(L)|−log|H¹(L)|)
    − (log|H⁰(L(-Z))|−log|H¹(L(-Z))|)
  = dim_κ H⁰(Z,L|_Z) * log(absNorm v).

Both H¹(C_v,L) and H¹(C_v,L(-Z)) are retained. H¹ of the
finite affine supported Z alone vanishes. The right side is the
actual restriction-space dimension; no independent geometric
degree or RR formula is postulated.

Identifying that dimension with the genuine degree of the
Cartier zero-cycle (independent of the line sheaf), then
moving/dividing enough line bundles by these cycles, is the
remaining nontrivial finite-field RR geometric step.

Source only. Not compiled or kernel checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual logarithmic finite-place Euler variation under an honest
Cartier affine zero-cycle in the literal original C_v. The supported
term is the actual H⁰ on Z and has NOT been replaced by a
postulated degree. -/
theorem originalVerticalComponent_cartierAffineInsertion_logEuler
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (hI : LocallyRankOne (immersionIdealSheaf a))
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let p := originalVerticalComponentToResidueField C x v hx
    let B := twistDown a L
    (Real.log (Nat.card (HR (baseHom p) L 0)) -
        Real.log (Nat.card (HR (baseHom p) L 1))) -
      (Real.log (Nat.card (HR (baseHom p) B 0)) -
        Real.log (Nat.card (HR (baseHom p) B 1))) =
      (Module.finrank k (HR (baseHom p) (restrictQuot a L) 0) : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  let B := twistDown a L
  have hB : LocallyRankOne B :=
    locallyRankOne_twistDown a L hI hL
  have hLlog := originalVerticalComponent_anyLine_logEuler_absNorm
    C x v hx L hL
  have hBlog := originalVerticalComponent_anyLine_logEuler_absNorm
    C x v hx B hB
  have hEuler := originalVerticalComponent_cartierAffineInsertion_euler
    C x v hx Z a hI L hL
  have hRank :
      ((Module.finrank k (HR (baseHom p) L 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) L 1) : ℤ)) =
      ((Module.finrank k (HR (baseHom p) B 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) B 1) : ℤ)) +
      (Module.finrank k (HR (baseHom p) (restrictQuot a L) 0) : ℤ) := by
    simpa only [originalVerticalComponent_anyLine_eulerDimension] using hEuler
  have hReal := congrArg (fun z : ℤ => (z : ℝ)) hRank
  push_cast at hReal
  rw [hLlog, hBlog]
  calc
    _ =
      (((Module.finrank k (HR (baseHom p) L 0) : ℝ) -
            (Module.finrank k (HR (baseHom p) L 1) : ℝ)) -
        ((Module.finrank k (HR (baseHom p) B 0) : ℝ) -
            (Module.finrank k (HR (baseHom p) B 1) : ℝ))) *
        Real.log (Ideal.absNorm v.asIdeal) := by ring
    _ = (Module.finrank k (HR (baseHom p) (restrictQuot a L) 0) : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal) := by
      congr 1
      linarith

end ArithCoh.Faltings.Calculus
