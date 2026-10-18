module

public import RequestProject.Mumford.OriginalS6DivisorHeightOneGenericTensor

/-!
# Literal original S6 H0 generators survive local Cartier norm transport

The original global determinant ideals Q1, Q2 are built using
`canLattice (O_K) K H0`, whose generator for an ACTUAL original
H0-section h is `1 tensor h`. Comparing local exterior
determinants with these ideals requires a normalization on these
SAME literal generators, not only abstract isomorphism of the
generic vector spaces.

The preceding constructed maps
  originalOmegaLocalCoeffGenericToS6H0,
  originalOmegaSquaredLocalCoeffGenericToS6H0
are composites of the genuine H0-to-local Cartier-algebra section
equivalences, actual base change, tensor cancellation and the
original O_K-compatible fraction-field equivalence.

Here we prove their normalization on each original S6 H0 section:

  (1 tensor e_v(1 tensor h)) |-> 1 tensor h

both for original omega|E and original omega²|E. These are
equalities in the actual tensor modules, not equalities of
Picard classes and not assertions about arbitrarily chosen
generic bases. The two original geometric H0 sections are kept
unchanged by the local comparison.

This is a concrete determinant-generator compatibility step in
G1.8. Still open: extend this identification to the correct
R_v-lattice (including all local combinations), take the
top exterior determinant relative to the ORIGINAL global S6
reference bases, and prove exact equality of fractional
determinant ideals / normalized local norm maps.

UNCOMPILED source candidate. No Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance : v.asIdeal.IsPrime := v.isPrime

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Original omega S6 H0: start with the ACTUAL original geometric
quotient section h, send it to its true localized B_v-module
coefficient, tensor it into the local fraction field, and
recover EXACTLY the original canonical-lattice generator
`1 tensor h` in K tensor_(O_K) H0.

No rescaling factor and no chosen H0 basis occur in the proof. -/
theorem originalOmegaLocalCoeffGenericToS6H0_generator
    (h : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :
    originalOmegaLocalCoeffGenericToS6H0 v C E a
      ((1 : FractionRing (Localization.AtPrime v.asIdeal))
        ⊗ₜ[Localization.AtPrime v.asIdeal]
        (originalOmegaH0ToLocalAlgebraSections C E a v
          ((1 : Localization.AtPrime v.asIdeal) ⊗ₜ[𝓞 K] h))) =
      ((1 : K) ⊗ₜ[𝓞 K] h) := by
  simp only [originalOmegaLocalCoeffGenericToS6H0,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  exact originalHeightOneGenericTensorEquiv_one v _ h

/-- The same *literal original generator* normalization for the
actual original omega² Cartier-divisor H0, which defines the
original global S6 quotient Q2. The same field map and dualizing
sheaf tensor-square conventions are retained. -/
theorem originalOmegaSquaredLocalCoeffGenericToS6H0_generator
    (h : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :
    originalOmegaSquaredLocalCoeffGenericToS6H0 v C E a
      ((1 : FractionRing (Localization.AtPrime v.asIdeal))
        ⊗ₜ[Localization.AtPrime v.asIdeal]
        (originalOmegaSquaredH0ToLocalAlgebraSections C E a v
          ((1 : Localization.AtPrime v.asIdeal) ⊗ₜ[𝓞 K] h))) =
      ((1 : K) ⊗ₜ[𝓞 K] h) := by
  simp only [originalOmegaSquaredLocalCoeffGenericToS6H0,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  exact originalHeightOneGenericTensorEquiv_one v _ h

end ArithCoh.Mumford.OriginalS6Divisor
