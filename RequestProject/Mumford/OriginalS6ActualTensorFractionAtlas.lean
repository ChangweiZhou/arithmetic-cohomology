module

public import RequestProject.Mumford.OriginalS6CanonicalTensorFraction
public import RequestProject.Mumford.OriginalS6HeightOneActualReferenceGenerators

/-!
# Original S6 local Q2/Q1 and P/B: canonical K-evaluation, full atlas independence

This file does NOT introduce a substitute determinant or an auxiliary
ratio line. Its source is literally the original
  span_Rv(omegaSquaredDivisorQuotient) tensor Dual(span_Rv(omegaDivisorQuotient))
and its target is literally
  span_Rv(omegaDivisorQuotient) tensor Dual(span_Rv(det Gamma(E,O_E))).
These are exactly the ORIGINAL S6 lines used by
OriginalS6HeightOneActualNormConjugacy.

Each original atlas supplies the already-derived nonzero determinant
reference generators deltaP and deltaB of those SAME fixed ideals.
The actual tensor-dual K-evaluation from the preceding module proves
the WHOLE source/target evaluation maps INDEPENDENT of any atlas
choice, even when their covers differ.

There is still a separate missing theorem: the genuine geometric
local positive norm must satisfy the whole-map K-coordinate square
  ev_target (Norm_a z) = rho_v(a) * ev_source z.
Then the original H13 equality rho_v(a)=rho_v(b), together with
injectivity of ev_target (a principal-rank-one local algebra lemma),
will yield the UNCONDITIONAL norm-map equality without assuming
H11 hSource/hTarget. No norm, isometry, divisor choice or Mumford
comparison is hypothesized in the results of this file.

SOURCE CANDIDATES; no Lean/Lake/Actions/axiom certification.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal

local instance originalCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The SAME original S6 Q1 fractional determinant ideal at v,
independent of any omega trivialization. -/
private abbrev originalQ1Ideal :=
  Submodule.span (S v)
    ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K)

/-- The SAME original S6 Q2 ideal at v. -/
private abbrev originalQ2Ideal :=
  Submodule.span (S v)
    ((omegaSquaredDivisorQuotient C E : Submodule (𝓞 K) K) : Set K)

/-- The original finite Cartier algebra's integral determinant
ideal in the SAME fixed number field K. -/
private abbrev originalBIdeal :=
  Submodule.span (S v)
    (((originalCartierBGlobalDetData C E).lattice :
        Submodule (𝓞 K) K) : Set K)

/-- The original Q1 localized ideal contains its actual constructed
nonzero H0 determinant-reference generator. -/
noncomputable def originalQ1ActualGenerator :
    originalQ1Ideal v C E := by
  refine ⟨originalOmegaQ1LocalScalar v C E a, ?_⟩
  rw [originalOmegaQ1LocalIdeal_generator v C E a]
  exact Submodule.subset_span (by simp)

/-- The original Cartier B determinant localized ideal contains the
actual original finite-algebra reference generator. -/
noncomputable def originalBActualGenerator :
    originalBIdeal v C E := by
  refine ⟨originalCartierBLocalScalar v C E a, ?_⟩
  rw [originalCartierBLocalIdeal_generator v C E a]
  exact Submodule.subset_span (by simp)

/-- ACTUAL whole-line source K-evaluation, not an abstract scalar map:
  (x tensor f) |-> x * (f(deltaP)/deltaP).
Its source is the unchanged original localized Q2/Q1. -/
noncomputable def originalS6SourceTensorKCoordinate :
    originalQ2Q1PositiveLineAtPrime v C E a →ₗ[S v] K :=
  originalTensorDualFraction
    (originalQ2Ideal v C E) (originalQ1Ideal v C E)
    (originalQ1ActualGenerator v C E a)

/-- ACTUAL whole-line target K-evaluation:
  (x tensor g) |-> x * (g(deltaB)/deltaB).
Its target carrier is the unchanged original localized P/B. -/
noncomputable def originalS6TargetTensorKCoordinate :
    originalNormPOverBLineAtPrime v C E a →ₗ[S v] K :=
  originalTensorDualFraction
    (originalQ1Ideal v C E) (originalBIdeal v C E)
    (originalBActualGenerator v C E a)

/-- The two TRUE original H0 Q1 reference generators are nonzero
elements of one and the same unchanged local fractional ideal. -/
private theorem originalQ1ActualGenerator_ne_zero :
    (originalQ1ActualGenerator v C E a : K) ≠ 0 :=
  originalOmegaQ1LocalScalar_ne_zero v C E a

/-- The original B determinant reference generator is nonzero. -/
private theorem originalBActualGenerator_ne_zero :
    (originalBActualGenerator v C E a : K) ≠ 0 :=
  originalCartierBLocalScalar_ne_zero v C E a

/-- Equality of literal original Q1 and the span of its local
geometric generator; this is the already PROVED S6 ideal equality. -/
private theorem originalQ1ActualGenerator_spans :
    Submodule.span (S v) {(originalQ1ActualGenerator v C E a : K)} =
      originalQ1Ideal v C E := by
  change Submodule.span (S v) {originalOmegaQ1LocalScalar v C E a} =
    Submodule.span (S v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K)
  exact (originalOmegaQ1LocalIdeal_generator v C E a).symm

/-- Analogous literal principal-span equality for original B. -/
private theorem originalBActualGenerator_spans :
    Submodule.span (S v) {(originalBActualGenerator v C E a : K)} =
      originalBIdeal v C E := by
  change Submodule.span (S v) {originalCartierBLocalScalar v C E a} =
    Submodule.span (S v)
      (((originalCartierBGlobalDetData C E).lattice :
        Submodule (𝓞 K) K) : Set K)
  exact (originalCartierBLocalIdeal_generator v C E a).symm

/-- THE FIRST WHOLE ORIGINAL-S6 ATLAS-INDEPENDENCE SQUARE:
the canonical K-evaluation on the original localized Q2/Q1
does not depend on the actual omega atlas, its cover, frames
or determinant reference scalar. This is equality of R_v-LINEAR
MAPS on the SAME module, not a Picard or scalar equality. -/
theorem originalS6SourceTensorKCoordinate_allAtlases
    (b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    originalS6SourceTensorKCoordinate v C E a =
      originalS6SourceTensorKCoordinate v C E b := by
  exact originalTensorDualFraction_eq_of_generator
    (originalQ2Ideal v C E) (originalQ1Ideal v C E)
    (originalQ1ActualGenerator v C E a)
    (originalQ1ActualGenerator v C E b)
    (originalQ1ActualGenerator_ne_zero v C E a)
    (originalQ1ActualGenerator_ne_zero v C E b)
    (originalQ1ActualGenerator_spans v C E a)

/-- THE SECOND WHOLE ORIGINAL-S6 ATLAS-INDEPENDENCE SQUARE:
the literal source-independent evaluation on P/B is also
independent of ALL original omega frames and covers. -/
theorem originalS6TargetTensorKCoordinate_allAtlases
    (b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    originalS6TargetTensorKCoordinate v C E a =
      originalS6TargetTensorKCoordinate v C E b := by
  exact originalTensorDualFraction_eq_of_generator
    (originalQ1Ideal v C E) (originalBIdeal v C E)
    (originalBActualGenerator v C E a)
    (originalBActualGenerator v C E b)
    (originalBActualGenerator_ne_zero v C E a)
    (originalBActualGenerator_ne_zero v C E b)
    (originalBActualGenerator_spans v C E a)

end ArithCoh.Mumford.OriginalS6Divisor
