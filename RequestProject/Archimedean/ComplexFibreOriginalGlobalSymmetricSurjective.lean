import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricQuotient
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientSurjective

/-!
# Genuine original global symmetric quotient map is SURJECTIVE on scheme points

The preceding source constructs the global ACTUAL ORIGINAL
morphism
  q : B = X_C×_ℂ X_C → 𝒬_glued,
where 𝒬_glued is the scheme colimit of real original
involution-fixed local affine product chart quotients.

For any underlying point y of 𝒬_glued, the actual
locally-directed scheme-colimit open-chart covering
provides a genuine original affine U and an actual
point z∈Q_U=Spec Γ(B_U)^swap mapping to y.

The original q_U:B_U→Q_U has already been proved
SURJECTIVE by the pinned integral-extension lying-over
theorem, using the actual fixed-subalgebra inclusion.
Thus choose b∈B_U with q_U(b)=z.

The strict original global chart equation
   j_U ≫ q = q_U ≫ ι_U
gives q(j_U(b))=ι_U(z)=y.
No density of closed complex-rational points, no
fibre-orbit quotient condition and no supposed global
Sym² representability are used.

This source-level surjectivity is one exact necessary
global quotient predecessor. It does NOT establish
global swap invariance, the categorical quotient
universal property, geometric fibres, finite/proper
morphism, branch diagonal or Cartier divisor descent.

No Lean/Lake/CI/kernel check. Source candidate U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The global ACTUAL original ordered-pair scheme map
to the constructed invariant quotient scheme colimit
is surjective on ALL underlying scheme points.

This is the real local lying-over q_U combined with the
open target colimit chart cover and exact original
global quotient chart normalization. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_surjective :
    Function.Surjective (complexFibreOriginalGlobalSymmetricQuotient C σ) := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  intro y
  obtain ⟨U,z,hz⟩ :=
    complexFibreOriginalSymmetricGluedChart_jointly_surjective C σ y
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  obtain ⟨b,hb⟩ :=
    (complexFibreOriginalSymmetricPairQuotientChart_surjective C σ U) z
  refine ⟨jU b, ?_⟩
  have hChart := congrArg
    (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalSymmetricGluedScheme C σ => f b)
    (complexFibreOriginalGlobalSymmetricQuotient_chart C σ U)
  calc
    q (jU b) = iU (qU b) := by
      simpa only [Scheme.Hom.comp_apply] using hChart
    _ = iU z := congrArg iU hb
    _ = y := hz

end ArithCoh.Archimedean
