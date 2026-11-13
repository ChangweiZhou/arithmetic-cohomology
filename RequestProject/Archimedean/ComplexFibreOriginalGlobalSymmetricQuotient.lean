import RequestProject.Archimedean.ComplexFibreOriginalOrderedPairColimitComparison
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGluedScheme
import Mathlib.AlgebraicGeometry.Gluing

/-!
# ACTUAL global symmetric-invariant quotient MAP of the original ordered curve pair

Let B = X_C ×_(Spec ℂ) X_C be the TRUE original ordered
pair scheme of the arithmetic curve's complex fibre.

The previous source creates two real locally directed
schematic colimits on the SAME index category of original
curve affine opens:
  𝓑 = colimit_U (U×_ℂU),
  𝓠 = colimit_U Spec Γ(U×_ℂU,O)^τU.
The actual original chart quotient maps q_U:B_U→Q_U
are components of the genuine natural transformation
  η:BDiagram⟶QDiagram (iteration 58).

Iteration 60 constructs the original SCHEME ISOMORPHISM
  γ:𝓑≅B
using the real B_U source open cover and true overlap
restrictions, not merely a bijection on closed points.

The pinned CATEGORICAL colimit construction turns η into
  colimit.map η : 𝓑→𝓠.
We now define the ACTUAL global original scheme morphism
  q:B → 𝓠
by precomposing with the inverse of the same original γ.

The indispensable normalization is a SCHEME-MORPHISM
equality for EVERY original curve affine open U:
  j_U ≫ q = q_U ≫ ι_U,
where j_U:B_U→B is the previously constructed TRUE source
open immersion and ι_U:Q_U→𝓠 is the genuine colimit
open-immersion chart. This equality follows directly from
the pinned colimit.ι_map, actual γ chart equation and
IsIso inverse identities; no quotient universality is
postulated and no normalization scalar is chosen.

Thus the global q is explicitly attached to the original
ordered product scheme and to the same local invariant maps.
Its categorical quotient/coequalizer property, finite/proper
global structural properties, collision-ramification scheme,
and DESCENT OF THE TRUE UNIVERSAL DEGREE-TWO CARTIER DIVISOR
remain independent missing mathematical producers.

Lean source candidate U, uncompiled; no Lean/Lake/CI/kernel claim.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual colimit morphism of the SAME original local
invariant quotient natural transformation η:B_U→Q_U;
not an arbitrary chosen arrow between the two glued schemes. -/
def complexFibreOriginalSymmetricColimitQuotientMap :
    complexFibreOriginalOrderedPairGluedSource C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ :=
  colimit.map (complexFibreOriginalOrderedQuotientNatTrans C σ)

/-- The original local colimit q map has the EXACT
genuine finite q_U as its restriction: it is the
pinned colimit.ι_map naturality equation. -/
theorem complexFibreOriginalSymmetricColimitQuotientMap_fac
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalOrderedPairColimitChart C σ U ≫
      complexFibreOriginalSymmetricColimitQuotientMap C σ =
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricGluedChart C σ U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact colimit.ι_map (complexFibreOriginalOrderedQuotientNatTrans C σ) U

/-- The ACTUAL global ORIGINAL SCHEME morphism
from the original complex curve ordered pair parameter
B=X_C×X_C into the newly constructed glued scheme of
its true involution-fixed affine quotient charts.

The inverse is the previous genuine γ scheme isomorphism;
no global quotient universal property is presumed. -/
noncomputable def complexFibreOriginalGlobalSymmetricQuotient :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ := by
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  letI : IsIso γ :=
    complexFibreOriginalOrderedPairColimitToAmbient_isIso C σ
  exact inv γ ≫ complexFibreOriginalSymmetricColimitQuotientMap C σ

/-- Fundamental original global quotient chart normalization:
for EVERY actual affine curve open U, restriction of
the NEW GLOBAL map along the original B_U→B inclusion
equals the SAME original finite affine invariant q_U,
followed by the ACTUAL glued scheme quotient-chart
open immersion. This is equality of SCHEME morphisms,
not merely equality on point pairs. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      complexFibreOriginalGlobalSymmetricQuotient C σ =
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricGluedChart C σ U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  letI : IsIso γ :=
    complexFibreOriginalOrderedPairColimitToAmbient_isIso C σ
  let i := complexFibreOriginalOrderedPairColimitChart C σ U
  let m := complexFibreOriginalSymmetricColimitQuotientMap C σ
  change (complexFibreOriginalSymmetricOrderedChartToPair C σ U) ≫
      (inv γ ≫ m) =
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricGluedChart C σ U
  calc
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
        (inv γ ≫ m) =
      (i ≫ γ) ≫ (inv γ ≫ m) := by
        rw [complexFibreOriginalOrderedPairColimitToAmbient_fac C σ U]
    _ = i ≫ m := by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          complexFibreOriginalSymmetricGluedChart C σ U :=
        complexFibreOriginalSymmetricColimitQuotientMap_fac C σ U

end ArithCoh.Archimedean
