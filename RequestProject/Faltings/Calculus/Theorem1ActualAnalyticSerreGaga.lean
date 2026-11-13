import RequestProject.Archimedean.GagaSerreTranspose
import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing

/-!
# Faltings 1984, Theorem 1: genuine analytic Serre duality in GAGA

The original DRR determinant insertion is already constructed as an
integral map with H¹ and torsion. Its analytic realization requires
algebraic-to-holomorphic GAGA in BOTH degrees.

The older `GagaSerreDualityBridge` obtained H¹ GAGA from a
`SerreGagaPairingData` record containing an ASSUMED analytic perfect
Serre pairing. The shared main branch has since constructed the
actual analytic Serre pairing:

  `complexFibreIntegratedSheafH1EquivComplementaryDual`

using actual weak L² H¹, harmonic representatives, the orientation
factor 2i, and the proved Dolbeault-to-sheaf comparison.

This file plugs that REAL producer into the existing GAGA argument.
Consequently, the analytic perfect pairing is NO LONGER A PREMISE.

The remaining earlier-section geometric gates are explicit:

1. an isomorphism between actual holomorphic H⁰ of the Serre dual
   bundle Ldual=ω⊗L⁻¹ and the constructed complementary-holomorphic
   carrier; this depends on genuine canonical adjunction;
2. the algebraic perfect Serre pairing on original algebraic H¹;
3. trace/cup-product NATURALITY of the original evaluation maps
   against the proved oriented analytic integral;
4. H⁰ algebraization/rank equality for the dual bundle.

None of those premises is the H¹ GAGA conclusion. No isometry or
determinant line equality is assumed. The H¹ GAGA bijectivity is
DEDUCED, not supplied.

This is a focused conditional geometric producer, not full
Faltings Theorem 1(iii), which additionally requires the
point-insertion metric comparison and theta descent.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L Ldual : C.X.Modules)

local instance theorem1SerreGagaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable
  (hL : LocallyRankOne L)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The genuinely constructed analytic dual sheaf comparison
is identified with the actual holomorphic H⁰ of a separately
constructed Serre-dual algebraic line. This is the exact
remaining canonical-adjunction interface. -/
abbrev Theorem1DualH0Identification :=
    ((complexFibreHolomorphicLineAdditiveSheaf
      C σ hSmooth Ldual).H' 0 ⊤) ≃ₗ[ℂ]
      ComplexFibreComplementaryHolomorphicSections C σ hSmooth L

/-- Construct the previously required Serre GAGA data using the REAL
oriented analytic perfect pairing, not an assumed `S.analytic`.

`hTraceNatural` is an independently testable compatibility of
actual algebraic trace/cup product with the analytic oriented
integral. It is NOT the desired H¹ bijectivity or isometry.
-/
noncomputable def theorem1_serreGagaPairingData_from_actual_analytic
    (dualH0 : Theorem1DualH0Identification C σ hSmooth L Ldual)
    (algPair :
      ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
        Module.Dual ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤))
    (hTraceNatural :
      ∀ (x : (modAb (complexLine C σ L)).H' 1 ⊤)
        (a : (modAb (complexLine C σ Ldual)).H' 0 ⊤),
        algPair x a =
          (complexFibreIntegratedSheafH1EquivComplementaryDual
            C σ hSmooth L P A H hL
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x))
          (dualH0
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ Ldual hSmooth 0 a))) :
    SerreGagaPairingData C σ hSmooth L Ldual where
  algebraic := algPair
  analytic :=
    (complexFibreIntegratedSheafH1EquivComplementaryDual
      C σ hSmooth L P A H hL).trans dualH0.dualMap
  naturality := by
    intro x a
    change algPair x a =
      (complexFibreIntegratedSheafH1EquivComplementaryDual
        C σ hSmooth L P A H hL
        (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
          C σ L hSmooth 1 x))
        (dualH0
          (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
            C σ Ldual hSmooth 0 a))
    exact hTraceNatural x a

/-- H¹ GAGA for the ORIGINAL algebraic-to-analytic map, WITHOUT
an assumed analytic Serre pairing or an assumed H¹ injectivity.

The analytic duality and oriented integral are actual prior results.
Remaining hTraceNatural and dualH0 are the deep geometric bridge
between source algebraic trace and analytic adjunction, not
substitutes for H¹ GAGA.
-/
theorem theorem1_gagaH1_bijective_of_actual_analytic_serre
    (dualH0 : Theorem1DualH0Identification C σ hSmooth L Ldual)
    (algPair :
      ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
        Module.Dual ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤))
    (hTraceNatural :
      ∀ (x : (modAb (complexLine C σ L)).H' 1 ⊤)
        (a : (modAb (complexLine C σ Ldual)).H' 0 ⊤),
        algPair x a =
          (complexFibreIntegratedSheafH1EquivComplementaryDual
            C σ hSmooth L P A H hL
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x))
          (dualH0
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ Ldual hSmooth 0 a)))
    (hLdual : LocallyRankOne Ldual)
    (Pdual : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (Adual : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (Hdual : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrankDual :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf
          C σ hSmooth Ldual).H' 0 ⊤)) :
    Function.Bijective
      (complexFibreGlobalAlgebraicAnalyticCohomologyMap
        C σ hSmooth L 1) := by
  exact gagaH1_bijective_of_serre
    C σ hSmooth L Ldual
    (theorem1_serreGagaPairingData_from_actual_analytic
      C σ hSmooth L Ldual hL P A H dualH0 algPair hTraceNatural)
    hLdual Pdual Adual Hdual hrankDual

/-- Map-level consequence: the original algebraic-to-analytic H¹ map
is the inverse transpose of the ACTUAL H⁰ evaluation comparison,
computed against the actual oriented analytic Serre pairing.

This is stronger than a dimension equality and does not assume
a chosen H¹ comparison isomorphism. It is the precise H¹ ingredient
for the original determinant-line GAGA normalization.

The remaining geometric inputs are still the dual-H⁰ identification,
algebraic perfect pairing, and trace/cup-product naturality.
-/
theorem theorem1_gagaH1_inverseTranspose_of_actual_analytic_serre
    (dualH0 : Theorem1DualH0Identification C σ hSmooth L Ldual)
    (algPair :
      ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
        Module.Dual ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤))
    (hTraceNatural :
      ∀ (x : (modAb (complexLine C σ L)).H' 1 ⊤)
        (a : (modAb (complexLine C σ Ldual)).H' 0 ⊤),
        algPair x a =
          (complexFibreIntegratedSheafH1EquivComplementaryDual
            C σ hSmooth L P A H hL
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x))
          (dualH0
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ Ldual hSmooth 0 a)))
    (hLdual : LocallyRankOne Ldual)
    (Pdual : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (Adual : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (Hdual : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrankDual :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf
          C σ hSmooth Ldual).H' 0 ⊤)) :
    (serreDualTransfer
        (gagaH0LinearEquivOfFinrank C σ hSmooth Ldual
          hLdual Pdual Adual Hdual hrankDual)
        algPair
        ((complexFibreIntegratedSheafH1EquivComplementaryDual
            C σ hSmooth L P A H hL).trans dualH0.dualMap)).toLinearMap =
      complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
        C σ L hSmooth 1 := by
  exact gagaH1_eq_serreDualTransfer C σ hSmooth L Ldual
    (theorem1_serreGagaPairingData_from_actual_analytic
      C σ hSmooth L Ldual hL P A H dualH0 algPair hTraceNatural)
    hLdual Pdual Adual Hdual hrankDual


/-- Complete the ORIGINAL geometric GAGA comparison record from:
(1) already proved analytically oriented Serre perfectness;
(2) algebraic Serre trace and its naturality (still geometric inputs);
(3) dual-H0 adjunction and H0 algebraization, independently constructed.

The H0 and H1 comparison maps remain the original evaluation-induced
maps. No H1 rank equality, H1 injectivity or arbitrary comparison
isomorphism is supplied as a premise. The output feeds the existing
determinant-line comparison interface directly.
-/
noncomputable def theorem1_gagaComparisonData_from_actual_analytic_serre
    (dualH0 : Theorem1DualH0Identification C σ hSmooth L Ldual)
    (algPair :
      ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
        Module.Dual ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤))
    (hTraceNatural :
      ∀ (x : (modAb (complexLine C σ L)).H' 1 ⊤)
        (a : (modAb (complexLine C σ Ldual)).H' 0 ⊤),
        algPair x a =
          (complexFibreIntegratedSheafH1EquivComplementaryDual
            C σ hSmooth L P A H hL
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ L hSmooth 1 x))
          (dualH0
            (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
              C σ Ldual hSmooth 0 a)))
    (hrank0 :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf
          C σ hSmooth L).H' 0 ⊤))
    (hLdual : LocallyRankOne Ldual)
    (Pdual : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (Adual : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (Hdual : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrankDual :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf
          C σ hSmooth Ldual).H' 0 ⊤)) :
    GagaComparisonData C σ hSmooth L :=
  gagaComparisonDataOfSerre
    C σ hSmooth L Ldual hL P A H hrank0
    (theorem1_serreGagaPairingData_from_actual_analytic
      C σ hSmooth L Ldual hL P A H dualH0 algPair hTraceNatural)
    hLdual Pdual Adual Hdual hrankDual


end ArithCoh.Faltings.Calculus
