module

public import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing

/-! The existing global oriented Serre pairing evaluated on the original smooth
form, rather than only on its harmonic representative. The actual quotient
comparison and harmonic orthogonality prove the equality. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance abelSerreSmoothClassTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance abelSerreSmoothAddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance abelSerreSmoothHasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

local notation "B" => LinearMap.range
  (ContinuousLinearMap.toLinearMap
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))
local notation "J" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "eH" => complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H
local notation "eW" => complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H
local notation "eC" => complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A

/-- The actual smooth cohomology class retains its literal weak quotient representative. -/
theorem abelSmoothDolbeaultClass_toWeak
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    eW (complexFibreOpenFormDolbeaultClass C σ hSmooth L α) =
      (B).mkQ (complexFibreSmoothFormToL2 C σ hSmooth L P H α) := by
  let e := LinearEquiv.ofBijective
    (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
    (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)
  change complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A H
    (e.symm (e (Submodule.Quotient.mk α))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Harmonic replacement changes the actual input by an element of the original range. -/
theorem abelSmoothDolbeaultClass_harmonic_difference
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreSmoothFormToL2 C σ hSmooth L P H α -
      J (eH (complexFibreOpenFormDolbeaultClass C σ hSmooth L α)).val ∈ B := by
  let u : ComplexFibreIntegratedH1 C σ hSmooth L P A H :=
    complexFibreOpenFormDolbeaultClass C σ hSmooth L α
  let e := complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H
  have hq : (B).mkQ (J (eH u).val) = eW u := by
    change e.symm (e (eW u)) = eW u
    exact e.symm_apply_apply _
  apply (Submodule.Quotient.eq B).mp
  exact (abelSmoothDolbeaultClass_toWeak C σ hSmooth L P A H α).symm.trans hq.symm

/-- The constructed global Serre pairing is the oriented integral of the original
smooth form against the actual complementary holomorphic section. -/
theorem abelSerrePairing_smoothClass
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth L α) t =
    complexFibreHarmonicSerrePairing C σ hSmooth L P A H α
      (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) := by
  let u : ComplexFibreIntegratedH1 C σ hSmooth L P A H :=
    complexFibreOpenFormDolbeaultClass C σ hSmooth L α
  let g := complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t
  have hz : ⟪J g.val, complexFibreSmoothFormToL2 C σ hSmooth L P H α -
      J (eH u).val⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (abelSmoothDolbeaultClass_harmonic_difference C σ hSmooth L P A H α)
      (complexFibreIntegratedHarmonicOne_input_mem_orthogonal C σ hSmooth L P A H g)
  have hi := sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans hz)
  rw [complexFibreIntegratedAnalyticSerrePairing_apply,
    complexFibreHarmonicSerrePairing_eq_inner]
  apply congrArg (fun z : ℂ => (2 * Complex.I) * z)
  rw [complexFibreIntegratedH1_inner]
  change ⟪eH ((eC).symm t), eH u⟫_ℂ =
    ⟪J g.val, complexFibreSmoothFormToL2 C σ hSmooth L P H α⟫_ℂ
  rw [complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic]
  exact (complexFibreIntegratedHarmonicOne_input_inner C σ hSmooth L P A H g (eH u)).symm.trans hi.symm

end ArithCoh.Archimedean.ThetaFamily
