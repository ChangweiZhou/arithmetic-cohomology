module

public import RequestProject.Archimedean.ComplexFibreSmoothWeakH1Equivalence
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison

/-! Finite-dimensionality of the original Dolbeault complex and intrinsic
holomorphic sheaf H1. The comparison uses the already proved top-open map,
not a new scalar action or a replacement cohomology theory. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance dolbeaultFiniteH1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
local instance dolbeaultFiniteH1AddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance dolbeaultFiniteH1HasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

/-- The class map on literal top-open smooth forms. -/
def complexFibreOpenFormDolbeaultClass :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (complexFibreLineDolbeaultH1Class C σ hSmooth L).comp
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L).toLinearMap

theorem complexFibreOpenFormDolbeaultClass_surjective :
    Function.Surjective (complexFibreOpenFormDolbeaultClass C σ hSmooth L) :=
  (complexFibreLineDolbeaultH1Class_surjective C σ hSmooth L).comp
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L).surjective

theorem complexFibreOpenFormDolbeaultClass_eq_zero_iff
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreOpenFormDolbeaultClass C σ hSmooth L α = 0 ↔
      ∃ s, complexFibreOpenLineDbar C σ hSmooth L ⊤ s = α := by
  let e0 := complexFibreOpenLineZeroTopEquiv C σ hSmooth L
  let e1 := complexFibreOpenLineOneTopEquiv C σ hSmooth L
  have htop (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
      e1 (complexFibreOpenLineDbar C σ hSmooth L ⊤ s) =
        complexFibreGlobalLineDbar C σ hSmooth L (e0 s) :=
    LinearMap.congr_fun (complexFibreOpenLineDbar_top C σ hSmooth L) s
  change complexFibreLineDolbeaultH1Class C σ hSmooth L (e1 α) = 0 ↔ _
  rw [complexFibreLineDolbeaultH1Class_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e0.symm s, e1.injective ?_⟩
    rw [htop, e0.apply_symm_apply]
    exact hs
  · rintro ⟨s, rfl⟩
    exact ⟨e0 s, (htop s).symm⟩

/-- Comparison from the full smooth quotient to the original complex homology. -/
def complexFibreOpenSmoothH1ToDolbeaultH1 :
    (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
      LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) →ₗ[ℂ]
        (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)).liftQ
    (complexFibreOpenFormDolbeaultClass C σ hSmooth L) (by
      rintro _ ⟨s, rfl⟩
      exact (complexFibreOpenFormDolbeaultClass_eq_zero_iff C σ hSmooth L _).mpr ⟨s, rfl⟩)

theorem complexFibreOpenSmoothH1ToDolbeaultH1_bijective :
    Function.Bijective (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ α =>
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((complexFibreOpenFormDolbeaultClass_eq_zero_iff C σ hSmooth L α).mp hq)
  · intro x
    obtain ⟨α, hα⟩ := complexFibreOpenFormDolbeaultClass_surjective C σ hSmooth L x
    exact ⟨Submodule.Quotient.mk α, hα⟩

/-- Genuine complex-linear comparison of original Dolbeault homology with
the actual weak L2 cokernel. -/
def complexFibreDolbeaultH1WeakEquiv :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 ≃ₗ[ℂ]
      ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H :=
  (LinearEquiv.ofBijective (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
    (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm.trans
      (complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A H)

include P A H in
theorem complexFibreLineDolbeaultH1_finiteDimensional :
    FiniteDimensional ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1) := by
  letI := complexFibreIntegratedWeakL2H1_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H).symm.finiteDimensional

include P A H in
/-- Derived cohomology of the actual holomorphic line sheaf is finite,
using its already proved complex scalar action and Dolbeault comparison. -/
theorem complexFibreHolomorphicLineSheafH1_finiteDimensional (hL : LocallyRankOne L) :
    FiniteDimensional ℂ ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤) := by
  letI := complexFibreLineDolbeaultH1_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).finiteDimensional

/-- The actual intrinsic holomorphic sheaf H1 has unique weak harmonic
representatives, through canonical complex-linear maps. -/
def complexFibreHolomorphicSheafH1HarmonicEquiv (hL : LocallyRankOne L) :
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ ≃ₗ[ℂ]
      ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H :=
  (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).symm.trans
    ((complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H).trans
      (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H))

end ArithCoh.Archimedean
