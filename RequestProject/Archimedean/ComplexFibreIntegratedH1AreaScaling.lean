module

public import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric

/-!
The genuine degree-one L2 metric is independent of the scalar area density,
with the finite frame partition and line metric fixed. The form Hilbert space
does not have an area argument. Density of each original smooth graph and the
proved closed derivative range identify the two actual weak ranges. The
identity on forms consequently induces an isometry of their actual quotients.

The existing smooth/weak comparison is natural for this quotient identity.
Transport through the existing Dolbeault comparison therefore proves that the
identity of original Dolbeault homology preserves its integrated H1 metric.
No extra regularity, finite-dimensionality, or metric premise is introduced.

Source candidate only until the focused Lean kernel and axiom checks pass.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedH1AreaScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D0" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "D1" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A' H
local notation "B0" => LinearMap.range (ContinuousLinearMap.toLinearMap D0)
local notation "B1" => LinearMap.range (ContinuousLinearMap.toLinearMap D1)
local notation "Q0" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H
local notation "Q1" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A' H
local notation "H10" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "H11" => ComplexFibreIntegratedH1 C σ hSmooth L P A' H

/-- The actual closed weak range for one area density is contained in the
range for another. On the dense smooth graph the primitive is the very same
original coefficient; closedness of the target range passes to all graph
points. -/
theorem complexFibreIntegratedGlobalGraphDerivative_range_le_of_area :
    B0 ≤ B1 := by
  rintro η ⟨g, rfl⟩
  apply (complexFibreIntegratedGlobalGraphOfSmooth_denseRange
    C σ hSmooth L P A H).induction_on
      (p := fun g => D0 g ∈ B1) g
  · exact (complexFibreIntegratedGlobalGraphDerivative_isClosed_range
      C σ hSmooth L P A' H).preimage (D0).continuous
  · intro f
    refine ⟨complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A' H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A' H).symm
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)), ?_⟩
    change complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A' H
        (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A' H
          ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A' H).symm
            (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f))) =
      complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
        (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H f)
    rw [complexFibreIntegratedGlobalGraphOfSmooth_derivative C σ hSmooth L P A' H,
      complexFibreIntegratedGlobalGraphOfSmooth_derivative C σ hSmooth L P A H]
    change complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A' H
            ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A' H).symm
              (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)))) =
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f))
    rw [LinearEquiv.apply_symm_apply]

/-- Exact equality of the defining weak derivative submodules, for arbitrary
smooth positive area densities and the same partition and line metric. -/
theorem complexFibreIntegratedGlobalGraphDerivative_range_eq_of_area :
    B0 = B1 :=
  le_antisymm
    (complexFibreIntegratedGlobalGraphDerivative_range_le_of_area
      C σ hSmooth L P A A' H)
    (complexFibreIntegratedGlobalGraphDerivative_range_le_of_area
      C σ hSmooth L P A' A H)

/-- The identity of the fixed form Hilbert space descends to an isometry of
the genuine weak quotients, using equality of their actual ranges. -/
def complexFibreIntegratedWeakL2H1AreaIsometry : Q0 ≃ₗᵢ[ℂ] Q1 :=
  Submodule.quotLIEOfEq B0 B1
    (complexFibreIntegratedGlobalGraphDerivative_range_eq_of_area
      C σ hSmooth L P A A' H)

local notation "qI" => complexFibreIntegratedWeakL2H1AreaIsometry
  C σ hSmooth L P A A' H

@[simp] theorem complexFibreIntegratedWeakL2H1AreaIsometry_mk (η : F) :
    qI ((B0).mkQ η) = (B1).mkQ η := rfl

local instance integratedH1AreaScalingSmoothAddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance integratedH1AreaScalingSmoothHasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

/-- Naturality on the full original smooth cokernel. Both maps are induced by
the same smooth-form embedding in the area-independent form Hilbert space. -/
theorem complexFibreOpenSmoothH1WeakEquiv_area_naturality
    (q : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
      LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) :
    qI (complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A H q) =
      complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A' H q := by
  induction q using Submodule.Quotient.induction_on with
  | _ η =>
    change qI ((B0).mkQ (complexFibreSmoothFormToL2 C σ hSmooth L P H η)) =
      (B1).mkQ (complexFibreSmoothFormToL2 C σ hSmooth L P H η)
    exact complexFibreIntegratedWeakL2H1AreaIsometry_mk
      C σ hSmooth L P A A' H _

/-- Naturality of the already established comparison on the actual original
Dolbeault homology. Its common inverse smooth/Dolbeault comparison has no
metric argument. -/
theorem complexFibreDolbeaultH1WeakEquiv_area_naturality
    (u : (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1) :
    qI (complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H u) =
      complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A' H u := by
  exact complexFibreOpenSmoothH1WeakEquiv_area_naturality
    C σ hSmooth L P A A' H
      ((LinearEquiv.ofBijective
        (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
        (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm u)

/-- The literal identity of the original homology carrier, with its two
different area choices retained on the source and target metric carriers. -/
def complexFibreIntegratedH1AreaEquiv : H10 ≃ₗ[ℂ] H11 :=
  LinearEquiv.refl ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1)

@[simp] theorem complexFibreIntegratedH1AreaEquiv_apply (u : H10) :
    complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H u = u := rfl

theorem complexFibreIntegratedH1EquivWeak_area_naturality (u : H10) :
    qI (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u) =
      complexFibreIntegratedH1EquivWeak C σ hSmooth L P A' H
        (complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H u) :=
  complexFibreDolbeaultH1WeakEquiv_area_naturality C σ hSmooth L P A A' H u

/-- The canonical identity on actual H1 preserves the established quotient
norm, hence is an isometry for its genuine integrated L2 metric. -/
def complexFibreIntegratedH1AreaIsometry : H10 ≃ₗᵢ[ℂ] H11 where
  toLinearEquiv := complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H
  norm_map' u := by
    calc
      ‖complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H u‖ =
          ‖complexFibreIntegratedH1EquivWeak C σ hSmooth L P A' H
            (complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H u)‖ :=
        complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A' H _
      _ = ‖qI (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u)‖ :=
        congrArg norm
          (complexFibreIntegratedH1EquivWeak_area_naturality
            C σ hSmooth L P A A' H u).symm
      _ = ‖complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u‖ :=
        (qI).norm_map _
      _ = ‖u‖ := (complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H u).symm

@[simp] theorem complexFibreIntegratedH1AreaIsometry_toLinearEquiv :
    (complexFibreIntegratedH1AreaIsometry C σ hSmooth L P A A' H).toLinearEquiv =
      complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H := rfl

@[simp] theorem complexFibreIntegratedH1AreaIsometry_apply (u : H10) :
    complexFibreIntegratedH1AreaIsometry C σ hSmooth L P A A' H u = u := rfl

/-- The actual H1 pairing is unchanged by the identity area transport. -/
theorem complexFibreIntegratedH1AreaEquiv_inner (u v : H10) :
    ⟪complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H u,
      complexFibreIntegratedH1AreaEquiv C σ hSmooth L P A A' H v⟫_ℂ =
      ⟪u, v⟫_ℂ :=
  (complexFibreIntegratedH1AreaIsometry C σ hSmooth L P A A' H).inner_map_map u v

end ArithCoh.Archimedean
