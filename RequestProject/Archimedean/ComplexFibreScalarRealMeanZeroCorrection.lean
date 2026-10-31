module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian
public import RequestProject.Archimedean.ComplexFibreScalarMeanZeroInverse
public import RequestProject.Archimedean.ComplexFibreScalarPositiveSmoothRegularity

/-!
# Real original smooth normalized solutions of the actual scalar T* T

A real-valued original smooth forcing with zero integral has a real-valued
original globally smooth solution of the actual positive scalar operator.
The domain is proved by the accepted smooth-domain theorem. Reality is proved
by taking the original smooth real projection and computing its actual
Hessian-trace action. The integral is exactly zero for the original arbitrary
positive smooth geometric area, with explicit preconnectedness for existence.

The four distinct held arithmetic inputs in the imported smooth-domain and
smooth-reconstruction closures retain their original publication gates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

-- Only the public comparison laws are needed below.
attribute [local irreducible] complexFibreUnitLineScalarAreaL2Equiv

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarRealCorrectionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarRealCorrectionPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarRealCorrectionPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 μ
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "Δ" => complexFibreSmoothScalarLaplacian C σ hSmooth A

/-- The original scalar a.e.-class map is injective, by its proved genuine
unit-line Hilbert embedding and original smooth-core equivalence. -/
theorem complexFibreSmoothScalarToAreaL2_injective : Function.Injective J := by
  intro f g hfg
  have h : complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) =
      complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g)) := by
    apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
    rw [complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f,
      complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A g]
    exact hfg
  have h' := (complexFibreLineL2Embedding C σ hSmooth O P A H).injective h
  have h'' := (complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm.injective h'
  exact (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).injective h''

/-- An original smooth graph solution satisfies the computed smooth equation
pointwise, not merely after choosing an L2 representative. -/
theorem complexFibreSmoothScalarLaplacian_eq_of_positiveGraph
    (u f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hu : (J u, J f) ∈ (L).graph) : Δ u = f := by
  have hg := (L).mem_graph
    ⟨J u, complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A u⟩
  have haction := (L).mem_graph_snd_inj hg hu rfl
  rw [complexFibreScalarPositiveDbar_smooth_laplacian C σ hSmooth P A u] at haction
  exact complexFibreSmoothScalarToAreaL2_injective C σ hSmooth P A haction

/-- Real projection of an original normalized smooth graph solution has the
same actual action, is pointwise real, and retains exact zero integral.
There is no reality-preserving-operator assumption or supplied domain premise. -/
theorem complexFibreSmoothScalar_real_meanZero_correction
    (u f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hu : (J u, J f) ∈ (L).graph)
    (hu0 : (∫ p, u.val p ∂μ) = 0)
    (hf : ∀ p, (f.val p).im = 0) :
    ∃ v : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (∀ p, (v.val p).im = 0) ∧
      Δ v = f ∧
      (J v, J f) ∈ (L).graph ∧
      (∫ p, v.val p ∂μ) = 0 := by
  let v := complexFibreSmoothScalarRealPart C σ hSmooth u
  have huL : Δ u = f :=
    complexFibreSmoothScalarLaplacian_eq_of_positiveGraph C σ hSmooth P A u f hu
  have hvL : Δ v = f := by
    rw [complexFibreSmoothScalarLaplacian_realPart C σ hSmooth A u, huL,
      complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f hf]
  have hvg := (L).mem_graph
    ⟨J v, complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A v⟩
  rw [complexFibreScalarPositiveDbar_smooth_laplacian C σ hSmooth P A v, hvL] at hvg
  exact ⟨v, complexFibreSmoothScalarRealPart_im C σ hSmooth u, hvL, hvg,
    complexFibreSmoothScalarRealPart_integral_zero C σ hSmooth A P u hu0⟩

/-- The actual normalized inverse and proved graph regularity give a real
original globally smooth correction to every real original smooth mean-zero
forcing. Preconnectedness is explicit, and the arbitrary area A is unchanged. -/
theorem complexFibreScalar_exists_real_smooth_meanZero_solution
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (hf0 : (∫ p, f.val p ∂μ) = 0) :
    ∃ v : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (∀ p, (v.val p).im = 0) ∧
      Δ v = f ∧
      (J v, J f) ∈ (L).graph ∧
      (∫ p, v.val p ∂μ) = 0 := by
  have hfL2 : (∫ p, (J f) p ∂μ) = 0 :=
    (integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f)).trans hf0
  obtain ⟨u, hu, _⟩ := complexFibreScalarMeanZeroInverse_existsUnique
    C σ hSmooth P A hConnected (J f) hfL2
  obtain ⟨t, ht⟩ := complexFibreScalarPositiveDbar_graph_exists_smooth_input
    C σ hSmooth P A u f hu.1
  have htgraph : (J t, J f) ∈ (L).graph := by rw [ht]; exact hu.1
  have ht0 : (∫ p, t.val p ∂μ) = 0 := by
    calc
      _ = ∫ p, (J t) p ∂μ :=
        (integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t)).symm
      _ = ∫ p, u p ∂μ := by rw [ht]
      _ = 0 := hu.2
  exact complexFibreSmoothScalar_real_meanZero_correction C σ hSmooth P A t f htgraph ht0 hf

end ArithCoh.Archimedean
