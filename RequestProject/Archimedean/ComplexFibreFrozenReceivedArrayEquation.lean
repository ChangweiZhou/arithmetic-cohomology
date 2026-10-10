module

public import RequestProject.Archimedean.ComplexFibreLocalFrozenIntegratedEquation
public import RequestProject.Archimedean.ComplexFibreFrozenReceivedArrayGraph

/-! Finite summation of the genuine local weak equation on arbitrary
chart-array inputs. The initial value is R M u, with the actual psi-cubed
multiplier, and the derivative is the original closed-graph derivative. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedArrayEquationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "GQ" => complexFibreFrozenReceivedArrayGraph C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "ds" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A

theorem complexFibreFrozenReceivedArray_integrated_test
    (v : ComplexFibreLineEnergySection C σ hSmooth L P A H)
    (u : P.frames → ChartL2) {t : ℝ} (ht : 0 < t) :
    ⟪emb v, R (Q t u)⟫_ℂ = ⟪emb v, R (M u)⟫_ℂ +
      ∫ s in Ioo 0 t, -⟪ds v, D (GQ s u)⟫_ℂ + ⟪emb v, R (E s u)⟫_ℂ := by
  classical
  let f := complexFibreLineEnergySectionEquiv C σ hSmooth L P A H v
  let F := fun j : P.frames => complexFibreReceivingTestFunctional C σ hSmooth L P A H f j
  let m := innerSL ℂ (ds v)
  let q := fun j : P.frames => F j (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t (u j))
  let e := fun j : P.frames => fun s => F j
    (complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j s (u j))
  let d := fun j : P.frames => fun s => m
    (D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j s (u j)))
  have heq (j : P.frames) :
      q j = F j (complexFibreFrozenLocalMultiplier C σ hSmooth L P j (u j)) +
        ∫ s in Ioo 0 t, e j s - d j s := by
    simpa only [q, e, d, F, f, m, LinearEquiv.symm_apply_apply] using
      complexFibreLocalFrozenHeatOperator_integrated_test_allL2 C σ hSmooth L P A H j f (u j) ht
  have hei (j : P.frames) : IntegrableOn (e j) (Ioo 0 t) :=
    (F j).integrable_comp
      (complexFibreLocalFrozenResidualFamily_integrableOn C σ hSmooth L P A H j (u j) ht)
  have hdi (j : P.frames) : IntegrableOn (d j) (Ioo 0 t) :=
    m.integrable_comp (complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
      C σ hSmooth L P A H j (u j) ht)
  have hq : (∑ j : P.frames, q j) = ⟪emb v, R (Q t u)⟫_ℂ := by
    rw [complexFibreFrozenChartKernelOperator_received]
    simp only [q, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFiniteChartSynthesis_apply, complexFibreFrozenChartDiagonal_apply,
      inner_sum, complexFibreFrozenResidualReceivingMap]
  have hi : (∑ j : P.frames, F j (complexFibreFrozenLocalMultiplier C σ hSmooth L P j (u j))) =
      ⟪emb v, R (M u)⟫_ℂ := by
    simp only [F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFiniteChartSynthesis_apply, complexFibreFrozenChartMultiplier_apply,
      inner_sum, complexFibreFrozenResidualReceivingMap]
  have he (s : ℝ) : (∑ j : P.frames, e j s) = ⟪emb v, R (E s u)⟫_ℂ := by
    rw [complexFibreFrozenResidualChartFamily_received]
    simp only [e, F, f, complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      complexFibreFiniteChartSynthesis_apply, inner_sum, complexFibreFrozenResidualReceivingMap]
  have hd (s : ℝ) : (∑ j : P.frames, d j s) = ⟪ds v, D (GQ s u)⟫_ℂ := by
    simp only [complexFibreFrozenReceivedArrayGraph, d, m, map_sum, inner_sum]
    rfl
  rw [← hq, ← hi]
  calc
    _ = (∑ j : P.frames, F j (complexFibreFrozenLocalMultiplier C σ hSmooth L P j (u j))) +
        ∑ j : P.frames, ∫ s in Ioo 0 t, e j s - d j s := by
      simp_rw [heq]
      exact Finset.sum_add_distrib
    _ = (∑ j : P.frames, F j (complexFibreFrozenLocalMultiplier C σ hSmooth L P j (u j))) +
        ∫ s in Ioo 0 t, ∑ j : P.frames, (e j s - d j s) := by
      congr 1
      exact (integral_finset_sum Finset.univ (fun j _ => (hei j).sub (hdi j))).symm
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      rw [Finset.sum_sub_distrib (fun j : P.frames => e j s) (fun j : P.frames => d j s), he s, hd s]
      ring

end ArithCoh.Archimedean
