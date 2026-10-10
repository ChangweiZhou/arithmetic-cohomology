module

public import RequestProject.Archimedean.ChartCompactSchurColumns
public import RequestProject.Archimedean.HeatFiniteSupportSchur
public import RequestProject.Archimedean.HeatKernelSchurKernelUniqueness
public import RequestProject.Archimedean.FiniteChartPlaneCountableHilbertBasis

/-! A genuine identity of compact L2 column integrals determines every
value of the continuous kernels. Joint L2 uniqueness is used before the
full-support continuity argument, so the conclusion includes the diagonal. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter

namespace ArithCoh.Archimedean

theorem compactKernel_eq_add_of_column_integrals
    (K F : ℂ → ℂ → ℂ) (S T : Set ℂ) (hS : IsCompact S) (hT : IsCompact T)
    (hKc : Continuous (Function.uncurry K)) (hFc : Continuous (Function.uncurry F))
    (hKt : ∀ x y, x ∉ S → K x y = 0) (hKs : ∀ x y, y ∉ T → K x y = 0)
    (hFt : ∀ x y, x ∉ S → F x y = 0) (hFs : ∀ x y, y ∉ T → F x y = 0)
    (Kcol Fcol : ℂ → Lp ℂ 2 (volume : Measure ℂ))
    (hKcol : ∀ y, (Kcol y : ℂ → ℂ) =ᵐ[volume] fun x => K x y)
    (hFcol : ∀ y, (Fcol y : ℂ → ℂ) =ᵐ[volume] fun x => F x y)
    (G : L2SchurKernel (volume : Measure ℂ) volume)
    (hGc : Continuous (Function.uncurry G.kernel))
    (hG : MemLp (Function.uncurry G.kernel) 2 ((volume : Measure ℂ).prod volume))
    (heq : ∀ u : Lp ℂ 2 (volume : Measure ℂ), (∫ y : ℂ, u y • Kcol y) =
      G.operator u + ∫ y : ℂ, u y • Fcol y) :
    ∀ x y, K x y = G.kernel x y + F x y := by
  classical
  obtain ⟨BK,hBK,hKb⟩ := exists_bound_compact_kernel K S T hS hT hKc hKt hKs
  obtain ⟨BF,hBF,hFb⟩ := exists_bound_compact_kernel F S T hS hT hFc hFt hFs
  let SK := finiteSupportSchurKernel volume volume K hKc.measurable S T
    hS.measurableSet hT.measurableSet hS.measure_ne_top hT.measure_ne_top BK hBK hKb hKt hKs
  let SF := finiteSupportSchurKernel volume volume F hFc.measurable S T
    hS.measurableSet hT.measurableSet hS.measure_ne_top hT.measure_ne_top BF hBF hFb hFt hFs
  have hSK : MemLp (Function.uncurry SK.kernel) 2 ((volume : Measure ℂ).prod volume) :=
    finiteSupportSchurKernel_memLp volume volume K hKc.measurable S T
      hS.measurableSet hT.measurableSet hS.measure_ne_top hT.measure_ne_top BK hBK hKb hKt hKs
  have hSF : MemLp (Function.uncurry SF.kernel) 2 ((volume : Measure ℂ).prod volume) :=
    finiteSupportSchurKernel_memLp volume volume F hFc.measurable S T
      hS.measurableSet hT.measurableSet hS.measure_ne_top hT.measure_ne_top BF hBF hFb hFt hFs
  have hki (u : Lp ℂ 2 (volume : Measure ℂ)) : SK.operator u = ∫ y : ℂ, u y • Kcol y :=
    compactSchur_operator_eq_integral_columns SK Kcol S T hS hT hKcol hKt hKs hKc hBK hKb u
  have hfi (u : Lp ℂ 2 (volume : Measure ℂ)) : SF.operator u = ∫ y : ℂ, u y • Fcol y :=
    compactSchur_operator_eq_integral_columns SF Fcol S T hS hT hFcol hFt hFs hFc hBF hFb u
  have hop : (SK.difference SF).operator = G.operator := by
    rw [L2SchurKernel.difference_operator]
    apply ContinuousLinearMap.ext
    intro u
    change SK.operator u - SF.operator u = G.operator u
    rw [hki,hfi]
    exact sub_eq_iff_eq_add.mpr (heq u)
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨s,b,hb⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℂ))
  letI : Countable s := complexOrthonormal_index_countable b.orthonormal
  have hk := (SK.difference SF).kernel_eq_of_operator_eq_of_continuous G b
    (hSK.sub hSF) hG hop (hKc.sub hFc) hGc
  intro x y
  have hxy := congrFun (congrFun hk x) y
  change K x y - F x y = G.kernel x y at hxy
  exact sub_eq_iff_eq_add.mp hxy

end ArithCoh.Archimedean
