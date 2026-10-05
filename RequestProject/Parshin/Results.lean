module
public import RequestProject.Parshin.MultipointAnalysis
public import RequestProject.Parshin.EvaluationSelection
public import RequestProject.Parshin.FreyNodes
public import RequestProject.Parshin.FreyOddPart
public import RequestProject.Parshin.JetComparison
public import RequestProject.Parshin.FreyFiniteArithmetic
public import RequestProject.Parshin.FreyDiscriminant

/-! # The three papers, in order, from explicit standard input data

These are conditional proofs of the deductions, as requested on 2026-10-04.
The numbers are not attached to a Lean arithmetic-surface object yet. The
standard geometric realizations remain the future end-to-end stage. No new
axioms or hidden conclusion fields are introduced.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin

/-- Original paper's height, signed sum, and coefficient-23 bounds. The
arithmetic degree formulas, root norms, Hadamard, and odd-prime stable-node
contributions are the input interface. -/
theorem original_frey_results {c k h e Δ δ D arch scaleNorm idealNorm u v N : ℝ}
    {d : ℕ} (hc : 0 < c) (hk : 0 < k) (hk1 : k < 1) (hd : 0 < d)
    (hJ : 1 ≤ idealNorm) (hscale : scaleNorm = (2^6*c^2)^d)
    (hfiniteDegree : D = (Real.log scaleNorm-Real.log idealNorm)/(d:ℝ))
    (hdegree : h = D+arch) (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*(2-k)) (hv4 : v^4 = 6*(3-k))
    (hHadamard : arch ≤ -Real.log (2/(u^5*v^3))-Real.log 2-3/2*Real.log Real.pi)
    (hNoether : noether 3 h e Δ δ) (hN : 0 < N)
    (hsize : c ≤ 2*N) (hoddNodes : Real.log N ≤ Δ) :
    h ≤ 2*Real.log c+primitiveHeightConstant ∧
    e+Δ+δ ≤ 24*Real.log c+primitiveSumConstant ∧
    e ≤ 23*Δ-δ+primitiveBMYConstant := by
  have hD := original_finite_from_norms hc hd hJ hscale hfiniteDegree
  have hA := primitive_arch_from_evaluation hu hv hu4 hv4 hHadamard
  have hH := primitive_height hk hk1 hdegree hD hA
  have hbudget := odd_discriminant_log hc hN hsize hoddNodes
  exact ⟨hH, primitive_sum hNoether hH, primitive_bmy hNoether hH hbudget⟩

/-- The model/evaluation refinement alone, ending with coefficient 5.
The exact intersection and root-product norm are proved in FreyLattice and
FreyFiniteArithmetic; the interface here records their geometric realization. -/
theorem refined_frey_height {c k product h D arch scaleNorm rootNorm idealNorm u v : ℝ}
    {d : ℕ} (hc : 0 < c) (hk : 0 < k) (hkhalf : k ≤ 1/2)
    (hproduct : product = c^3*k*(1-k)) (hd : 0 < d)
    (hr : 0 < rootNorm) (hJ : 1 ≤ idealNorm)
    (hscale : scaleNorm = (2^6*c^2)^d) (hroot : rootNorm^2 = product^d)
    (hfiniteDegree : D = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ))
    (hdegree : h = D+arch) (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k))
    (hHadamard : arch ≤ -Real.log (2*(2+k)/(u^5*v^3))
      -2*Real.log k-3/2*Real.log Real.pi) :
    h ≤ 1/2*Real.log c+refinedHeightConstant := by
  have hD := refined_finite_from_norms hc hd hr hJ hscale hroot hfiniteDegree
  have hA := adaptive_arch_from_evaluation hk (by linarith) hu hv hu4 hv4 hHadamard
  exact refined_height hc hk hkhalf hproduct hdegree hD hA

/-- Geometric norm/degree and analytic Hadamard input interface. It contains
no asserted height inequality. The parameter is fixed to b/c, rather than
assuming the cancellation identity abc=c³k(1-k). -/
structure AdaptiveHeightData (a b c h : ℝ) where
  d : ℕ
  degreePositive : 0 < d
  D : ℝ
  arch : ℝ
  scaleNorm : ℝ
  rootNorm : ℝ
  idealNorm : ℝ
  rootPositive : 0 < rootNorm
  idealIntegral : 1 ≤ idealNorm
  scale : scaleNorm = (2^6*c^2)^d
  root : rootNorm^2 = (a*b*c)^d
  finiteDegree : D = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ)
  degree : h = D+arch
  u : ℝ
  v : ℝ
  uPositive : 0 < u
  vPositive : 0 < v
  uPower : u^4 = 2*(b/c)^2*(1+b/c)
  vPower : v^4 = 2*(2-b/c)
  hadamard : arch ≤ -Real.log (2*(2+b/c)/(u^5*v^3))
    -2*Real.log (b/c)-3/2*Real.log Real.pi

theorem normalized_product {a b c : ℝ} (hc : c = a+b) (hcn : c ≠ 0) :
    a*b*c = c^3*(b/c)*(1-b/c) := by
  field_simp
  rw [hc]
  ring

theorem AdaptiveHeightData.bound {a b c h : ℝ} (data : AdaptiveHeightData a b c h)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b) (horder : b ≤ a) :
    h ≤ 1/2*Real.log c+refinedHeightConstant := by
  have hcpos : 0 < c := by linarith
  have hk : 0 < b/c := div_pos (by linarith) hcpos
  have hkhalf : b/c ≤ 1/2 := (div_le_iff₀ hcpos).mpr (by linarith)
  exact refined_frey_height hcpos hk hkhalf (normalized_product hc (ne_of_gt hcpos))
    data.degreePositive data.rootPositive data.idealIntegral data.scale data.root
    data.finiteDegree data.degree data.uPositive data.vPositive data.uPower data.vPower data.hadamard

/-- Standard compatible-skeleton data, deliberately below the desired
circle bound: harmonic flow, bridge cuts, degree and edge expansion rules,
and the standard stable cycle-core length identification.
Empty target type is permitted when the Tate circle has length zero. -/
structure CircleCoverData (N δ ℓ : ℝ) where
  targetCount : ℕ
  fibreCount : Fin targetCount → ℕ
  fibrePositive : ∀ e, 0 < fibreCount e
  expansion : (e : Fin targetCount) → Fin (fibreCount e) → ℝ
  length : (e : Fin targetCount) → Fin (fibreCount e) → ℝ
  targetLength : Fin targetCount → ℝ
  expansionPositive : ∀ e j, 0 < expansion e j
  degree : ∀ e, (∑ j, expansion e j) = N
  targetNonnegative : ∀ e, 0 ≤ targetLength e
  lengthRule : ∀ e j, length e j = targetLength e / expansion e j
  vertexCount : ℕ
  sourceCount : ℕ
  src : Fin sourceCount → Fin vertexCount
  dst : Fin sourceCount → Fin vertexCount
  flow : Fin sourceCount → ℝ
  harmonic : ∀ v, divergence src dst flow v = 0
  bridge : Fin sourceCount → Bool
  bridgeCut : ∀ b, bridge b = true → ∃ S : Finset (Fin vertexCount),
    src b ∈ S ∧ dst b ∉ S ∧ ∀ e, e ≠ b → (src e ∈ S ↔ dst e ∈ S)
  sourceLength : Fin sourceCount → ℝ
  sourceNonnegative : ∀ e, 0 ≤ sourceLength e
  mapped : Fin sourceCount → Bool
  mappedFlow : ∀ e, mapped e = true → flow e ≠ 0
  mappingAccounting : (∑ e, ∑ j, length e j) =
    ∑ e, if mapped e then sourceLength e else 0
  stableCycles : (∑ e, if bridge e then 0 else sourceLength e) ≤ δ
  totalTarget : (∑ e, targetLength e) = ℓ

/-- Derived circle bound; no conclusion field occurs in CircleCoverData. -/
theorem CircleCoverData.bound {N δ ℓ : ℝ} (data : CircleCoverData N δ ℓ) : ℓ/N ≤ δ := by
  letI : ∀ e, Nonempty (Fin (data.fibreCount e)) := fun e =>
    ⟨⟨0, data.fibrePositive e⟩⟩
  have hcore : (∑ e, ∑ j, data.length e j) ≤ δ := by
    rw [data.mappingAccounting]
    apply le_trans _ data.stableCycles
    apply Finset.sum_le_sum
    intro e he
    by_cases hm : data.mapped e = true
    · have hb : data.bridge e ≠ true := by
        intro hb
        obtain ⟨S, hs, ht, hc⟩ := data.bridgeCut e hb
        exact data.mappedFlow e hm
          (bridge_flow_zero data.src data.dst data.flow S e data.harmonic hs ht hc)
      simp [hm, hb]
    · by_cases hb : data.bridge e = true
      · simp [hm, hb]
      · simpa [hm, hb] using data.sourceNonnegative e
  have h := finite_cover_circle data.expansion data.length data.targetLength
    data.expansionPositive data.degree data.targetNonnegative data.lengthRule hcore
  simpa only [data.totalTarget] using h

/-- The full discriminant lower bound from per-prime compatible skeleta and
the proved j-valuation. The input supplies neither local δ≥m nor a global
lower bound. `m` is the valuation of abc and weight is log of the prime norm. -/
theorem discriminant_from_skeleta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (two : ι) (m δ weight jval : ι → ℝ) {Δ logProduct : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hweight : ∀ i, 0 ≤ weight i)
    (htwo : weight two = Real.log 2)
    (hvaluation : ∀ i, -jval i = 2*m i-(if i=two then 8 else 0))
    (skeleta : ∀ i, CircleCoverData 2 (δ i) (max 0 (-jval i)))
    (hfactorization : logProduct = ∑ i, m i*weight i)
    (hstable : (∑ i, δ i*weight i) ≤ Δ) : logProduct-4*Real.log 2 ≤ Δ := by
  have hodd : ∀ i, i ≠ two → m i ≤ δ i := by
    intro i hi
    have hc := (skeleta i).bound
    rw [hvaluation, if_neg hi, sub_zero] at hc
    exact odd_local_discriminant (hm i) hc
  have h2 : max (m two-4) 0 ≤ δ two := by
    have hc := (skeleta two).bound
    rw [hvaluation, if_pos rfl] at hc
    exact two_local_discriminant hc
  exact discriminant_lower two m δ weight hweight htwo hodd h2 hfactorization hstable

/-- Last step of the refined paper, using the independently proved height
and skeletal discriminant bounds. -/
theorem refined_frey_final {a b c h e Δ δ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b)
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+refinedHeightConstant)
    (hD : Real.log (a*b*c)-4*Real.log 2 ≤ Δ) :
    e+Δ+δ ≤ 6*Real.log c+refinedSumConstant ∧
    e ≤ 2*Δ-δ+refinedBMYConstant := by
  exact ⟨refined_sum hN hH, refined_bmy hN hH (log_c_discriminant ha hb hc hD)⟩
/-- Composed final result: no intermediate height or discriminant bound is
assumed. Standard input measurements and compatible skeleta suffice. -/
theorem refined_frey_from_inputs {a b c h e Δ δ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b) (horder : b ≤ a)
    (hN : noether 3 h e Δ δ) (heightData : AdaptiveHeightData a b c h)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (two : ι) (m localδ weight jval : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hweight : ∀ i, 0 ≤ weight i)
    (htwo : weight two = Real.log 2)
    (hvaluation : ∀ i, -jval i = 2*m i-(if i=two then 8 else 0))
    (skeleta : ∀ i, CircleCoverData 2 (localδ i) (max 0 (-jval i)))
    (hfactorization : Real.log (a*b*c) = ∑ i, m i*weight i)
    (hstable : (∑ i, localδ i*weight i) ≤ Δ) :
    h ≤ 1/2*Real.log c+refinedHeightConstant ∧
    e+Δ+δ ≤ 6*Real.log c+refinedSumConstant ∧
    Real.log (a*b*c)-4*Real.log 2 ≤ Δ ∧
    e ≤ 2*Δ-δ+refinedBMYConstant := by
  have hH := heightData.bound ha hb hc horder
  have hD := discriminant_from_skeleta two m localδ weight jval hm hweight htwo
    hvaluation skeleta hfactorization hstable
  have hfinal := refined_frey_final ha hb hc hN hH hD
  exact ⟨hH, hfinal.1, hD, hfinal.2⟩
end ArithCoh.Parshin
