module
public import RequestProject.Parshin.Ramification.Gram
public import RequestProject.Parshin.Ramification.K4
public import RequestProject.Parshin.Ramification.Tensor
public import RequestProject.Parshin.Ramification.Transition

/-! # Ramification iteration: arithmetic deduction interface
Standard geometry supplies degree, integral determinant ideal, compatible
skeleta and Hodge restriction. The numerical height bound is not an input.
This interface does not yet construct the global Hodge restriction data.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
namespace ArithCoh.Parshin.Ramification

theorem finite_degree_with_ideal {c product scaleNorm rootNorm idealNorm D : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < rootNorm) (hI : 1 ≤ idealNorm)
    (hscale : scaleNorm = (2^6*c^2)^d) (hroot : rootNorm^2 = product^d)
    (hdegree : D = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ)) :
    D = 2*Real.log c+6*Real.log 2-1/2*Real.log product-Real.log idealNorm/(d:ℝ) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hs : Real.log scaleNorm = (d:ℝ)*(6*Real.log 2+2*Real.log c) := by
    rw [hscale,Real.log_pow,Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow]
    norm_num
  have hl := congrArg Real.log hroot
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  rw [hdegree,Real.log_mul (by linarith) (ne_of_gt hr),hs]
  apply (div_eq_iff (ne_of_gt hdR)).mpr
  field_simp
  nlinarith

/-- Standard normalized finite-degree inputs and lower Hodge blocks suffice
for the arithmetic theorem. The two block estimates must be supplied by
restriction geometry; this theorem does not claim to construct that geometry. -/
theorem frey_height_from_blocks {c k product scaleNorm rootNorm idealNorm D h G blockDet scalar : ℝ}
    {d : ℕ} (hc : 0 < c) (hk : 0 < k) (hh : k ≤ 1/2) (hd : 0 < d)
    (hp : product = c^3*k*(1-k)) (hr : 0 < rootNorm) (hI : 1 ≤ idealNorm)
    (hscale : scaleNorm = (2^6*c^2)^d) (hroot : rootNorm^2 = product^d)
    (hdegree : D = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ))
    (hheight : h = D-1/2*Real.log G) (hblock : G = blockDet*scalar)
    (hminus : 2*Real.pi^2*(2+k)^2/(k*P k*Real.sqrt (P k)) ≤ blockDet)
    (hscalar : 6*Real.pi/P k+32*Real.pi/9*max 0 (Real.log (1/(4*k))) ≤ scalar) :
    h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-Real.log idealNorm/(d:ℝ) := by
  have hfinite := finite_degree_with_ideal hc hd hr hI hscale hroot hdegree
  have hG := block_gram_bound hk hh hblock hminus hscalar
  exact improved_height hc hk hh hp (by rw [hheight]; ring)
    hfinite (arch_from_gram hk hh hG)

/-- The coefficient-two conclusion keeps both favorable residual terms. -/
theorem frey_final {a b c k h e Δ δ J : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b)
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-J)
    (hD : Real.log (a*b*c)-4*Real.log 2 ≤ Δ) :
    e+Δ+δ ≤ 6*Real.log c+sumConstant-6*Real.log (gain k)-12*J ∧
    e ≤ 2*Δ-δ+bmyConstant-6*Real.log (gain k)-12*J := by
  exact ⟨improved_sum hN hH,improved_bmy hN hH (log_c_discriminant ha hb hc hD)⟩

theorem frey_final_absolute {c k h e Δ δ J : ℝ}
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-J)
    (hbudget : 2*Real.log c ≤ Δ+5*Real.log 2) (hJ : 0 ≤ J) :
    e ≤ 2*Δ+|δ|+bmyConstant-6*Real.log (gain k) := by
  have hf := improved_bmy hN hH hbudget
  have ha := neg_le_abs δ
  linarith

/-- Measurements and standard restriction interfaces for each embedding.
No final height, block determinant, or global discriminant estimate is a
field. Construction of these data from the curve remains a geometric task. -/
structure FreyRestrictionData (c k product h : ℝ) where
  d : ℕ
  degreePositive : 0 < d
  scaleNorm : ℝ
  rootNorm : ℝ
  idealNorm : ℝ
  finiteDegree : ℝ
  u : ℝ
  v : ℝ
  rootPositive : 0 < rootNorm
  idealIntegral : 1 ≤ idealNorm
  scaleFormula : scaleNorm = (2^6*c^2)^d
  rootFormula : rootNorm^2 = product^d
  finiteFormula : finiteDegree = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ)
  uPositive : 0 < u
  vPositive : 0 < v
  uFourth : u^4 = 2*k^2*(1+k)
  vFourth : v^4 = 2*(2-k)
  remainder : Fin d → Matrix (Fin 2) (Fin 2) ℂ
  remainderPositive : ∀ σ, (remainder σ).PosSemidef
  scalar : Fin d → ℝ
  gram : Fin d → ℝ
  orthogonalBlocks : ∀ σ, gram σ =
    (twoDiskGram k (4*Real.pi*k^2/u^6) (4*Real.pi/v^6)+remainder σ).det.re*scalar σ
  disk₀ : Fin d → Fin 4 → ℂ → ℂ
  disk₁ : Fin d → Fin 4 → ℂ → ℂ
  holomorphic₀ : ∀ σ s, DifferentiableOn ℂ (disk₀ σ s) (Metric.ball 0 k)
  holomorphic₁ : ∀ σ s, DifferentiableOn ℂ (disk₁ σ s) (Metric.ball 0 1)
  value₀ : ∀ σ s, ‖disk₀ σ s 0‖^2 = 1/u^4
  value₁ : ∀ σ s, ‖disk₁ σ s 0‖^2 = 1/v^4
  scalarRestriction : ∀ σ r₀ r₁,0 < r₀ → r₀ < k → 0 < r₁ → r₁ < 1 →
    (∑ s,radialDiskEnergy (disk₀ σ s) 0 r₀)+
    (∑ s,radialDiskEnergy (disk₁ σ s) 0 r₁)+annulusLowerMass k ≤ scalar σ
  heightFormula : h = finiteDegree-(∑ σ,Real.log (gram σ))/(2*d)

def FreyRestrictionData.residual {c k product h : ℝ} (data : FreyRestrictionData c k product h) :=
  Real.log data.idealNorm/(data.d:ℝ)

theorem FreyRestrictionData.residual_nonneg {c k product h : ℝ}
    (data : FreyRestrictionData c k product h) : 0 ≤ data.residual := by
  unfold FreyRestrictionData.residual
  exact div_nonneg (Real.log_nonneg data.idealIntegral) (Nat.cast_nonneg _)

theorem FreyRestrictionData.bound {c k product h : ℝ}
    (data : FreyRestrictionData c k product h) (hc : 0 < c) (hk : 0 < k) (hh : k ≤ 1/2)
    (hp : product = c^3*k*(1-k)) :
    h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-data.residual := by
  have hfinite := finite_degree_with_ideal hc data.degreePositive data.rootPositive
    data.idealIntegral data.scaleFormula data.rootFormula data.finiteFormula
  have harch : ∀ σ, -1/2*Real.log (data.gram σ) ≤
      1/2*Real.log k+arch k-1/2*Real.log (gain k) := by
    intro σ
    apply arch_from_gram hk hh
    apply block_gram_bound hk hh (data.orthogonalBlocks σ)
    · exact frey_minus_from_disks hk hh data.uPositive data.vPositive data.uFourth
        data.vFourth (data.remainder σ) (data.remainderPositive σ)
    · exact scalar_from_disks_annulus hk hh data.uFourth data.vFourth
        (data.disk₀ σ) (data.disk₁ σ) (data.holomorphic₀ σ) (data.holomorphic₁ σ)
        (data.value₀ σ) (data.value₁ σ) (data.scalarRestriction σ)
  have hs := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Fin data.d))) => harch σ)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have hdR : (0:ℝ) < data.d := by exact_mod_cast data.degreePositive
  have havg : -(∑ σ,Real.log (data.gram σ))/(2*data.d) ≤
      1/2*Real.log k+arch k-1/2*Real.log (gain k) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  exact improved_height hc hk hh hp (data.heightFormula.trans (by ring))
    hfinite havg

/-- Full arithmetic composition. Circle lengths, j-valuations, and local
Hodge restriction are explicit standard interfaces; the two final bounds
are derived rather than supplied. -/
theorem frey_from_restrictions_and_skeleta {a b c k h e Δ δ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b)
    (hk : 0 < k) (hh : k ≤ 1/2) (hp : a*b*c = c^3*k*(1-k))
    (hN : noether 3 h e Δ δ) (data : FreyRestrictionData c k (a*b*c) h)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (two : ι) (m localδ weight jval : ι → ℝ)
    (hm : ∀ i,0 ≤ m i) (hw : ∀ i,0 ≤ weight i) (htwo : weight two = Real.log 2)
    (hj : ∀ i,-jval i = 2*m i-(if i=two then 8 else 0))
    (skeleta : ∀ i,CircleCoverData 2 (localδ i) (max 0 (-jval i)))
    (hfactor : Real.log (a*b*c) = ∑ i,m i*weight i)
    (hstable : (∑ i,localδ i*weight i) ≤ Δ) :
    h ≤ 1/2*Real.log c+heightConstant-1/2*Real.log (gain k)-data.residual ∧
    e+Δ+δ ≤ 6*Real.log c+sumConstant-6*Real.log (gain k)-12*data.residual ∧
    Real.log (a*b*c)-4*Real.log 2 ≤ Δ ∧
    e ≤ 2*Δ-δ+bmyConstant-6*Real.log (gain k)-12*data.residual := by
  have hcpos : 0 < c := by linarith
  have hH := data.bound hcpos hk hh hp
  have hD := discriminant_from_skeleta two m localδ weight jval hm hw htwo hj
    skeleta hfactor hstable
  have hf := frey_final ha hb hc hN hH hD
  exact ⟨hH,hf.1,hD,hf.2⟩

end ArithCoh.Parshin.Ramification
