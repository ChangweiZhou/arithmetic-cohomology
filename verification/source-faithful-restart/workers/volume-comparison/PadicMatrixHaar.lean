import PadicScalarHaar

/-!
# Actual p-adic linear change of Haar measure

This is the arithmetic measure-theoretic determinant bridge required by
IUT III Remark3.9.5(vii), Ob3. It extends the actual one-dimensional Haar
modulus to finite Q_p tensor-coordinate spaces, using diagonal matrices and
transvections, then transports to an arbitrary finite-dimensional Q_p space.

The proof follows Mathlib's real change-of-variables proof, with the actual
p-adic scalar modulus in place of the real absolute value. No pilot or desired
volume comparison appears among the hypotheses.
-/

noncomputable section

namespace Iut.SourceFaithful.PadicMatrixHaar

open MeasureTheory MeasureTheory.Measure Matrix Set
open Iut.LocalConstruct Iut.SourceFaithful.PadicScalarHaar
open scoped ENNReal NNReal

variable (p : ℕ) [Fact p.Prime]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

/-- Actual diagonal Q_p matrices scale product Haar measure by their determinant norm. -/
theorem norm_smul_map_diagonal {D : ι → ℚ_[p]} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal ‖det (diagonal D)‖ •
      Measure.map (toLin' (diagonal D)) (Measure.pi fun _ : ι => μ) =
        Measure.pi fun _ : ι => μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  simp only [det_diagonal, Measure.coe_smul, smul_eq_mul, Pi.smul_apply]
  rw [Measure.map_apply _ (MeasurableSet.univ_pi hs)]
  swap
  · exact (LinearMap.continuous_on_pi _).measurable
  have hpre : (toLin' (diagonal D) ⁻¹' Set.pi Set.univ s) =
      Set.pi Set.univ fun i => (D i * ·) ⁻¹' s i := by
    ext f
    simp only [LinearMap.coe_proj, smul_eq_mul, LinearMap.smul_apply, mem_univ_pi,
      mem_preimage, LinearMap.pi_apply, diagonal_toLin']
  have hscalar : ∀ i, ENNReal.ofReal ‖D i‖ * μ ((D i * ·) ⁻¹' s i) = μ (s i) := by
    intro i
    have hi : D i ≠ 0 := by
      simp only [det_diagonal, ne_eq] at h
      exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
    simpa only [ENNReal.coe_nnreal_eq, coe_nnnorm, Units.val_mk0]
      using nnnorm_mul_measure_preimage μ (Units.mk0 (D i) hi) (s i)
  rw [hpre, Measure.pi_pi, norm_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (D i),
    ← Finset.prod_mul_distrib]
  simp only [hscalar]

/-- Actual p-adic transvections preserve product Haar measure. -/
theorem measurePreserving_transvection (t : TransvectionStruct ι ℚ_[p]) :
    MeasurePreserving (toLin' t.toMatrix) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι => μ) := by
  have ht : Measurable (toLin' t.toMatrix) :=
    (toLin' t.toMatrix).continuous_of_finiteDimensional.measurable
  refine ⟨ht, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ => hs i
  rw [← Measure.pi_pi]
  simp_rw [← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with
  | mk ti tj hij tc =>
    simp [transvection, single_mulVec, hij.symm, ← Function.update_add,
      lintegral_add_right_eq_self fun xi => indicator (univ.pi s) 1
        (Function.update x ti xi)]

/-- The p-adic determinant controls the measure pushforward for every invertible matrix. -/
theorem map_matrix_pi_eq_norm_inv_smul {M : Matrix ι ι ℚ_[p]} (hM : det M ≠ 0) :
    Measure.map (toLin' M) (Measure.pi fun _ : ι => μ) =
      ENNReal.ofReal ‖(det M)⁻¹‖ • (Measure.pi fun _ : ι => μ) := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    conv_rhs => rw [← norm_smul_map_diagonal p μ hD]
    rw [smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul,
      inv_mul_cancel₀ hD, norm_one, ENNReal.ofReal_one, one_smul]
  · intro t
    simp_rw [Matrix.TransvectionStruct.det, inv_one, norm_one,
      ENNReal.ofReal_one, one_smul, (measurePreserving_transvection p μ t).map_eq]
  · intro A B _ _ hA hB
    rw [toLin'_mul, det_mul, LinearMap.coe_comp, ← Measure.map_map, hB,
      Measure.map_smul, hA, smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← norm_mul, mul_comm, mul_inv]
    · exact (LinearMap.continuous_on_pi _).measurable
    · exact (LinearMap.continuous_on_pi _).measurable

/-- Coordinate-free version on Q_p^ι. -/
theorem map_linearMap_pi_eq_norm_inv_smul {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p])}
    (hf : LinearMap.det f ≠ 0) :
    Measure.map f (Measure.pi fun _ : ι => μ) =
      ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • (Measure.pi fun _ : ι => μ) := by
  let M := LinearMap.toMatrix' f
  have hdet : LinearMap.det f = det M := by simp only [M, LinearMap.det_toMatrix']
  have hmap : f = toLin' M := by simp only [M, toLin'_toMatrix']
  rw [hdet, hmap]
  exact map_matrix_pi_eq_norm_inv_smul p μ (hdet ▸ hf)

variable {p}

/-- The same coordinate-space formula for ANY actual additive Haar measure. -/
theorem map_linearMap_addHaar_pi_eq_norm_inv_smul
    {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p])} (hf : LinearMap.det f ≠ 0)
    (ν : Measure (ι → ℚ_[p])) [ν.IsAddHaarMeasure] :
    Measure.map f ν = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • ν := by
  let π := Measure.pi fun _ : ι => (Measure.addHaar : Measure ℚ_[p])
  have hν : ν = Measure.addHaarScalarFactor ν π • π :=
    Measure.isAddLeftInvariant_eq_smul ν π
  rw [hν, Measure.map_smul,
    map_linearMap_pi_eq_norm_inv_smul p (Measure.addHaar : Measure ℚ_[p]) hf,
    smul_comm]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℚ_[p] E]
variable (ν : Measure E) [ν.IsAddHaarMeasure]

/-- The actual p-adic determinant formula on any finite-dimensional Q_p space. -/
theorem map_linearMap_addHaar_eq_norm_inv_smul {f : E →ₗ[ℚ_[p]] E}
    (hf : LinearMap.det f ≠ 0) :
    Measure.map f ν = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • ν := by
  let ι := Fin (Module.finrank ℚ_[p] E)
  let e := (Module.finBasis ℚ_[p] E).equivFunL
  let g : (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p]) :=
    e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  have hdet : LinearMap.det g = LinearMap.det f :=
    LinearMap.det_conj f e.toLinearEquiv
  have hfg : f = e.symm.toLinearMap.comp (g.comp e.toLinearMap) := by
    ext x
    simp [g]
  rw [← hdet] at hf ⊢
  simp only [hfg, LinearMap.coe_comp]
  change Measure.map (e.symm ∘ g ∘ e) ν = _
  have hg : Continuous g := g.continuous_of_finiteDimensional
  rw [← Measure.map_map e.symm.continuous.measurable (hg.comp e.continuous).measurable,
    ← Measure.map_map hg.measurable e.continuous.measurable]
  haveI : (Measure.map e ν).IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map ν e.continuous e.symm.continuous
  have hcomp : e.symm ∘ e = id := by ext x; simp
  rw [map_linearMap_addHaar_pi_eq_norm_inv_smul hf (Measure.map e ν),
    Measure.map_smul, Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    hcomp, Measure.map_id]

end FiniteDimensional

end Iut.SourceFaithful.PadicMatrixHaar
