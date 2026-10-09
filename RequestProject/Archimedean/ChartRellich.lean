module

public import RequestProject.Archimedean.ChartL2
public import RequestProject.Archimedean.Imported.EllipticPDE.FrechetKolmogorov

/-!
# Local Rellich compactness for the actual complex chart test functions

Real and imaginary L2 components are precompact by the proved grid-averaging
criterion. Recombination gives complex L2 precompactness. The orthonormal
coordinate isometry preserves volume and translations, so the result applies
to the original complex plane. No global curve compact embedding is assumed.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

abbrev ComplexEucL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

def complexEucTranslate {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    ComplexEucL2 n →ₗᵢ[ℝ] ComplexEucL2 n :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (· + h) (measurePreserving_add_right volume h)

theorem coeFn_complexEucTranslate {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    (g : ComplexEucL2 n) :
    (complexEucTranslate h g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x => g (x + h) := Lp.coeFn_compMeasurePreserving _ _

theorem eucComponent_translation {n : ℕ} (L : ℂ →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (g : ComplexEucL2 n) :
    transL2 h (L.compLp g) = L.compLp (complexEucTranslate h g) := by
  apply Lp.ext
  filter_upwards [coeFn_transL2 h (L.compLp g),
    L.coeFn_compLp (complexEucTranslate h g), coeFn_complexEucTranslate h g,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (L.coeFn_compLp' g)] with x htrans hcomp hshift hcompShift
  rw [htrans, hcomp, hshift]
  exact hcompShift

theorem totallyBounded_eucComponent {n : ℕ} (L : ℂ →L[ℝ] ℝ)
    (S : Set (ComplexEucL2 n)) {R M Λ : ℝ}
    (hbdd : ∀ g ∈ S, ‖g‖ ≤ M)
    (hsupp : ∀ g ∈ S, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R → g x = 0)
    (hmod : ∀ g ∈ S, ∀ h, ‖complexEucTranslate h g - g‖ ≤ Λ * ‖h‖) :
    TotallyBounded (L.compLp '' S) := by
  apply EllipticPdes.Analysis.totallyBounded_of_lipschitz_translation
    (R := R) (M := ‖L‖ * M) (Λ := ‖L‖ * Λ)
  · rintro _ ⟨g, hg, rfl⟩
    exact (L.norm_compLp_le g).trans (mul_le_mul_of_nonneg_left (hbdd g hg) (norm_nonneg L))
  · rintro _ ⟨g, hg, rfl⟩
    filter_upwards [L.coeFn_compLp g, hsupp g hg] with x hL hx
    intro hout
    rw [hL, hx hout, map_zero]
  · rintro _ ⟨g, hg, rfl⟩ h
    rw [eucComponent_translation]
    change ‖L.compLpL 2 volume (complexEucTranslate h g) - L.compLpL 2 volume g‖ ≤ _
    rw [← map_sub]
    exact (L.norm_compLp_le _).trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hmod g hg h) (norm_nonneg L))

def eucRecombine (n : ℕ) : EucL2 n × EucL2 n →L[ℝ] ComplexEucL2 n :=
  (Complex.ofRealCLM.compLpL 2 volume).coprod
    ((Complex.I • Complex.ofRealCLM).compLpL 2 volume)

theorem eucRecombine_components {n : ℕ} (g : ComplexEucL2 n) :
    eucRecombine n (Complex.reCLM.compLp g, Complex.imCLM.compLp g) = g := by
  change (Complex.ofRealCLM.compLp (Complex.reCLM.compLp g) +
    (Complex.I • Complex.ofRealCLM).compLp (Complex.imCLM.compLp g) :
      ComplexEucL2 n) = g
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp g))
      ((Complex.I • Complex.ofRealCLM).compLp (Complex.imCLM.compLp g)),
    Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    (Complex.I • Complex.ofRealCLM).coeFn_compLp (Complex.imCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g] with x hadd hr hi hre him
  simp only [hadd, Pi.add_apply, hr, hi, hre, him,
    Complex.ofRealCLM_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simpa only [mul_comm] using Complex.re_add_im (g x)

theorem totallyBounded_complexEuc {n : ℕ} (S : Set (ComplexEucL2 n)) {R M Λ : ℝ}
    (hbdd : ∀ g ∈ S, ‖g‖ ≤ M)
    (hsupp : ∀ g ∈ S, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R → g x = 0)
    (hmod : ∀ g ∈ S, ∀ h, ‖complexEucTranslate h g - g‖ ≤ Λ * ‖h‖) :
    TotallyBounded S := by
  have hr := totallyBounded_eucComponent Complex.reCLM S hbdd hsupp hmod
  have hi := totallyBounded_eucComponent Complex.imCLM S hbdd hsupp hmod
  have hcompact := ((hr.closure.isCompact_of_isClosed isClosed_closure).prod
    (hi.closure.isCompact_of_isClosed isClosed_closure)).image (eucRecombine n).continuous
  apply hcompact.totallyBounded.subset
  intro g hg
  refine ⟨(Complex.reCLM.compLp g, Complex.imCLM.compLp g), ?_, eucRecombine_components g⟩
  exact ⟨subset_closure ⟨g, hg, rfl⟩, subset_closure ⟨g, hg, rfl⟩⟩

/-- The literal orthonormal coordinate frame `(1,i)`. -/
def chartCoordinates : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

def chartL2ToEuclidean : ChartL2 →ₗᵢ[ℝ] ComplexEucL2 2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) chartCoordinates.symm chartCoordinates.symm.measurePreserving

def chartL2FromEuclidean : ComplexEucL2 2 →ₗᵢ[ℝ] ChartL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) chartCoordinates chartCoordinates.measurePreserving

theorem coeFn_chartL2ToEuclidean (g : ChartL2) :
    (chartL2ToEuclidean g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x => g (chartCoordinates.symm x) :=
  Lp.coeFn_compMeasurePreserving g chartCoordinates.symm.measurePreserving

theorem coeFn_chartL2FromEuclidean (g : ComplexEucL2 2) :
    (chartL2FromEuclidean g : ℂ → ℂ) =ᵐ[volume] fun z => g (chartCoordinates z) :=
  Lp.coeFn_compMeasurePreserving g chartCoordinates.measurePreserving

theorem chartL2_coordinates_inverse (g : ChartL2) :
    chartL2FromEuclidean (chartL2ToEuclidean g) = g := by
  apply Lp.ext
  filter_upwards [coeFn_chartL2FromEuclidean (chartL2ToEuclidean g),
    chartCoordinates.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_chartL2ToEuclidean g)] with z h1 h2
  rw [h1]
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h2

theorem chartL2_coordinates_translation (g : ChartL2) (h : EuclideanSpace ℝ (Fin 2)) :
    complexEucTranslate h (chartL2ToEuclidean g) =
      chartL2ToEuclidean (chartL2Translate (chartCoordinates.symm h) g) := by
  apply Lp.ext
  filter_upwards [coeFn_complexEucTranslate h (chartL2ToEuclidean g),
    coeFn_chartL2ToEuclidean (chartL2Translate (chartCoordinates.symm h) g),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_chartL2ToEuclidean g),
    chartCoordinates.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_chartL2Translate (chartCoordinates.symm h) g)] with x h1 h2 h3 h4
  rw [h1, h2]
  change chartL2ToEuclidean g (x + h) =
    chartL2Translate (chartCoordinates.symm h) g (chartCoordinates.symm x)
  simp only [Function.comp_apply] at h3 h4
  rw [h3, h4, map_add]

theorem totallyBounded_chartL2 (S : Set ChartL2) {R M Λ : ℝ}
    (hbdd : ∀ g ∈ S, ‖g‖ ≤ M)
    (hsupp : ∀ g ∈ S, ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → g z = 0)
    (hmod : ∀ g ∈ S, ∀ v, ‖chartL2Translate v g - g‖ ≤ Λ * ‖v‖) :
    TotallyBounded S := by
  have ht : TotallyBounded (chartL2ToEuclidean '' S) := by
    apply totallyBounded_complexEuc (R := R) (M := M) (Λ := Λ)
    · rintro _ ⟨g, hg, rfl⟩
      simpa only [LinearIsometry.norm_map] using hbdd g hg
    · rintro _ ⟨g, hg, rfl⟩
      filter_upwards [coeFn_chartL2ToEuclidean g,
        chartCoordinates.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually
          (hsupp g hg)] with x h1 h2
      intro hout
      rw [h1]
      apply h2
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hout
    · rintro _ ⟨g, hg, rfl⟩ h
      rw [chartL2_coordinates_translation, ← map_sub, LinearIsometry.norm_map]
      simpa only [LinearIsometryEquiv.norm_map] using hmod g hg (chartCoordinates.symm h)
  have himage := ht.image chartL2FromEuclidean.isometry.uniformContinuous
  apply himage.subset
  intro g hg
  exact ⟨chartL2ToEuclidean g, ⟨g, hg, rfl⟩, chartL2_coordinates_inverse g⟩

/-- Bounded support and bounded genuine dbar graph energy give local Rellich compactness. -/
theorem totallyBounded_chartTestL2 {Ω : Opens ℂ} (S : Set (𝓓(Ω, ℂ)))
    {R M B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ S, ‖chartTestL2 f‖ ≤ M)
    (hsupp : ∀ f ∈ S, tsupport f ⊆ Metric.closedBall (0 : ℂ) R)
    (henergy : ∀ f ∈ S, (∫ z, ‖localDbar f z‖ ^ 2) ≤ B ^ 2) :
    TotallyBounded (chartTestL2 '' S) := by
  apply totallyBounded_chartL2 (R := R) (M := M) (Λ := 2 * B)
  · rintro _ ⟨f, hf, rfl⟩
    exact hbdd f hf
  · rintro _ ⟨f, hf, rfl⟩
    filter_upwards [coeFn_chartTestL2 f] with z hz
    intro hout
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport fun hs => hout (hsupp f hf hs)
  · rintro _ ⟨f, hf, rfl⟩ v
    exact chartTestL2_translation_le f hB (henergy f hf) v

theorem isCompact_closure_chartTestL2 {Ω : Opens ℂ} (S : Set (𝓓(Ω, ℂ)))
    {R M B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ S, ‖chartTestL2 f‖ ≤ M)
    (hsupp : ∀ f ∈ S, tsupport f ⊆ Metric.closedBall (0 : ℂ) R)
    (henergy : ∀ f ∈ S, (∫ z, ‖localDbar f z‖ ^ 2) ≤ B ^ 2) :
    IsCompact (closure (chartTestL2 '' S)) :=
  (totallyBounded_chartTestL2 S hB hbdd hsupp henergy).closure.isCompact_of_isClosed isClosed_closure

end ArithCoh.Archimedean
