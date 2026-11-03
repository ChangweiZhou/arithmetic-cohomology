import RequestProject.Deligne.FRR.R08Jacobian
import RequestProject.Deligne.FRR.R08PiCovolume
import RequestProject.Deligne.FRR.R08SteinitzFrame
import RequestProject.Deligne.FRR.R08DetIdeal

/-! # R08 (X01 core): `covol(M ⊂ M ⊗ ℝ) = N(det M)·|d_K|^{r/2}` (worker wF2)

For an `O_K`-submodule `M ⊂ K^r`: `frrR08Lattice M ⊂ (K ⊗ ℝ)^r` (coordinatewise mixed embedding),
`frrR08RefHaar K r = 2^{r₂ r}·vol` (the normalization of FRR's `originalHRReferenceHaar`).

* `frrR08Lattice_eq_comap`: in a Steinitz frame `M = F·Π J_i`, the lattice is `F·Π J_i`.
* `frrR08Lattice_discrete`, `frrR08Lattice_isZLattice`: for `M` finitely generated and spanning.
* **`frrR08_covolume_eq_absNorm_detIdeal`**: `covol(M, 2^{r₂ r}vol) = N(det M) · √|d_K|^r`.
  Proof: `|det_ℝ F| = |N(det F)|`, `covol(Π J_i) = Π N(J_i)·2^{−r₂}√|d_K|` (Mathlib
  `covolume_idealLattice`), `N(det M) = |N(det F)|·Π N(J_i)`.
-/
noncomputable section
open NumberField MeasureTheory Module
open scoped BigOperators Matrix nonZeroDivisors Classical

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The coordinatewise mixed embedding `K^r → (K ⊗ ℝ)^r`. -/
def frrR08MixedMap (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    (Fin r → K) →ₗ[ℤ] frrR08MixedPi K r :=
  LinearMap.pi fun i => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap ∘ₗ LinearMap.proj i

/-- The lattice `M ⊂ M ⊗ ℝ = (K ⊗ ℝ)^r` of an `O_K`-submodule `M ⊂ K^r`. -/
def frrR08Lattice (M : Submodule (𝓞 K) (Fin r → K)) : Submodule ℤ (frrR08MixedPi K r) :=
  (M.restrictScalars ℤ).map (frrR08MixedMap K r)

instance frrR08MixedPi_borelSpace : BorelSpace (frrR08MixedPi K r) := Pi.borelSpace

instance frrR08MixedPi_volume_isAddHaar :
    Measure.IsAddHaarMeasure (volume : Measure (frrR08MixedPi K r)) := by
  change Measure.IsAddHaarMeasure (Measure.pi
    (fun _ : Fin r => (volume : Measure (mixedEmbedding.mixedSpace K))))
  exact @Measure.pi.isAddHaarMeasure (Fin r) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance) (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

/-- The trace-normalized Haar measure `2^{r₂ r}·vol` on `(K ⊗ ℝ)^r`. -/
def frrR08RefHaar (K : Type*) [Field K] [NumberField K] (r : ℕ) : Measure (frrR08MixedPi K r) :=
  ENNReal.ofReal ((2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K * r)) •
    (volume : Measure (Fin r → mixedEmbedding.mixedSpace K))

theorem frrR08MixedMap_mulVec (F : Matrix (Fin r) (Fin r) K) (w : Fin r → K) :
    frrR08MixedMap K r (F *ᵥ w) = frrR08MatrixMap F (frrR08MixedMap K r w) := by
  ext1 k
  simp [frrR08MixedMap, frrR08MatrixMap_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem frrR08MatrixMap_det_ne_zero (F : Matrix (Fin r) (Fin r) K) (hF : F.det ≠ 0) :
    LinearMap.det (frrR08MatrixMap F) ≠ 0 := by
  intro h
  have := frrR08MatrixMap_det F
  rw [h, abs_zero, eq_comm, abs_eq_zero, Rat.cast_eq_zero, Algebra.norm_eq_zero_iff] at this
  exact hF this

/-- `F` as a linear automorphism of `(K ⊗ ℝ)^r`. -/
def frrR08MatrixEquiv (F : Matrix (Fin r) (Fin r) K) (hF : F.det ≠ 0) :
    frrR08MixedPi K r ≃L[ℝ] frrR08MixedPi K r :=
  ((frrR08MatrixMap F).equivOfDetNeZero (frrR08MatrixMap_det_ne_zero F hF)).toContinuousLinearEquiv

/-- The ideal lattices `J_i ⊂ K ⊗ ℝ` of a Steinitz frame. -/
abbrev frrR08FrameLattice (J : Fin r → Ideal (𝓞 K)) (hJ : ∀ i, J i ≠ ⊥) (i : Fin r) :
    Submodule ℤ (mixedEmbedding.mixedSpace K) :=
  mixedEmbedding.idealLattice K
    (Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) ((FractionalIdeal.coeIdeal_ne_zero).mpr (hJ i)))

/-- In a Steinitz frame, the lattice of `M` is `F · Π J_i`. -/
theorem frrR08Lattice_eq_comap (M : Submodule (𝓞 K) (Fin r → K)) (J : Fin r → Ideal (𝓞 K))
    (F : Matrix (Fin r) (Fin r) K) (hJ : ∀ i, J i ≠ ⊥) (hF : F.det ≠ 0)
    (hM : ∀ v, v ∈ M ↔ ∃ x : Fin r → 𝓞 K, (∀ i, x i ∈ J i) ∧
      v = F *ᵥ fun i => algebraMap (𝓞 K) K (x i)) :
    frrR08Lattice M = ZLattice.comap ℝ (frrR08PiLattice (frrR08FrameLattice J hJ))
      (frrR08MatrixEquiv F hF).symm.toLinearMap := by
  have hT : ∀ z, frrR08MatrixEquiv F hF z = frrR08MatrixMap F z := fun _ => rfl
  have hmemI : ∀ i (a : K), a ∈ ((Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K)
      ((FractionalIdeal.coeIdeal_ne_zero).mpr (hJ i)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔
      ∃ x ∈ J i, algebraMap (𝓞 K) K x = a := fun i a => by
    rw [Units.val_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal]
  ext y
  simp only [frrR08Lattice, Submodule.mem_map, Submodule.restrictScalars_mem, ZLattice.comap,
    Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
    mixedEmbedding.mem_idealLattice, hmemI]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (hM v).mp hv
    rw [frrR08MixedMap_mulVec]
    have h2 : ∀ z, (frrR08MatrixEquiv F hF).symm (frrR08MatrixMap F z) = z := fun z => by
      rw [← hT]; exact ContinuousLinearEquiv.symm_apply_apply _ _
    intro i
    refine ⟨_, ⟨x i, hx i, rfl⟩, ?_⟩
    change _ = (frrR08MatrixEquiv F hF).symm _ i
    rw [h2]; rfl
  · intro hy
    choose a ha hay using hy
    choose x hx hxa using ha
    refine ⟨F *ᵥ fun i => algebraMap (𝓞 K) K (x i), (hM _).mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [frrR08MixedMap_mulVec, ← hT]
    have : frrR08MixedMap K r (fun i => algebraMap (𝓞 K) K (x i)) =
        (frrR08MatrixEquiv F hF).symm y := by
      ext1 i
      simp only [frrR08MixedMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, AddMonoidHom.coe_toIntLinearMap,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
      rw [hxa i]; exact hay i
    rw [this, ContinuousLinearEquiv.apply_symm_apply]

variable (M : Submodule (𝓞 K) (Fin r → K)) [Module.Finite (𝓞 K) M]
  (hspan : Submodule.span K (M : Set (Fin r → K)) = ⊤)

include hspan in
theorem frrR08Lattice_discrete : DiscreteTopology (frrR08Lattice M) := by
  obtain ⟨J, F, hJ, hF, hM⟩ := frrR08_exists_steinitzFrame M hspan
  rw [frrR08Lattice_eq_comap M J F hJ hF hM]; infer_instance

include hspan in
theorem frrR08Lattice_isZLattice :
    letI := frrR08Lattice_discrete M hspan
    IsZLattice ℝ (frrR08Lattice M) := by
  letI := frrR08Lattice_discrete M hspan
  obtain ⟨J, F, hJ, hF, hM⟩ := frrR08_exists_steinitzFrame M hspan
  constructor
  rw [frrR08Lattice_eq_comap M J F hJ hF hM]
  exact IsZLattice.span_top

include hspan in
/-- **The covolume of `M ⊂ M ⊗ ℝ`** (X01 core): for a finitely generated `O_K`-submodule
`M ⊂ K^r` spanning `K^r`, with the trace-normalized Haar measure,
`covol(M) = N(det M) · |d_K|^{r/2}`. -/
theorem frrR08_covolume_eq_absNorm_detIdeal :
    ZLattice.covolume (frrR08Lattice M) (frrR08RefHaar K r) =
      ((FractionalIdeal.absNorm (frrR08DetIdeal M) : ℚ) : ℝ) * √|(discr K : ℝ)| ^ r := by
  obtain ⟨J, F, hJ, hF, hM⟩ := frrR08_exists_steinitzFrame M hspan
  rw [frrR08Lattice_eq_comap M J F hJ hF hM, frrR08RefHaar,
    frrR08_covolume_smul _ _ _ (by positivity), frrR08_covolume_comap_symm, volume_pi]
  have hpi := @frrR08_covolume_pi (Fin r) _ (fun _ => mixedEmbedding.mixedSpace K) _ _ _ _
    (fun _ => Prod.borelSpace) (frrR08FrameLattice J hJ) _ _ (fun _ => volume) _
  rw [hpi, frrR08DetIdeal_absNorm_of_frame M J F hM]
  have hTF : ((frrR08MatrixEquiv F hF).toLinearEquiv : frrR08MixedPi K r →ₗ[ℝ] _) =
      frrR08MatrixMap F := LinearMap.ext fun _ => rfl
  rw [hTF, frrR08MatrixMap_det]
  simp only [frrR08FrameLattice, mixedEmbedding.covolume_idealLattice, Units.val_mk0,
    FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_mul]
  have h2 : ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) ^ r *
      ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ^ r = 1 := by
    rw [← mul_pow, inv_pow, mul_inv_cancel₀ (by positivity), one_pow]
  linear_combination (|((Algebra.norm ℚ F.det : ℚ) : ℝ)| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
    √|(discr K : ℝ)| ^ r) * h2
