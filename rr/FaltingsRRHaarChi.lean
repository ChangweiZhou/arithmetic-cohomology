import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # X01: Faltings' Euler characteristic of an `O_K`-module with Haar measure (lane F, M12)

Faltings, p. 404–405: for a finitely generated `R = O_K`-module `M` with a Haar measure on
`M ⊗_ℤ ℝ`,

  `χ(M) = −log(vol(M ⊗ ℝ / M) / #M_tors) + rank_R(M) · log vol(R ⊗ ℝ / R)`.

Here `M ⊗ ℝ / M` is realized by a ℤ-linear map `j : M → E` whose image is a full lattice
(`actualRRHaarChi`). The base covolume `vol(R ⊗ ℝ / R)` is `actualRRBaseCovolume K`, the covolume of
`O_K` in the mixed space for the trace-normalized Haar measure `2^{r₂}·vol`; it equals `√|d_K|`
(`actualRRBaseCovolume_eq`).

Main statements:
* `actualRRHaarChi_expand`, `actualRRHaarChi_smul` (a Haar rescaling by `a` shifts `χ` by `−log a`).
* **Additivity** on volume-exact sequences, lattice form `actualRRCovolume_shear`: for a full
  lattice `Λ ⊂ F × E`, `covol(Λ, ν × μ) = covol(fst Λ, ν) · covol(Λ ∩ E, μ)`; module form
  `actualRRHaarChi_additive`: for `0 → M' → M → M'' → 0` exact, torsion-free, with
  realizations compatible with `E' → E'' × E' → E''`, `χ(M) = χ(M') + χ(M'')`.
* **Rank one** `actualRRHaarChi_fractionalIdeal`: for an invertible fractional ideal `I` with the
  Haar measure scaled by `c = ∏_w λ_w^{ε_w}` (metrics `‖x‖_w = λ_w·|x|_w`),
  `χ(I) = −log N(I) − Σ_w ε_w log λ_w = deg(I, λ)` (`actualRRRankOneDegree`), and this degree is
  the paper's `log #(I/s O_K) − Σ_w ε_w log ‖s‖_w` for every `0 ≠ s ∈ O_K`... in its normalized
  form `actualRRRankOneDegree_mul_span` (moving `I` by a principal ideal changes nothing).
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField
open scoped Classical nonZeroDivisors

namespace ArithCoh.Faltings.RR

/-! ### Lattice-level additivity -/

section Lattice
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actualRRSpan_prod_basis {ι κ : Type*} (b : Basis ι ℝ F) (c : Basis κ ℝ E) :
    Submodule.span ℤ (Set.range (b.prod c)) =
      (Submodule.span ℤ (Set.range b)).prod (Submodule.span ℤ (Set.range c)) := by
  rw [show Set.range (b.prod c) =
    (LinearMap.inl ℝ F E) '' Set.range b ∪
      (LinearMap.inr ℝ F E) '' Set.range c by
        rw [show (b.prod c : ι ⊕ κ → F × E) =
          Sum.elim (LinearMap.inl ℝ F E ∘ b) (LinearMap.inr ℝ F E ∘ c) from
            funext (Basis.prod_apply b c), Set.Sum.elim_range, Set.range_comp, Set.range_comp]]
  exact LinearMap.span_inl_union_inr

theorem actualRRFundamentalDomain_prod {ι κ : Type*} (b : Basis ι ℝ F) (c : Basis κ ℝ E) :
    ZSpan.fundamentalDomain (b.prod c) =
      ZSpan.fundamentalDomain b ×ˢ ZSpan.fundamentalDomain c := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod, Sum.forall,
    Basis.prod_repr_inl, Basis.prod_repr_inr]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable (B : Submodule ℤ F) (A : Submodule ℤ E)
  [DiscreteTopology B] [IsZLattice ℝ B] [DiscreteTopology A] [IsZLattice ℝ A]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- The product of two full lattices, as a span of the product basis. -/
theorem actualRRLattice_prod_eq_span :
    B.prod A = Submodule.span ℤ (Set.range
      (((Module.Free.chooseBasis ℤ B).ofZLatticeBasis ℝ).prod
        ((Module.Free.chooseBasis ℤ A).ofZLatticeBasis ℝ))) := by
  rw [actualRRSpan_prod_basis, (Module.Free.chooseBasis ℤ B).ofZLatticeBasis_span ℝ,
    (Module.Free.chooseBasis ℤ A).ofZLatticeBasis_span ℝ]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
instance actualRRLattice_prod_discrete : DiscreteTopology (B.prod A) := by
  rw [actualRRLattice_prod_eq_span]; infer_instance

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
instance actualRRLattice_prod_isZLattice : IsZLattice ℝ (B.prod A) where
  span_top := by
    rw [actualRRLattice_prod_eq_span]
    exact IsZLattice.span_top

/-- Covolume of a product lattice for the product measure. -/
theorem actualRRCovolume_prod (ν : Measure F) (μ : Measure E)
    [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure μ] :
    ZLattice.covolume (B.prod A) (ν.prod μ) = ZLattice.covolume B ν * ZLattice.covolume A μ := by
  let b := (Module.Free.chooseBasis ℤ B).ofZLatticeBasis ℝ
  let c := (Module.Free.chooseBasis ℤ A).ofZLatticeBasis ℝ
  have hp : Submodule.span ℤ (Set.range (b.prod c)) = B.prod A :=
    (actualRRLattice_prod_eq_span B A).symm
  have hB : ZLattice.covolume B ν = ν.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain B ν
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ B) ν)
  have hA : ZLattice.covolume A μ = μ.real (ZSpan.fundamentalDomain c) :=
    ZLattice.covolume_eq_measure_fundamentalDomain A μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ A) μ)
  rw [← hp, ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain (b.prod c) (ν.prod μ)), hB, hA,
    actualRRFundamentalDomain_prod, measureReal_prod_prod]

/-- The shear `(y, x) ↦ (y, x + S y)` preserves every product Haar measure. -/
theorem actualRRShear_measurePreserving (S : F →ₗ[ℝ] E) (ν : Measure F) (μ : Measure E)
    [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure μ] :
    MeasurePreserving (fun p : F × E => (p.1, p.2 + S p.1)) (ν.prod μ) (ν.prod μ) := by
  have hS : Continuous S := LinearMap.continuous_of_finiteDimensional S
  refine MeasurePreserving.skew_product (MeasurePreserving.id ν)
    (g := fun y x => x + S y) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (continuous_snd.add (hS.comp continuous_fst)).measurable
  · exact map_add_right_eq_self μ (S y)

end Lattice

section Shear
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (Λ : Submodule ℤ (F × E))
  [DiscreteTopology (Λ.map (LinearMap.fst ℤ F E))] [IsZLattice ℝ (Λ.map (LinearMap.fst ℤ F E))]
  [DiscreteTopology (Λ.comap (LinearMap.inr ℤ F E))] [IsZLattice ℝ (Λ.comap (LinearMap.inr ℤ F E))]

/-- **Volume-exactness, lattice form.** For a lattice `Λ ⊂ F × E` with image `B = fst Λ` and
kernel part `A = Λ ∩ E` both full lattices: `covol(Λ, ν × μ) = covol(B, ν) · covol(A, μ)`. -/
theorem actualRRCovolume_shear (ν : Measure F) (μ : Measure E)
    [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure μ] :
    ZLattice.covolume Λ (ν.prod μ) =
      ZLattice.covolume (Λ.map (LinearMap.fst ℤ F E)) ν *
        ZLattice.covolume (Λ.comap (LinearMap.inr ℤ F E)) μ := by
  set B := Λ.map (LinearMap.fst ℤ F E) with hBdef
  set A := Λ.comap (LinearMap.inr ℤ F E) with hAdef
  let c := Module.Free.chooseBasis ℤ B
  let c' := c.ofZLatticeBasis ℝ
  -- lifts of the basis of `B`
  have hlift : ∀ j, ∃ y ∈ Λ, y.1 = (c j : F) := by
    intro j
    obtain ⟨y, hy, hy1⟩ := Submodule.mem_map.mp (c j).2
    exact ⟨y, hy, hy1⟩
  choose y hyΛ hy1 using hlift
  let S : F →ₗ[ℝ] E := c'.constr ℝ (fun j => (y j).2)
  have hS : ∀ j, S (c j : F) = (y j).2 := by
    intro j
    have : (c j : F) = c' j := (c.ofZLatticeBasis_apply ℝ B j).symm
    rw [this]; exact c'.constr_basis ℝ _ j
  -- every `b ∈ B` has a lift `w ∈ Λ` with `w = (b, S b)`
  have hw : ∀ b : B, ∃ w ∈ Λ, w.1 = (b : F) ∧ w.2 = S b := by
    intro b
    refine ⟨∑ j, (c.repr b j) • y j, Λ.sum_mem (fun j _ => Λ.smul_mem _ (hyΛ j)), ?_, ?_⟩
    · have h := congrArg (fun z : B => (z : F)) (c.sum_repr b)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [Prod.fst_sum]
      simp only [Prod.smul_fst, hy1]
      exact h
    · have h := congrArg (fun z : B => (z : F)) (c.sum_repr b)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h, map_sum, Prod.snd_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Prod.smul_snd, ← hS j]
      exact (map_zsmul S.toAddMonoidHom _ _).symm
  -- the shear `τ (y, x) = (y, x + S y)` maps `B × A` onto `Λ`
  let τl : (F × E) ≃ₗ[ℝ] (F × E) := LinearEquiv.skewProd (LinearEquiv.refl ℝ F)
    (LinearEquiv.refl ℝ E) S
  let τ : (F × E) ≃L[ℝ] (F × E) := τl.toContinuousLinearEquiv
  have hτ : ∀ p : F × E, τ p = (p.1, p.2 + S p.1) := fun p => rfl
  have hτsymm : ∀ p : F × E, τ.symm p = (p.1, p.2 - S p.1) := fun p => rfl
  have hcomap : ZLattice.comap ℝ (B.prod A) τ.symm.toLinearMap = Λ := by
    ext p
    change τ.symm p ∈ B.prod A ↔ p ∈ Λ
    rw [hτsymm, Submodule.mem_prod]
    constructor
    · rintro ⟨hp1, hp2⟩
      obtain ⟨w, hwΛ, hw1, hw2⟩ := hw ⟨p.1, hp1⟩
      have hA' : (0, p.2 - S p.1) ∈ Λ := hp2
      have : p = w + (0, p.2 - S p.1) := by
        apply Prod.ext
        · simp [hw1]
        · simp [hw2]
      rw [this]; exact Λ.add_mem hwΛ hA'
    · intro hp
      have hp1 : p.1 ∈ B := Submodule.mem_map.mpr ⟨p, hp, rfl⟩
      refine ⟨hp1, ?_⟩
      obtain ⟨w, hwΛ, hw1, hw2⟩ := hw ⟨p.1, hp1⟩
      change (0, p.2 - S p.1) ∈ Λ
      have : ((0 : F), p.2 - S p.1) = p - w := by
        apply Prod.ext
        · simp [hw1]
        · simp [hw2]
      rw [this]; exact Λ.sub_mem hp hwΛ
  have hpres : MeasurePreserving τ.symm (ν.prod μ) (ν.prod μ) := by
    have h := actualRRShear_measurePreserving (-S) ν μ
    have he : (fun p : F × E => (p.1, p.2 + (-S) p.1)) = τ.symm := by
      funext p; rw [hτsymm, LinearMap.neg_apply, ← sub_eq_add_neg]
    rw [he] at h
    exact h
  rw [← hcomap, ZLattice.covolume_comap (B.prod A) (ν.prod μ) (ν.prod μ) hpres,
    actualRRCovolume_prod]

end Shear

/-! ### Faltings' χ of an `O_K`-module -/

variable (K : Type*) [Field K] [NumberField K]

/-- The trace-normalized Haar measure `2^{r₂}·vol` on `K ⊗ ℝ` (the mixed space). -/
def actualRRMixedHaar : Measure (mixedEmbedding.mixedSpace K) :=
  ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume

instance actualRRMixedHaar_isAddHaar : Measure.IsAddHaarMeasure (actualRRMixedHaar K) :=
  Measure.IsAddHaarMeasure.smul _
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _)) ENNReal.ofReal_ne_top

/-- `vol(R ⊗ ℝ / R)`: the covolume of `O_K` for `actualRRMixedHaar`. -/
def actualRRBaseCovolume : ℝ :=
  ZLattice.covolume (mixedEmbedding.idealLattice K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    (actualRRMixedHaar K)

theorem actualRRCovolume_mixedHaar_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (a : ℝ) (ha : 0 < a) :
    ZLattice.covolume L (ENNReal.ofReal a • μ) = a * ZLattice.covolume L μ := by
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal a • μ) :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  let b := Module.Free.chooseBasis ℤ L
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L (ENNReal.ofReal a • μ)
      (ZLattice.isAddFundamentalDomain b (ENNReal.ofReal a • μ)),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha.le,
    ← ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)]

/-- The covolume of a fractional ideal: `N(I) · √|d_K|`. -/
theorem actualRRIdealCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (mixedEmbedding.idealLattice K I) (actualRRMixedHaar K) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) * √|discr K| := by
  rw [actualRRMixedHaar, actualRRCovolume_mixedHaar_smul _ _ _ (pow_pos (by norm_num) _),
    mixedEmbedding.covolume_idealLattice, inv_pow]
  have h2 : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- `vol(R ⊗ ℝ / R) = √|d_K|`. -/
theorem actualRRBaseCovolume_eq : actualRRBaseCovolume K = √|discr K| := by
  rw [actualRRBaseCovolume, actualRRIdealCovolume]
  simp

theorem actualRRBaseCovolume_pos : 0 < actualRRBaseCovolume K := by
  rw [actualRRBaseCovolume]; exact ZLattice.covolume_pos _ _

variable {K}

section Chi
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Faltings' `χ(M)`** (p. 405) for a finitely generated `O_K`-module `M` with a realization
`j : M → E` of `M ⊗ ℝ / M` (its image is the lattice `M_free`) and a Haar measure `μ` on `E`:
`χ(M) = −log(covol(j M, μ) / #M_tors) + rank(M)·log covol(O_K)`. -/
def actualRRHaarChi (K : Type*) [Field K] [NumberField K] {M : Type*} [AddCommGroup M]
    [Module (𝓞 K) M] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (j : M →ₗ[ℤ] E) (μ : Measure E) : ℝ :=
  -Real.log (ZLattice.covolume (LinearMap.range j) μ /
      (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ)) +
    (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K)

variable (j : M →ₗ[ℤ] E) [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range j)]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem actualRRHaarChi_expand [Finite (Submodule.torsion (𝓞 K) M)] :
    actualRRHaarChi K j μ =
      -Real.log (ZLattice.covolume (LinearMap.range j) μ) +
        Real.log (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) +
        (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K) := by
  have h0 : (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card _ ≠ 0)
  rw [actualRRHaarChi, Real.log_div (ZLattice.covolume_ne_zero _ μ) h0]
  ring

/-- Rescaling the Haar measure by `a > 0` changes `χ` by `−log a`. -/
theorem actualRRHaarChi_smul [Finite (Submodule.torsion (𝓞 K) M)] (a : ℝ) (ha : 0 < a) :
    actualRRHaarChi K j (ENNReal.ofReal a • μ) = actualRRHaarChi K j μ - Real.log a := by
  have hc := ZLattice.covolume_ne_zero (LinearMap.range j) μ
  have ht : (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card _ ≠ 0)
  rw [actualRRHaarChi, actualRRHaarChi, actualRRCovolume_mixedHaar_smul _ _ _ ha, mul_div_assoc,
    Real.log_mul ha.ne' (div_ne_zero hc ht)]
  ring

end Chi

end ArithCoh.Faltings.RR
