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
  `χ(I) = −log N(I) − Σ_w ε_w log λ_w = deg(I, λ)` (`actualRRRankOneDegree`); `actualRRHaarChi_one`
  for `O_K`. Supporting facts: `actualRRIdeal_finrank` (rank one), `actualRRIdeal_torsion_eq_bot`.

Scope: this is the module-level χ. Identifying the surface's `H⁰/H¹` Haar χ (the private
`originalPointNormHaarChi`) with `actualRRHaarChi` of its cohomology is not done here.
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
  (Λ : Submodule ℤ (F × E)) (B : Submodule ℤ F) (A : Submodule ℤ E)
  [DiscreteTopology B] [IsZLattice ℝ B] [DiscreteTopology A] [IsZLattice ℝ A]

/-- **Volume-exactness, lattice form.** For a lattice `Λ ⊂ F × E` whose image `B = fst Λ` and
kernel part `A = Λ ∩ E` are full lattices: `covol(Λ, ν × μ) = covol(B, ν) · covol(A, μ)`. -/
theorem actualRRCovolume_shear (hB : Λ.map (LinearMap.fst ℤ F E) = B)
    (hA : Λ.comap (LinearMap.inr ℤ F E) = A) (ν : Measure F) (μ : Measure E)
    [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure μ] :
    ZLattice.covolume Λ (ν.prod μ) = ZLattice.covolume B ν * ZLattice.covolume A μ := by
  let c := Module.Free.chooseBasis ℤ B
  let c' := c.ofZLatticeBasis ℝ
  -- lifts of the basis of `B`
  have hlift : ∀ j, ∃ y ∈ Λ, y.1 = (c j : F) := by
    intro j
    have hcj : (c j : F) ∈ Λ.map (LinearMap.fst ℤ F E) := by rw [hB]; exact (c j).2
    obtain ⟨y, hy, hy1⟩ := Submodule.mem_map.mp hcj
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
      have hA' : (0, p.2 - S p.1) ∈ Λ := by
        rw [← hA] at hp2; exact hp2
      have : p = w + (0, p.2 - S p.1) := by
        apply Prod.ext
        · simp [hw1]
        · simp [hw2]
      rw [this]; exact Λ.add_mem hwΛ hA'
    · intro hp
      have hp1 : p.1 ∈ B := by rw [← hB]; exact Submodule.mem_map.mpr ⟨p, hp, rfl⟩
      refine ⟨hp1, ?_⟩
      obtain ⟨w, hwΛ, hw1, hw2⟩ := hw ⟨p.1, hp1⟩
      rw [← hA]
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

/-! ### Additivity on volume-exact sequences -/

section Additive
variable {M' M M'' : Type*} [AddCommGroup M'] [Module (𝓞 K) M'] [AddCommGroup M] [Module (𝓞 K) M]
  [AddCommGroup M''] [Module (𝓞 K) M''] [Module.Finite (𝓞 K) M]
  {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (f : M' →ₗ[𝓞 K] M) (g : M →ₗ[𝓞 K] M'')
  (j' : M' →ₗ[ℤ] E) (j : M →ₗ[ℤ] F × E) (j'' : M'' →ₗ[ℤ] F)
  [DiscreteTopology (LinearMap.range j')] [IsZLattice ℝ (LinearMap.range j')]
  [DiscreteTopology (LinearMap.range j'')] [IsZLattice ℝ (LinearMap.range j'')]
  (ν : Measure F) (μ : Measure E) [Measure.IsAddHaarMeasure ν] [Measure.IsAddHaarMeasure μ]

omit [NumberField K] in
/-- Ranks are additive in a short exact sequence of `O_K`-modules. -/
theorem actualRRFinrank_additive (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    Module.finrank (𝓞 K) M = Module.finrank (𝓞 K) M' + Module.finrank (𝓞 K) M'' := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
  rw [(g.quotKerEquivOfSurjective hg).finrank_eq, ← hexact,
    (LinearEquiv.ofInjective f hf).finrank_eq.symm] at h
  omega

/-- **Additivity of `χ` on volume-exact sequences** (Faltings p. 404). For an exact sequence
`0 → M' → M → M'' → 0` of torsion-free `O_K`-modules whose realizations are compatible with
`E → F × E → F` (`j (f x) = (0, j' x)`, `(j m).1 = j'' (g m)`, `j''` injective), and the
product Haar measure `ν × μ`: `χ(M) = χ(M') + χ(M'')`. -/
theorem actualRRHaarChi_additive (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) (hj'' : Function.Injective j'')
    (hjf : ∀ x, j (f x) = (0, j' x)) (hjg : ∀ m, (j m).1 = j'' (g m))
    (ht' : Submodule.torsion (𝓞 K) M' = ⊥) (ht : Submodule.torsion (𝓞 K) M = ⊥)
    (ht'' : Submodule.torsion (𝓞 K) M'' = ⊥) :
    actualRRHaarChi K j (ν.prod μ) = actualRRHaarChi K j' μ + actualRRHaarChi K j'' ν := by
  have hB : (LinearMap.range j).map (LinearMap.fst ℤ F E) = LinearMap.range j'' := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.fst_apply]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨g m, (hjg m).symm⟩
    · rintro ⟨m'', rfl⟩
      obtain ⟨m, rfl⟩ := hg m''
      exact ⟨j m, ⟨m, rfl⟩, hjg m⟩
  have hA : (LinearMap.range j).comap (LinearMap.inr ℤ F E) = LinearMap.range j' := by
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.inr_apply]
    constructor
    · rintro ⟨m, hm⟩
      have hgm : g m = 0 := by
        apply hj''
        rw [map_zero, ← hjg, hm]
      have hmk : m ∈ LinearMap.ker g := hgm
      rw [← hexact] at hmk
      obtain ⟨m', rfl⟩ := hmk
      refine ⟨m', ?_⟩
      have := congrArg Prod.snd ((hjf m').symm.trans hm)
      exact this
    · rintro ⟨m', rfl⟩
      exact ⟨f m', hjf m'⟩
  have hc' := ZLattice.covolume_ne_zero (LinearMap.range j') μ
  have hc'' := ZLattice.covolume_ne_zero (LinearMap.range j'') ν
  rw [actualRRHaarChi, actualRRHaarChi, actualRRHaarChi,
    actualRRCovolume_shear (LinearMap.range j) (LinearMap.range j'') (LinearMap.range j') hB hA ν μ,
    ht, ht', ht'', actualRRFinrank_additive f g hf hg hexact]
  simp only [Nat.card_unique, Nat.cast_one, div_one, Nat.cast_add]
  rw [Real.log_mul hc'' hc']
  ring

end Additive

/-! ### Rank one: `χ` is the degree -/

section RankOne
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- The realization of a fractional ideal in the mixed space (`I ⊂ K ⊂ K ⊗ ℝ`). -/
def actualRRIdealRealization : (I : Submodule (𝓞 K) K) →ₗ[ℤ] mixedEmbedding.mixedSpace K :=
  (mixedEmbedding K).toIntAlgHom.toLinearMap ∘ₗ ((I : Submodule (𝓞 K) K).subtype.restrictScalars ℤ)

theorem actualRRIdealRealization_range :
    LinearMap.range (actualRRIdealRealization I) = mixedEmbedding.idealLattice K I := rfl

instance actualRRIdealRealization_discrete :
    DiscreteTopology (LinearMap.range (actualRRIdealRealization I)) :=
  (inferInstance : DiscreteTopology (mixedEmbedding.idealLattice K I))

instance actualRRIdealRealization_isZLattice :
    IsZLattice ℝ (LinearMap.range (actualRRIdealRealization I)) :=
  (inferInstance : IsZLattice ℝ (mixedEmbedding.idealLattice K I))

/-- A fractional ideal is torsion-free. -/
theorem actualRRIdeal_torsion_eq_bot :
    Submodule.torsion (𝓞 K) (I : Submodule (𝓞 K) K) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have ha' : ((a : 𝓞 K) • (x : K)) = 0 := by
    have := congrArg (fun z : (I : Submodule (𝓞 K) K) => (z : K)) ha
    exact this
  rw [Algebra.smul_def] at ha'
  have ha0 : algebraMap (𝓞 K) K (a : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero a.2)
  rw [Submodule.mem_bot]
  exact Subtype.ext ((mul_eq_zero.mp ha').resolve_left ha0)

instance actualRRIdeal_isLocalizedModule :
    IsLocalizedModule (𝓞 K)⁰ ((I : Submodule (𝓞 K) K).subtype) where
  map_units x := by
    have hx : algebraMap (𝓞 K) K (x : 𝓞 K) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero x.2)
    rw [Module.End.isUnit_iff]
    constructor
    · intro a b h
      simp only [Module.algebraMap_end_apply, Algebra.smul_def] at h
      exact mul_left_cancel₀ hx h
    · intro a
      refine ⟨(algebraMap (𝓞 K) K (x : 𝓞 K))⁻¹ * a, ?_⟩
      simp only [Module.algebraMap_end_apply, Algebra.smul_def]
      field_simp
  surj y := by
    have hI : (I : Submodule (𝓞 K) K) ≠ ⊥ := by
      rw [Ne, FractionalIdeal.coeToSubmodule_eq_bot]; exact I.ne_zero
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y / a)
    refine ⟨(⟨n • a, (I : Submodule (𝓞 K) K).smul_mem n ha⟩, ⟨d, hd⟩), ?_⟩
    have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hd)
    simp only [Submodule.subtype_apply, Submonoid.smul_def, Algebra.smul_def]
    rw [div_eq_div_iff hd0 ha0] at hnd
    linear_combination -hnd
  exists_of_eq {x₁ x₂} h := ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext h⟩

/-- A fractional ideal has rank one. -/
theorem actualRRIdeal_finrank : Module.finrank (𝓞 K) (I : Submodule (𝓞 K) K) = 1 := by
  have h1 := IsLocalizedModule.rank_eq (𝓞 K)⁰ le_rfl ((I : Submodule (𝓞 K) K).subtype)
  have h2 := IsLocalization.rank_eq (S := K) (R := 𝓞 K) (N := K) (𝓞 K)⁰ le_rfl
  rw [rank_self] at h2
  apply Module.finrank_eq_of_rank_eq
  rw [← h1, ← h2]
  simp

/-- The metric scale `c = ∏_w λ_w^{ε_w}` of the metrics `‖x‖_w = λ_w·|x|_w`. -/
def actualRRMetricScale (lam : InfinitePlace K → ℝ) : ℝ := ∏ w, lam w ^ w.mult

/-- The degree of `I` with the metrics `‖x‖_w = λ_w·|x|_w`: `−log N(I) − Σ_w ε_w log λ_w`. -/
def actualRRRankOneDegree (lam : InfinitePlace K → ℝ) : ℝ :=
  -Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) -
    ∑ w, (w.mult : ℝ) * Real.log (lam w)

/-- **Rank one: `χ = deg`** (Faltings p. 406). -/
theorem actualRRHaarChi_fractionalIdeal (lam : InfinitePlace K → ℝ) (hlam : ∀ w, 0 < lam w) :
    actualRRHaarChi K (actualRRIdealRealization I)
        (ENNReal.ofReal (actualRRMetricScale lam) • actualRRMixedHaar K) =
      actualRRRankOneDegree I lam := by
  have hc : 0 < actualRRMetricScale lam :=
    Finset.prod_pos (fun w _ => pow_pos (hlam w) _)
  have hN : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero, Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact I.ne_zero
  have hd : √|(discr K : ℝ)| ≠ 0 := by
    rw [Real.sqrt_ne_zero', abs_pos]; exact_mod_cast discr_ne_zero K
  have hlog : Real.log (actualRRMetricScale lam) = ∑ w, (w.mult : ℝ) * Real.log (lam w) := by
    rw [actualRRMetricScale, Real.log_prod]
    · simp only [Real.log_pow]
    · intro w _; exact pow_ne_zero _ (hlam w).ne'
  rw [actualRRHaarChi, actualRRCovolume_mixedHaar_smul _ _ _ hc, actualRRIdealRealization_range,
    actualRRIdealCovolume, actualRRIdeal_torsion_eq_bot, actualRRIdeal_finrank,
    actualRRBaseCovolume_eq]
  simp only [Nat.card_unique, Nat.cast_one, div_one]
  rw [Real.log_mul hc.ne' (mul_ne_zero hN hd), Real.log_mul hN hd, hlog, actualRRRankOneDegree]
  ring

/-- For `O_K` itself (`I = 1`, `N(I) = 1`): `χ(O_K, λ) = −Σ_w ε_w log λ_w`. -/
theorem actualRRHaarChi_one (lam : InfinitePlace K → ℝ) (hlam : ∀ w, 0 < lam w) :
    actualRRHaarChi K (actualRRIdealRealization (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
        (ENNReal.ofReal (actualRRMetricScale lam) • actualRRMixedHaar K) =
      -∑ w, (w.mult : ℝ) * Real.log (lam w) := by
  rw [actualRRHaarChi_fractionalIdeal _ lam hlam, actualRRRankOneDegree]
  simp

end RankOne

end ArithCoh.Faltings.RR
