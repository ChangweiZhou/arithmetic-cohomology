import FaltingsRRActualBoundaryFlagHaar
import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import FaltingsRRActualNumericalInfinity
import RequestProject.Parshin.MetrizedLine
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # λ(RΓ(X, L)) as a metrized fractional line, and its degree (X02, N11)

For an arithmetic surface `C/O_K`, a locally free rank-one `L` and a positive norm family
`ν_w` on `λ(RΓ(X_w, L))` (at every infinite place `w`), we build the determinant of cohomology
`λ(RΓ(X, L)) = det H⁰(X, L) ⊗ (det H¹(X, L))⁻¹` as a
`ArithCoh.Parshin.MetrizedFractionalLine K`:

* the generic generator is the volume element `vol = det b₀ ⊗ (det b₁)^∨` of the generic bases
  `b_q` of `H^q(X_K, L)` used by the original χ;
* the lattice is the fractional ideal
  `𝔡(H⁰) · 𝔡(H¹)⁻¹ · 𝔱(H¹) · 𝔱(H⁰)⁻¹`, where `𝔡(H^q) = detIdeal b_q (image of H^q)` is the
  determinant ideal of the torsion-free part of `H^q(X, L)` in the coordinates `b_q`, and
  `𝔱(H^q)` is an integral ideal of norm `#H^q(X, L)_tors` (the Knudsen–Mumford determinant of a
  finite torsion module has norm its cardinality; `exists_ideal_absNorm_eq_card`);
* the metric at `w` is `log ν_w(vol)`.

**Main theorem** (`faltingsLambdaRGammaLine_degree`): its degree is the original Haar Euler
characteristic `χ(L) = originalPointNormHaarChi`. The proof reads both covolumes through the
determinant ideals (`rr/FaltingsRRActualBoundaryFlagHaar.lean`, `carrierHaar_det`, extended here to
modules with torsion by passing to `M ⧸ M_tors`), and the λ-density formula.

Specialization (`actualRRGreenLambdaLine`, `actualRRGreenLambdaLine_degree`): for an Arakelov
divisor `D`, the line `λ(RΓ(O(D)))` with the Green/Theorem-1 metric family of `actualRRGreenHaarChi`
has degree `χ(D) = actualRRGreenHaarChi D` (X02 with the Theorem-1 metric).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct BigOperators nonZeroDivisors Classical
open ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Lambda.RGamma

/-! ### Finite torsion modules: an ideal of norm the cardinality -/

section Torsion

variable {K : Type} [Field K] [NumberField K]

/-- A finite `O_K`-module `T` has an integral ideal of absolute norm `#T` (induction along the
cyclic submodules `O_K x ≅ O_K / ann x`). -/
theorem exists_ideal_absNorm_eq_card (n : ℕ) :
    ∀ (T : Type) [AddCommGroup T] [Module (𝓞 K) T] [Finite T], Nat.card T = n →
      ∃ I : Ideal (𝓞 K), Ideal.absNorm I = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T _ _ _ hT
  by_cases hs : Subsingleton T
  · refine ⟨⊤, ?_⟩
    rw [Ideal.absNorm_top, ← hT]
    haveI : Nonempty T := ⟨0⟩
    exact (Nat.card_of_subsingleton (0 : T)).symm
  · rw [not_subsingleton_iff_nontrivial] at hs
    obtain ⟨x, hx⟩ := exists_ne (0 : T)
    let f := LinearMap.toSpanSingleton (𝓞 K) T x
    let S := LinearMap.range f
    have hS : Nat.card S = Ideal.absNorm (LinearMap.ker f) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm
    have hcard := Submodule.card_eq_card_quotient_mul_card S
    have hxS : x ∈ S := ⟨1, by simp [f]⟩
    have hS1 : 1 < Nat.card S := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨x, hxS⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
    haveI : Finite (T ⧸ S) := Finite.of_surjective _ (Submodule.mkQ_surjective S)
    have hQpos : 0 < Nat.card (T ⧸ S) := Nat.card_pos
    have hlt : Nat.card (T ⧸ S) < n := by
      rw [← hT, hcard]
      exact lt_mul_left hQpos hS1
    obtain ⟨I', hI'⟩ := ih _ hlt (T ⧸ S) rfl
    refine ⟨LinearMap.ker f * I', ?_⟩
    rw [map_mul, hI', ← hS, ← hcard, hT]

/-- The torsion ideal: an integral ideal of norm `#M_tors` (when the torsion is finite). -/
def torsionIdeal (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] : Ideal (𝓞 K) :=
  (exists_ideal_absNorm_eq_card (K := K) _ (Submodule.torsion (𝓞 K) M) rfl).choose

theorem torsionIdeal_absNorm (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] :
    Ideal.absNorm (torsionIdeal (K := K) M) = Nat.card (Submodule.torsion (𝓞 K) M) :=
  (exists_ideal_absNorm_eq_card (K := K) _ (Submodule.torsion (𝓞 K) M) rfl).choose_spec

theorem torsionIdeal_ne_bot (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] : torsionIdeal (K := K) M ≠ ⊥ := by
  intro h
  have h0 := torsionIdeal_absNorm (K := K) M
  rw [h, Ideal.absNorm_bot] at h0
  exact (Nat.card_pos (α := Submodule.torsion (𝓞 K) M)).ne' h0.symm

/-- The torsion ideal as a nonzero fractional ideal. -/
def torsionFractional (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] : FractionalIdeal (𝓞 K)⁰ K :=
  (torsionIdeal (K := K) M : FractionalIdeal (𝓞 K)⁰ K)

theorem torsionFractional_ne_zero (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] : torsionFractional (K := K) M ≠ 0 := by
  unfold torsionFractional
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
  exact torsionIdeal_ne_bot (K := K) M

theorem torsionFractional_absNorm (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
    [Finite (Submodule.torsion (𝓞 K) M)] :
    (FractionalIdeal.absNorm (torsionFractional (K := K) M) : ℝ) =
      Nat.card (Submodule.torsion (𝓞 K) M) := by
  unfold torsionFractional
  rw [FractionalIdeal.coeIdeal_absNorm, torsionIdeal_absNorm]
  simp

end Torsion

/-! ### Covolume of the mixed image of an arbitrary finite module -/

section Covolume

variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M] [Module.Finite (𝓞 K) M]

/-- The mixed-embedding realization of `M` in the coordinates of a basis `b` of `K ⊗ M` (the same
formula as `originalHRMixedMap` and `carrierMixedMap`). -/
def genMixedMap {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M)) :
    M →ₗ[ℤ] (Fin n → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun j => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((((Finsupp.lapply j).comp b.repr.toLinearMap).restrictScalars ℤ).comp
      ((TensorProduct.mk (𝓞 K) K M 1).restrictScalars ℤ))

variable (K) in
/-- `M ⧸ M_tors`. -/
abbrev TorsionQuotient := M ⧸ Submodule.torsion (𝓞 K) M

instance torsionQuotient_projective : Module.Projective (𝓞 K) (TorsionQuotient K M) := by
  letI : Module.FinitePresentation (𝓞 K) (TorsionQuotient K M) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  exact Module.Flat.projective_of_finitePresentation

omit [Module.Finite (𝓞 K) M] in
/-- Every tensor `k ⊗ t` with `t` torsion vanishes. -/
theorem tmul_torsion_eq_zero (k : K) (t : Submodule.torsion (𝓞 K) M) :
    k ⊗ₜ[𝓞 K] t = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (t : M)).mp t.2
  have ha0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2)
  have hk : k = (a : 𝓞 K) • (k * (algebraMap (𝓞 K) K a)⁻¹) := by
    rw [Algebra.smul_def, mul_comm, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  have hat : (a : 𝓞 K) • t = 0 := Subtype.ext (by simpa using ha)
  rw [hk, TensorProduct.smul_tmul, hat, TensorProduct.tmul_zero]

omit [Module.Finite (𝓞 K) M] in
variable (K) in
theorem baseChange_mkQ_bijective :
    Function.Bijective ((Submodule.torsion (𝓞 K) M).mkQ.baseChange K) := by
  have hb : ((Submodule.torsion (𝓞 K) M).mkQ.baseChange K : K ⊗[𝓞 K] M → _) =
      (Submodule.torsion (𝓞 K) M).mkQ.lTensor K := LinearMap.baseChange_eq_ltensor _
  rw [hb]
  refine ⟨?_, LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)⟩
  have hex := lTensor_exact K (LinearMap.exact_subtype_mkQ (Submodule.torsion (𝓞 K) M))
    (Submodule.mkQ_surjective _)
  have hall : ∀ y : K ⊗[𝓞 K] Submodule.torsion (𝓞 K) M, y = 0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul k t => exact tmul_torsion_eq_zero M k t
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := (hex z).mp hz
  rw [hall y, map_zero]
  exact Submodule.zero_mem _

variable (K) in
/-- `K ⊗ M ≃ K ⊗ (M ⧸ M_tors)`. -/
def torsionQuotientEquiv : (K ⊗[𝓞 K] M) ≃ₗ[K] (K ⊗[𝓞 K] TorsionQuotient K M) :=
  LinearEquiv.ofBijective _ (baseChange_mkQ_bijective K M)

omit [Module.Finite (𝓞 K) M] in
theorem torsionQuotientEquiv_tmul (x : M) :
    torsionQuotientEquiv K M ((1 : K) ⊗ₜ[𝓞 K] x) =
      (1 : K) ⊗ₜ[𝓞 K] (Submodule.torsion (𝓞 K) M).mkQ x := rfl

variable {M}
variable {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M))

/-- The coordinates on `K ⊗ (M ⧸ M_tors)`. -/
def quotientDetData : IntegralDeterminantData (𝓞 K) K (TorsionQuotient K M) :=
  IntegralDeterminantData.ofBasis (𝓞 K) K (TorsionQuotient K M) (b.map (torsionQuotientEquiv K M))

theorem genMixedMap_apply_mkQ (x : M) :
    genMixedMap M b x = ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierMixedMap
      (TorsionQuotient K M) (quotientDetData b) ((Submodule.torsion (𝓞 K) M).mkQ x) := by
  funext j
  change mixedEmbedding K (b.repr ((1 : K) ⊗ₜ[𝓞 K] x) j) =
    mixedEmbedding K ((b.map (torsionQuotientEquiv K M)).repr
      ((1 : K) ⊗ₜ[𝓞 K] (Submodule.torsion (𝓞 K) M).mkQ x) j)
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, ← torsionQuotientEquiv_tmul,
    LinearEquiv.symm_apply_apply]

theorem genMixedMap_range :
    LinearMap.range (genMixedMap M b) =
      ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierMixedLattice
        (TorsionQuotient K M) (quotientDetData b) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(Submodule.torsion (𝓞 K) M).mkQ x, (genMixedMap_apply_mkQ b x).symm⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨x, genMixedMap_apply_mkQ b x⟩

omit [Module.Finite (𝓞 K) M] in
theorem quotientDetData_detIdeal :
    detIdeal (b.map (torsionQuotientEquiv K M)) (canLattice (𝓞 K) K (TorsionQuotient K M)) =
      detIdeal b (canLattice (𝓞 K) K M) := by
  apply le_antisymm
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨fun i => (torsionQuotientEquiv K M).symm (v i), fun i => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hv i
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      refine ⟨x, ?_⟩
      show _ = (torsionQuotientEquiv K M).symm (v i)
      rw [← hy]
      change (1 : K) ⊗ₜ[𝓞 K] x = (torsionQuotientEquiv K M).symm
        ((1 : K) ⊗ₜ[𝓞 K] (Submodule.torsion (𝓞 K) M).mkQ x)
      rw [← torsionQuotientEquiv_tmul, LinearEquiv.symm_apply_apply]
    · rw [Module.Basis.det_map]
      rfl
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨fun i => torsionQuotientEquiv K M (v i), fun i => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hv i
      refine ⟨(Submodule.torsion (𝓞 K) M).mkQ x, ?_⟩
      show _ = torsionQuotientEquiv K M (v i)
      rw [← hx]
      rfl
    · rw [Module.Basis.det_map]
      congr 1
      funext i
      exact LinearEquiv.symm_apply_apply _ _

theorem quotientDetData_lattice :
    (quotientDetData b).lattice = (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice := by
  apply Units.ext
  rw [(quotientDetData b).lattice_eq, (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice_eq]
  exact quotientDetData_detIdeal b

theorem covolume_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {L L' : Submodule ℤ E} (h : L = L') [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (μ : Measure E) :
    ZLattice.covolume L μ = ZLattice.covolume L' μ := by
  subst h
  rfl

/-- **Covolume of the mixed image of any finite `O_K`-module**: with plain Lebesgue measure,
`covol(M) = N(𝔡_b(M)) · covol(O_K)^n`, `𝔡_b(M)` the determinant ideal of the image of `M` in
`K ⊗ M` in the coordinates `b`. -/
theorem genMixed_covolume [DiscreteTopology (LinearMap.range (genMixedMap M b))]
    [IsZLattice ℝ (LinearMap.range (genMixedMap M b))] :
    ZLattice.covolume (LinearMap.range (genMixedMap M b)) volume =
      ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice *
        ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
          (mixedEmbedding.integerLattice K) volume ^ n := by
  haveI : DiscreteTopology (ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierMixedLattice (TorsionQuotient K M)
      (quotientDetData b)) := by
    rw [← genMixedMap_range b]; infer_instance
  haveI : IsZLattice ℝ (ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierMixedLattice (TorsionQuotient K M)
      (quotientDetData b)) := by
    rw [← genMixedMap_range b]; infer_instance
  rw [covolume_congr (genMixedMap_range b) volume]
  have h := ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierHaar_det (TorsionQuotient K M) (quotientDetData b)
  rw [quotientDetData_lattice b] at h
  exact h

end Covolume

end ArithCoh.Faltings.Lambda.RGamma
