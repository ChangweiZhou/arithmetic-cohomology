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

local macro "boundaryFlag%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualBoundaryFlagHaar
    (`ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag ++ n.getId.eraseMacroScopes))

local macro "chiCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "chiDens%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "chiRead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "chiBase%" k:term:max : term => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalBaseHaarCovolume)
  `(@$id $k _ _)

local macro "signedLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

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
    [d' : DiscreteTopology L'] [z' : IsZLattice ℝ L'] (μ : Measure E) :
    ZLattice.covolume L μ = ZLattice.covolume L' μ := by
  subst h
  rfl

/-- **Covolume of the mixed image of any finite `O_K`-module**: with plain Lebesgue measure,
`covol(M) = N(𝔡_b(M)) · covol(O_K)^n`, `𝔡_b(M)` the determinant ideal of the image of `M` in
`K ⊗ M` in the coordinates `b`. Stated for any lattice `Λ` equal to the image. -/
theorem genMixed_covolume (Λ : Submodule ℤ (Fin n → mixedEmbedding.mixedSpace K))
    (hΛ : Λ = LinearMap.range (genMixedMap M b)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume Λ volume =
      ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm
          (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice *
        ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
          (mixedEmbedding.integerLattice K) volume ^ n := by
  rw [covolume_congr (hΛ.trans (genMixedMap_range b))
    (d' := (boundaryFlag% carrierMixedLattice_isDiscrete) (TorsionQuotient K M) (quotientDetData b))
    (z' := (boundaryFlag% carrierMixedLattice_isZLattice) (TorsionQuotient K M) (quotientDetData b))
    volume]
  have h := ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.carrierHaar_det
    (TorsionQuotient K M) (quotientDetData b)
  rw [quotientDetData_lattice b] at h
  exact h

end Covolume

/-! ### λ(RΓ(X, L)) -/

section Surface

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The determinant ideal `𝔡(H^q) ⊂ K` of `H^q(X, L)` in the generic coordinates of the
original χ. -/
def hqDetIdeal (q : ℕ) : (Submodule (𝓞 K) K)ˣ :=
  haveI := (chiCoord% originalHRFinite) C L hL q
  (IntegralDeterminantData.ofBasis (𝓞 K) K (HR (baseHom C.f) L q)
    ((chiCoord% originalHRBasis) C L hL q)).lattice

/-- `#H^q(X, L)_tors` is finite (registered locally). -/
instance hqTorsion_finite (q : ℕ) : Finite (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)) :=
  originalArithmeticHqTorsion_finite C L hL q

/-- The `O_K`-lattice of `λ(RΓ(X, L)) = det H⁰ ⊗ (det H¹)⁻¹` in the coordinate of the generic
volume element: `𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹`. -/
def lambdaLattice : FractionalIdeal (𝓞 K)⁰ K :=
  haveI := hqTorsion_finite C L hL 0
  haveI := hqTorsion_finite C L hL 1
  ((ActualRR.fractionalCoordinates (hqDetIdeal C L hL 0) : FractionalIdeal (𝓞 K)⁰ K) *
      ((ActualRR.fractionalCoordinates (hqDetIdeal C L hL 1))⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) *
    torsionFractional (K := K) (HR (baseHom C.f) L 1) *
    (torsionFractional (K := K) (HR (baseHom C.f) L 0))⁻¹

theorem lambdaLattice_ne_zero : lambdaLattice C L hL ≠ 0 := by
  haveI := hqTorsion_finite C L hL 0
  haveI := hqTorsion_finite C L hL 1
  unfold lambdaLattice
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (torsionFractional_ne_zero _)) (inv_ne_zero (torsionFractional_ne_zero _))

theorem lambdaLattice_absNorm :
    (FractionalIdeal.absNorm (lambdaLattice C L hL) : ℝ) =
      ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm
          (hqDetIdeal C L hL 0) *
        (ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm
          (hqDetIdeal C L hL 1))⁻¹ *
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) : ℝ) *
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ)⁻¹ := by
  haveI := hqTorsion_finite C L hL 0
  haveI := hqTorsion_finite C L hL 1
  unfold lambdaLattice
  rw [map_mul, map_mul, map_mul, map_inv₀, Units.val_inv_eq_inv_val, map_inv₀]
  push_cast
  rw [torsionFractional_absNorm, torsionFractional_absNorm]
  rfl

/-- **`λ(RΓ(X, L))` as a metrized fractional line**, for a positive norm family `ν_w` on
`λ(RΓ(X_w, L))`: the lattice `lambdaLattice` (in the coordinate of the generic volume element
`vol = det b₀ ⊗ (det b₁)^∨`) and the metric `log ν_w(vol)`. -/
def lambdaLine
    (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding L) → ℝ) :
    ArithCoh.Parshin.MetrizedFractionalLine K where
  lattice := lambdaLattice C L hL
  lattice_ne_zero := lambdaLattice_ne_zero C L hL
  logMetric w := Real.log (ν w ((chiDens% originalPointVolumeElement) C L hL w.embedding))

/-- The H^q covolume through the determinant ideal. -/
theorem hq_covolume (q : ℕ) :
    (chiRead% originalChiPlainVolume) C L hL q =
      ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm
          (hqDetIdeal C L hL q) *
        ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
          (mixedEmbedding.integerLattice K) volume ^ originalHRRank C L q := by
  haveI := (chiCoord% originalHRFinite) C L hL q
  haveI := (chiDens% originalHRMixedLattice_isDiscrete) C L hL q
  haveI := (chiDens% originalHRMixedLattice_isZLattice) C L hL q
  exact genMixed_covolume ((chiCoord% originalHRBasis) C L hL q)
    ((chiCoord% originalHRMixedLattice) C L hL q) rfl

theorem integerLattice_covolume_pos :
    0 < ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
      (mixedEmbedding.integerLattice K) volume := ZLattice.covolume_pos _ _

/-- The base covolume `vol(O_K ⊗ ℝ / O_K)` for `2^{r₂}·vol` is `2^{r₂}·covol(O_K)`. -/
theorem baseCovolume_log :
    Real.log (chiBase% K) - (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2 =
      Real.log (ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
        (mixedEmbedding.integerLattice K) volume) := by
  have h1 : (chiBase% K) = (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
      ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
        (mixedEmbedding.integerLattice K) volume := by
    change ZLattice.covolume (E := mixedEmbedding.mixedSpace K) (mixedEmbedding.idealLattice K
      (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
      (ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume) = _
    rw [ActualRR.actualHaarCovolume_smul _ _ _ (pow_pos (by norm_num) _),
      mixedEmbedding.covolume_idealLattice, mixedEmbedding.covolume_integerLattice]
    simp
  rw [h1, Real.log_mul (pow_ne_zero _ (by norm_num)) (integerLattice_covolume_pos (K := K)).ne',
    Real.log_pow]
  ring

/-- The reference χ (before the λ-density) is `−log N(lambdaLattice)`. -/
theorem referenceHaarChi_eq :
    (chiDens% originalReferenceHaarChi) C L hL =
      -Real.log (FractionalIdeal.absNorm (lambdaLattice C L hL) : ℝ) := by
  have hB := integerLattice_covolume_pos (K := K)
  have hN0 := ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm_ne_zero
    (hqDetIdeal C L hL 0)
  have hN1 := ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm_ne_zero
    (hqDetIdeal C L hL 1)
  have ht0 := (chiRead% originalChiTorsionOrder_ne_zero) C L hL 0
  have ht1 := (chiRead% originalChiTorsionOrder_ne_zero) C L hL 1
  rw [(chiRead% originalReferenceHaarChi_unscaled) C L hL, hq_covolume C L hL 0,
    hq_covolume C L hL 1, baseCovolume_log, lambdaLattice_absNorm]
  have hN1' : (ArithCoh.Faltings.RiemannRochConstruction.ActualBoundaryFlag.latticeNorm
      (hqDetIdeal C L hL 1))⁻¹ ≠ 0 := inv_ne_zero hN1
  have ht0' : ((Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero ht0
  rw [Real.log_mul hN0 (pow_ne_zero _ hB.ne'), Real.log_mul hN1 (pow_ne_zero _ hB.ne'),
    Real.log_pow, Real.log_pow,
    Real.log_mul (mul_ne_zero (mul_ne_zero hN0 hN1') ht1) ht0',
    Real.log_mul (mul_ne_zero hN0 hN1') ht1, Real.log_mul hN0 hN1', Real.log_inv, Real.log_inv]
  ring

/-- **X02 at the line level: `deg λ(RΓ(X, L)) = χ(L)`**, the original Haar Euler characteristic
of `H⁰(X, L)`, `H¹(X, L)` with the λ-density of `ν`. -/
theorem lambdaLine_degree
    (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < ν w t) :
    (lambdaLine C L hL ν).degree = (chiDens% originalPointNormHaarChi) C L hL ν := by
  rw [(chiDens% originalPointNormHaarChi_density) C L hL ν hν, referenceHaarChi_eq]
  rfl

end Surface

/-! ### Arakelov divisors: `λ(RΓ(O(D)))` with the Green/Theorem-1 metric -/

section Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- **`λ(RΓ(X, O(D)))` with the Green (Theorem-1) metric** of `actualRRGreenHaarChi`. -/
def actualRRGreenLambdaLine (D : (signedLines% actualRRDivisor) C) :
    ArithCoh.Parshin.MetrizedFractionalLine K :=
  lambdaLine C ((signedLines% actualRRDivisorSheaf) C hregular hdim D)
    ((signedLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
    (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D)

/-- **X02 with the Theorem-1 metric**: `deg λ(RΓ(O(D))) = χ(D)`. -/
theorem actualRRGreenLambdaLine_degree (D : (signedLines% actualRRDivisor) C) :
    (actualRRGreenLambdaLine C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D).degree =
      actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D :=
  lambdaLine_degree C _ _ _
    (actualRRGreenLambdaNorm_pos C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D)

end Divisor

end ArithCoh.Faltings.Lambda.RGamma

#print axioms ArithCoh.Faltings.Lambda.RGamma.genMixed_covolume
#print axioms ArithCoh.Faltings.Lambda.RGamma.lambdaLine_degree
#print axioms ArithCoh.Faltings.Lambda.RGamma.actualRRGreenLambdaLine_degree
