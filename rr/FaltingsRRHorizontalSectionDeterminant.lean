import FaltingsRRHorizontalSectionCokernel
import FaltingsRRActualBoundaryFlagHaar
import Mathlib.RingTheory.Flat.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! SOURCE ONLY / UNCOMPILED. The generic determinant and index formula of
the SAME restricted canonical-section H0 map, in the SAME canonical unit and
numerator frames. The actual scalar is retained, not set to one by choosing
a different arithmetic frame. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.TwistGeneration
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "sectionDetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionDetOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Localizing an actual injection with finite cokernel is bijective.
Surjectivity uses the cardinal annihilator of that very cokernel. -/
def originalFiniteCokernelGenericEquiv
    {K : Type} [Field K] [NumberField K]
    {M N : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [AddCommGroup N] [Module (𝓞 K) N]
    (f : M →ₗ[𝓞 K] N) (hf : Function.Injective f)
    [Finite (N ⧸ LinearMap.range f)] :
    (K ⊗[𝓞 K] M) ≃ₗ[K] (K ⊗[𝓞 K] N) := by
  let Q := N ⧸ LinearMap.range f
  let n := Nat.card Q
  have hn : n ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have lift (y : N) : ∃ x : M, f x = (n : 𝓞 K) • y := by
    apply (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mp
    change (n : 𝓞 K) • (Submodule.Quotient.mk y : Q) = 0
    simpa only [Nat.cast_smul_eq_nsmul] using
      (card_nsmul_eq_zero' (x := (Submodule.Quotient.mk y : Q)))
  apply LinearEquiv.ofBijective (f.baseChange K)
  constructor
  · exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add z z' hz hz' =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨x', rfl⟩ := hz'
      exact ⟨x + x', map_add _ _ _⟩
    | tmul c y =>
      obtain ⟨x, hx⟩ := lift y
      refine ⟨(c / (n : K)) ⊗ₜ[𝓞 K] x, ?_⟩
      rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_smul]
      change ((n : K) * (c / (n : K))) ⊗ₜ[𝓞 K] y = c ⊗ₜ[𝓞 K] y
      congr 1
      field_simp

/-- Exact determinant-image/index formula. It is the retained all-rank Haar
index application plus ordinary change of basis, not a norm-line assumption. -/
theorem originalActualMap_card_times_norm
    {K : Type} [Field K] [NumberField K]
    {M N : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.Finite (𝓞 K) M] [Module.Projective (𝓞 K) M]
    [AddCommGroup N] [Module (𝓞 K) N]
    [Module.Finite (𝓞 K) N] [Module.Projective (𝓞 K) N]
    {n : ℕ} (bM : Basis (Fin n) K (K ⊗[𝓞 K] M))
    (bN : Basis (Fin n) K (K ⊗[𝓞 K] N))
    (f : M →ₗ[𝓞 K] N) (hf : Function.Injective f)
    [Finite (N ⧸ LinearMap.range f)] :
    let e := originalFiniteCokernelGenericEquiv f hf
    let d := determinantScalar bM bN e
    (Nat.card (N ⧸ LinearMap.range f) : ℝ) *
        ActualBoundaryFlag.latticeNorm
          ((IntegralDeterminantData.ofBasis (𝓞 K) K N bN).lattice *
            (IntegralDeterminantData.ofBasis (𝓞 K) K M bM).lattice⁻¹) =
      ∏ w : InfinitePlace K, (w d) ^ w.mult := by
  let e := originalFiniteCokernelGenericEquiv f hf
  let bI := bM.map e
  let pM := IntegralDeterminantData.ofBasis (𝓞 K) K M bM
  let pN := IntegralDeterminantData.ofBasis (𝓞 K) K N bN
  let pI := IntegralDeterminantData.ofBasis (𝓞 K) K N bI
  let d := determinantScalar bM bN e
  have hc := ActualBoundaryFlag.actualMap_card_coker_eq_norm_ratio bM bI f (by
    intro x
    change (bM.map e).repr (e ((1 : K) ⊗ₜ[𝓞 K] x)) = bM.repr ((1 : K) ⊗ₜ[𝓞 K] x)
    simp only [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply])
  have hI : (pN.lattice : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {d} * (pI.lattice : Submodule (𝓞 K) K) := by
    rw [pN.lattice_eq, pI.lattice_eq]
    erw [detIdeal_basis_change bI bN]
    rfl
  have hfrac : (ActualRR.fractionalCoordinates pN.lattice : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ d *
        (ActualRR.fractionalCoordinates pI.lattice : FractionalIdeal (𝓞 K)⁰ K) := by
    apply FractionalIdeal.coeToSubmodule_injective
    simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
      ActualRR.fractionalCoordinates_submodule]
    exact hI
  have hnorm : ActualBoundaryFlag.latticeNorm pN.lattice =
      (∏ w : InfinitePlace K, (w d) ^ w.mult) * ActualBoundaryFlag.latticeNorm pI.lattice := by
    change (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates pN.lattice :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) = _
    rw [hfrac, map_mul, Rat.cast_mul, FractionalIdeal.absNorm_span_singleton,
      ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply]
    rfl
  change (Nat.card (N ⧸ LinearMap.range f) : ℝ) *
      ActualBoundaryFlag.latticeNorm (pN.lattice * pM.lattice⁻¹) = _
  rw [ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv, hc, hnorm]
  field_simp [ActualBoundaryFlag.latticeNorm_ne_zero pM.lattice,
    ActualBoundaryFlag.latticeNorm_ne_zero pI.lattice]
  simp only [pM, pI, d, e]
  rw [mul_div_assoc, div_self (ActualBoundaryFlag.latticeNorm_ne_zero _), mul_one]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p q : (sectionDetLines% actualRRPrime) C)
  (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q)
local notation "Nq" => (sectionDetLines% actualRRDivisorSheaf) C hregular hdim
  (finitePrime ((sectionDetLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "hNq" => (sectionDetLines% actualRRDivisorSheaf_locallyRankOne)
  C hregular hdim (finitePrime ((sectionDetLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "L" => (Scheme.Modules.pullback ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj Nq
local notation "hL" => pullback_locallyRankOne ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι Nq hNq
local notation "φ" => baseHom (((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)
local notation "M₀" => HR φ (SheafOfModules.unit ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).D.ringCatSheaf) 0
local notation "M₁" => HR φ L 0
local notation "f" => (sectionDetOriginal% actualRRHorizontalRestrictionSectionH0)
  C hregular hdim p q hp
local instance : IsIntegral ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).D := (sectionDetLines% actualRRPrimeClosure_isIntegral) C p
local instance : IsAffine ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).D := isAffine_of_isAffineHom (((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)
local instance : Module.Finite (𝓞 K) M₀ := originalSupportedUnitH0_finite C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)
local instance : Module.Finite (𝓞 K) M₁ := curve_restrict_H0_finite C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq
local instance : Module.Projective (𝓞 K) M₀ := H0_projective ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) _ (locallyRankOne_unit ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).D)
local instance : Module.Projective (𝓞 K) M₁ := H0_projective ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) L hL
include hpq in
private theorem actualRRHorizontalPrimeSection_finiteCokernel :
    Finite (M₁ ⧸ LinearMap.range f) := by
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  exact Finite.of_equiv _
    (actualRRHorizontalPrimeSectionCokernelEquivMeeting C hregular hdim p q hp hpq).symm.toEquiv

include hpq in
/-- Actual H0 injectivity, using the normalized original kernel map. -/
theorem actualRRHorizontalPrimeSectionH0_injective : Function.Injective f := by
  let a := (pullbackUnitIso ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).inv ≫ (Scheme.Modules.pullback ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).map
    ((sectionDetOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q)
  obtain ⟨U, ⟨A⟩⟩ := ArithCoh.ClosedImmersion.exists_finiteAffineAtlas L
    (localFrames_of_locallyRankOne L hL)
  let hs := actualRRHorizontalPrimeCanonicalSection_ne_zero C hregular hdim p q hp hpq
  letI : Mono a := by
    rw [← originalNativeSectionKernelIso_insertion L hL U A a hs]
    infer_instance
  exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ ((moduleSheafToAb ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp).D).map a)

/-- The actual generic section map, not an arbitrarily supplied equivalence. -/
def actualRRHorizontalPrimeSectionGenericEquiv : (K ⊗[𝓞 K] M₀) ≃ₗ[K] (K ⊗[𝓞 K] M₁) :=
  letI := actualRRHorizontalPrimeSection_finiteCokernel C hregular hdim p q hp hpq
  originalFiniteCokernelGenericEquiv f
    (actualRRHorizontalPrimeSectionH0_injective C hregular hdim p q hp hpq)

include hpq in
private theorem actualRRHorizontalPrimeSection_rank : (originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).rank = (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).rank := by
  have h := Fintype.card_congr (((originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).basis.map
    (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)).indexEquiv (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).basis)
  simpa only [Fintype.card_fin] using h

/-- Determinant in the retained canonical arithmetic unit/numerator bases. -/
def actualRRHorizontalPrimeSectionDeterminant : K :=
  determinantScalar
    ((originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).basis.reindex (finCongr (actualRRHorizontalPrimeSection_rank C hregular hdim p q hp hpq)))
    (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).basis (actualRRHorizontalPrimeSectionGenericEquiv C hregular hdim p q hp hpq)

include hpq in
theorem actualRRHorizontalPrimeSectionDeterminant_ne_zero :
    actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- Actual canonical restricted norm lattice, actual finite I04, and the SAME
section determinant. The archimedean companion cancels this determinant. -/
theorem actualRRHorizontalPrimeSection_finite_degree :
    -Real.log (ActualBoundaryFlag.latticeNorm
      (originalSupportedNormLineCanonicalLattice C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq)) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (w (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)) := by
  letI := actualRRHorizontalPrimeSection_finiteCokernel C hregular hdim p q hp hpq
  let bU := (originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).basis.reindex
    (finCongr (actualRRHorizontalPrimeSection_rank C hregular hdim p q hp hpq))
  have hu : (IntegralDeterminantData.ofBasis (𝓞 K) K M₀ bU).lattice = (originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K M₀ bU).lattice_eq]
    erw [detIdeal_reindex]
    rw [ ← (originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).lattice_eq]
  have hn := ActualBoundaryFlag.ofBasis_lattice_eq M₁ (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq)
  have h := originalActualMap_card_times_norm bU (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).basis f
    (actualRRHorizontalPrimeSectionH0_injective C hregular hdim p q hp hpq)
  change (Nat.card (M₁ ⧸ LinearMap.range f) : ℝ) *
      ActualBoundaryFlag.latticeNorm
        ((IntegralDeterminantData.ofBasis (𝓞 K) K M₁ (originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).basis).lattice *
          (IntegralDeterminantData.ofBasis (𝓞 K) K M₀ bU).lattice⁻¹) =
    ∏ w : InfinitePlace K,
      (w (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)) ^ w.mult at h
  rw [hu, hn] at h
  have hc : (Nat.card (M₁ ⧸ LinearMap.range f) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
  have hd (w : InfinitePlace K) :
      w (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq) ≠ 0 :=
    (map_ne_zero w).mpr (actualRRHorizontalPrimeSectionDeterminant_ne_zero C hregular hdim p q hp hpq)
  have hl := congrArg Real.log h
  rw [Real.log_mul hc (ActualBoundaryFlag.latticeNorm_ne_zero _), Real.log_prod
    (fun w _ => pow_ne_zero _ (hd w))] at hl
  simp only [Real.log_pow] at hl
  erw [actualRRHorizontalPrimeSectionCokernel_log_card C hregular hdim p q hp hpq] at hl
  change -Real.log (ActualBoundaryFlag.latticeNorm ((originalSupportedCanonicalDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp) Nq hNq).lattice * (originalSupportedUnitDetData C ((sectionDetLines% actualRRHorizontalCartier) C hregular hdim p hp)).lattice⁻¹)) = _
  linarith
end ArithCoh.Faltings.RiemannRochConstruction
