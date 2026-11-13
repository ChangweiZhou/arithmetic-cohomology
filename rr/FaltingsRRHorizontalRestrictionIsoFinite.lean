import FaltingsRRActualInverseDatumEvaluation
import FaltingsRRActualRestrictionMapNaturality
import FaltingsImageRowBaseChange

/-! SOURCE ONLY / UNCOMPILED. The actual cohomology of an arithmetic sheaf
isomorphism, its canonical determinant scalar, and the same finite-index and
complex scalar-extension formulas. This file does not assume metric invariance. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.TwistGeneration
open ArithCoh.Archimedean
open scoped Classical TensorProduct BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M) (e : N ≅ M)
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "H[" L "]" => HR φ ((Scheme.Modules.pullback E.ι).obj L) 0
local notation "pN" => originalSupportedCanonicalDetData C E N hN
local notation "pM" => originalSupportedCanonicalDetData C E M hM

/-- The original cohomology maps of the actual pullback iso in both directions. -/
def actualRRRestrictionIsoH0Equiv :
    H[N] ≃ₗ[𝓞 K] H[M] := by
  let a := (Scheme.Modules.pullback E.ι).mapIso e
  exact
    { cohomologyLinearMap φ a.hom 0 with
      invFun := cohomologyLinearMap φ a.inv 0
      left_inv := by
        intro x
        change H'map ((moduleSheafToAb E.D).map a.inv) 0 ⊤
          (H'map ((moduleSheafToAb E.D).map a.hom) 0 ⊤ x) = x
        rw [← H'map_comp, ← Functor.map_comp, a.hom_inv_id,
          CategoryTheory.Functor.map_id, H'map_id]
      right_inv := by
        intro x
        change H'map ((moduleSheafToAb E.D).map a.hom) 0 ⊤
          (H'map ((moduleSheafToAb E.D).map a.inv) 0 ⊤ x) = x
        rw [← H'map_comp, ← Functor.map_comp, a.inv_hom_id,
          CategoryTheory.Functor.map_id, H'map_id] }
local notation "eH" => actualRRRestrictionIsoH0Equiv C E N M e
local instance : Module.Finite (𝓞 K) H[N] := curve_restrict_H0_finite C E N hN
local instance : Module.Finite (𝓞 K) H[M] := curve_restrict_H0_finite C E M hM
local instance : Module.Projective (𝓞 K) H[N] := by
  haveI := curve_restrict_H0_finite C E N hN
  exact H0_projective E _ (pullback_locallyRankOne E.ι N hN)
local instance : Module.Projective (𝓞 K) H[M] := by
  haveI := curve_restrict_H0_finite C E M hM
  exact H0_projective E _ (pullback_locallyRankOne E.ι M hM)
local instance : Subsingleton (H[M] ⧸ LinearMap.range (eH).toLinearMap) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (eH).surjective)

def actualRRRestrictionIsoGenericEquiv :
    (K ⊗[𝓞 K] H[N]) ≃ₗ[K] (K ⊗[𝓞 K] H[M]) :=
  originalFiniteCokernelGenericEquiv (eH).toLinearMap (eH).injective

include e in
theorem actualRRRestrictionIso_rank :
    (pN).rank = (pM).rank := by
  have h := Fintype.card_congr (((pN).basis.map
    (actualRRRestrictionIsoGenericEquiv C E N M e)).indexEquiv (pM).basis)
  simpa only [Fintype.card_fin] using h

def actualRRRestrictionIsoDeterminant :
    K :=
  determinantScalar ((pN).basis.reindex (finCongr (actualRRRestrictionIso_rank C E N M hN hM e)))
    (pM).basis (actualRRRestrictionIsoGenericEquiv C E N M e)
theorem actualRRRestrictionIsoDeterminant_ne_zero :
    actualRRRestrictionIsoDeterminant C E N M hN hM e ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- Integral isomorphism means index one, but its CANONICAL determinant need
not be one. The actual determinant scalar is retained. -/
theorem actualRRRestrictionIso_finite_defect :
    -Real.log (ActualBoundaryFlag.latticeNorm (originalSupportedNormLineCanonicalLattice C E N hN)) +
      Real.log (ActualBoundaryFlag.latticeNorm (originalSupportedNormLineCanonicalLattice C E M hM)) =
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log (w (actualRRRestrictionIsoDeterminant C E N M hN hM e)) := by
  haveI := curve_restrict_H0_finite C E N hN
  haveI := curve_restrict_H0_finite C E M hM
  haveI := H0_projective E _ (pullback_locallyRankOne E.ι N hN)
  haveI := H0_projective E _ (pullback_locallyRankOne E.ι M hM)
  let b := (pN).basis.reindex (finCongr (actualRRRestrictionIso_rank C E N M hN hM e))
  have hb : (IntegralDeterminantData.ofBasis (𝓞 K) K H[N] b).lattice = (pN).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K H[N] b).lattice_eq]
    exact (detIdeal_reindex (pN).basis _ _).trans (pN).lattice_eq.symm
  have h := originalActualMap_card_times_norm b (pM).basis (eH).toLinearMap (eH).injective
  have hcard : Nat.card (H[M] ⧸ LinearMap.range (eH).toLinearMap) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [hb, ActualBoundaryFlag.ofBasis_lattice_eq H[M] pM, hcard, Nat.cast_one, one_mul] at h
  have hd (w : InfinitePlace K) : w (actualRRRestrictionIsoDeterminant C E N M hN hM e) ≠ 0 :=
    (w.pos_iff.mpr (actualRRRestrictionIsoDeterminant_ne_zero C E N M hN hM e)).ne'
  have hdet : determinantScalar b (pM).basis
      (originalFiniteCokernelGenericEquiv (eH).toLinearMap (eH).injective) =
      actualRRRestrictionIsoDeterminant C E N M hN hM e := rfl
  dsimp only at h
  rw [hdet] at h
  have hl := congrArg Real.log h
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (hd w))] at hl
  simp only [ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv, Real.log_pow] at hl
  simp only [originalSupportedNormLineCanonicalLattice,
    ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv]
  linarith

section Complex
variable (σ : K →+* ℂ)
local notation "Qσ[" L "]" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ L)) 0

/-- Same original scalar extensions; no complex equivalence is supplied. -/
def actualRRRestrictionIsoComplexEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Qσ[N] ≃ₗ[ℂ] Qσ[M] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalSupportedCanonicalPointScalarExtension C E N hN σ).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _ (actualRRRestrictionIsoGenericEquiv C E N M e)).trans
      (originalSupportedCanonicalPointScalarExtension C E M hM σ))

theorem actualRRRestrictionIsoComplex_determinant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantScalar
      ((originalSupportedCanonicalPointBasis C E N hN σ).reindex
        (finCongr (actualRRRestrictionIso_rank C E N M hN hM e)))
      (originalSupportedCanonicalPointBasis C E M hM σ)
      (actualRRRestrictionIsoComplexEquiv C E N M hN hM e σ) =
    σ (actualRRRestrictionIsoDeterminant C E N M hN hM e) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g := actualRRRestrictionIsoGenericEquiv C E N M e
  let b := (pN).basis.reindex (finCongr (actualRRRestrictionIso_rank C E N M hN hM e))
  have h := imageDensity_det_baseChange_map (pM).basis
    (originalSupportedCanonicalPointScalarExtension C E M hM σ) (fun i => g (b i))
  change (originalSupportedCanonicalPointBasis C E M hM σ).det
    (fun i => actualRRRestrictionIsoComplexEquiv C E N M hN hM e σ
      (((originalSupportedCanonicalPointBasis C E N hN σ).reindex
        (finCongr (actualRRRestrictionIso_rank C E N M hN hM e))) i)) = _
  have hv (i : Fin (pM).rank) :
      actualRRRestrictionIsoComplexEquiv C E N M hN hM e σ
        (((originalSupportedCanonicalPointBasis C E N hN σ).reindex
          (finCongr (actualRRRestrictionIso_rank C E N M hN hM e))) i) =
      originalSupportedCanonicalPointScalarExtension C E M hM σ ((1 : ℂ) ⊗ₜ[K] g (b i)) := by
    simp only [actualRRRestrictionIsoComplexEquiv, originalSupportedCanonicalPointBasis,
      Basis.reindex_apply, Basis.map_apply, Basis.baseChange_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul, b, g]
  simp_rw [hv]
  exact h
end Complex
end ArithCoh.Faltings.RiemannRochConstruction
