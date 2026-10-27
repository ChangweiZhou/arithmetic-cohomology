import FaltingsRRHorizontalNormTensorMaps

/-! SOURCE ONLY / UNCOMPILED. Retain the two actual canonical determinant
scalars. The finite tensor defect is their weighted logarithmic difference,
by the existing all-rank index formula and the literal equal cokernels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "H[" N "]" => HR φ ((Scheme.Modules.pullback E.ι).obj N) 0
local notation "HU" => HR φ (SheafOfModules.unit E.D.ringCatSheaf) 0
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM
local notation "fR" => actualRRNormTensorRightMap C E L M hL hM
local notation "fP" => actualRRNormTensorProductMap C E L M hL hM
local notation "pU" => originalSupportedUnitDetData C E
local notation "pL" => originalSupportedCanonicalDetData C E L hL
local notation "pM" => originalSupportedCanonicalDetData C E M hM
local notation "pLM" => originalSupportedCanonicalDetData C E LM hLM
local instance : Module.Finite (𝓞 K) HU := originalSupportedUnitH0_finite C E
local instance : Module.Finite (𝓞 K) H[L] := curve_restrict_H0_finite C E L hL
local instance : Module.Finite (𝓞 K) H[M] := curve_restrict_H0_finite C E M hM
local instance : Module.Finite (𝓞 K) H[LM] := curve_restrict_H0_finite C E LM hLM
local instance : Module.Projective (𝓞 K) HU := H0_projective E _ (locallyRankOne_unit E.D)
local instance : Module.Projective (𝓞 K) H[L] :=
  H0_projective E _ (pullback_locallyRankOne E.ι L hL)
local instance : Module.Projective (𝓞 K) H[M] :=
  H0_projective E _ (pullback_locallyRankOne E.ι M hM)
local instance : Module.Projective (𝓞 K) H[LM] :=
  H0_projective E _ (pullback_locallyRankOne E.ι LM hLM)
local instance : Finite (HU ⧸ LinearMap.range fR) :=
  actualRRNormTensorRightCokernel_finite C E L M hL hM
local instance : Finite (H[L] ⧸ LinearMap.range fP) :=
  actualRRNormTensorProductCokernel_finite C E L M hL hM

def actualRRNormTensorRightGenericEquiv : (K ⊗[𝓞 K] H[M]) ≃ₗ[K] (K ⊗[𝓞 K] HU) :=
  originalFiniteCokernelGenericEquiv fR (actualRRNormTensorRightMap_injective C E L M hL hM)
def actualRRNormTensorProductGenericEquiv : (K ⊗[𝓞 K] H[LM]) ≃ₗ[K] (K ⊗[𝓞 K] H[L]) :=
  originalFiniteCokernelGenericEquiv fP (actualRRNormTensorProductMap_injective C E L M hL hM)

private theorem actualRRNormTensorRight_rank : (pM).rank = (pU).rank := by
  have h := Fintype.card_congr (((pM).basis.map
    (actualRRNormTensorRightGenericEquiv C E L M hL hM)).indexEquiv (pU).basis)
  simpa only [Fintype.card_fin] using h
private theorem actualRRNormTensorProduct_rank : (pLM).rank = (pL).rank := by
  have h := Fintype.card_congr (((pLM).basis.map
    (actualRRNormTensorProductGenericEquiv C E L M hL hM)).indexEquiv (pL).basis)
  simpa only [Fintype.card_fin] using h

/-- The exact determinant of Q-to-unit in the retained arithmetic frames. -/
def actualRRNormTensorRightDeterminant : K :=
  determinantScalar
    ((pM).basis.reindex (finCongr (actualRRNormTensorRight_rank C E L M hL hM)))
    (pU).basis (actualRRNormTensorRightGenericEquiv C E L M hL hM)
/-- The exact determinant of P tensor Q-to-P in the retained arithmetic frames. -/
def actualRRNormTensorProductDeterminant : K :=
  determinantScalar
    ((pLM).basis.reindex (finCongr (actualRRNormTensorProduct_rank C E L M hL hM)))
    (pL).basis (actualRRNormTensorProductGenericEquiv C E L M hL hM)
theorem actualRRNormTensorRightDeterminant_ne_zero :
    actualRRNormTensorRightDeterminant C E L M hL hM ≠ 0 := determinantScalar_ne_zero _ _ _
theorem actualRRNormTensorProductDeterminant_ne_zero :
    actualRRNormTensorProductDeterminant C E L M hL hM ≠ 0 := determinantScalar_ne_zero _ _ _

private theorem actualRRNormTensorRight_index :
    Real.log (Nat.card (HU ⧸ LinearMap.range fR) : ℝ) +
      Real.log (ActualBoundaryFlag.latticeNorm ((pU).lattice * (pM).lattice⁻¹)) =
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log (w (actualRRNormTensorRightDeterminant C E L M hL hM)) := by
  let b := (pM).basis.reindex (finCongr (actualRRNormTensorRight_rank C E L M hL hM))
  have hb : (IntegralDeterminantData.ofBasis (𝓞 K) K H[M] b).lattice = (pM).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K H[M] b).lattice_eq,
      detIdeal_reindex, ← (pM).lattice_eq]
  have h := originalActualMap_card_times_norm b (pU).basis fR
    (actualRRNormTensorRightMap_injective C E L M hL hM)
  rw [hb, ActualBoundaryFlag.ofBasis_lattice_eq HU pU] at h
  have hn : (Nat.card (HU ⧸ LinearMap.range fR) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_ne_zero
  have hd (w : InfinitePlace K) : w (actualRRNormTensorRightDeterminant C E L M hL hM) ≠ 0 :=
    map_ne_zero (actualRRNormTensorRightDeterminant_ne_zero C E L M hL hM)
  have hlog := congrArg Real.log h
  rw [Real.log_mul hn (ActualBoundaryFlag.latticeNorm_ne_zero _),
    Real.log_prod (fun w _ => pow_ne_zero _ (hd w))] at hlog
  simpa only [actualRRNormTensorRightDeterminant, Real.log_pow] using hlog

private theorem actualRRNormTensorProduct_index :
    Real.log (Nat.card (H[L] ⧸ LinearMap.range fP) : ℝ) +
      Real.log (ActualBoundaryFlag.latticeNorm ((pL).lattice * (pLM).lattice⁻¹)) =
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log (w (actualRRNormTensorProductDeterminant C E L M hL hM)) := by
  let b := (pLM).basis.reindex (finCongr (actualRRNormTensorProduct_rank C E L M hL hM))
  have hb : (IntegralDeterminantData.ofBasis (𝓞 K) K H[LM] b).lattice = (pLM).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K H[LM] b).lattice_eq,
      detIdeal_reindex, ← (pLM).lattice_eq]
  have h := originalActualMap_card_times_norm b (pL).basis fP
    (actualRRNormTensorProductMap_injective C E L M hL hM)
  rw [hb, ActualBoundaryFlag.ofBasis_lattice_eq H[L] pL] at h
  have hn : (Nat.card (H[L] ⧸ LinearMap.range fP) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_ne_zero
  have hd (w : InfinitePlace K) : w (actualRRNormTensorProductDeterminant C E L M hL hM) ≠ 0 :=
    map_ne_zero (actualRRNormTensorProductDeterminant_ne_zero C E L M hL hM)
  have hlog := congrArg Real.log h
  rw [Real.log_mul hn (ActualBoundaryFlag.latticeNorm_ne_zero _),
    Real.log_prod (fun w _ => pow_ne_zero _ (hd w))] at hlog
  simpa only [actualRRNormTensorProductDeterminant, Real.log_pow] using hlog

/-- Finite defect of the actual canonical norm lattices. The SAME two maps'
determinants occur in the point formula; no norm/Pic equality is assumed. -/
theorem actualRRNormTensor_finite_defect :
    -Real.log (ActualBoundaryFlag.latticeNorm
      (originalSupportedNormLineCanonicalLattice C E LM hLM)) +
    Real.log (ActualBoundaryFlag.latticeNorm
      (originalSupportedNormLineCanonicalLattice C E L hL)) +
    Real.log (ActualBoundaryFlag.latticeNorm
      (originalSupportedNormLineCanonicalLattice C E M hM)) =
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      (Real.log (w (actualRRNormTensorProductDeterminant C E L M hL hM)) -
        Real.log (w (actualRRNormTensorRightDeterminant C E L M hL hM))) := by
  have hR := actualRRNormTensorRight_index C E L M hL hM
  have hP := actualRRNormTensorProduct_index C E L M hL hM
  rw [actualRRNormTensorCokernel_card C E L M hL hM] at hP
  simp only [ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv] at hR hP
  simp only [originalSupportedNormLineCanonicalLattice,
    ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv, mul_sub, Finset.sum_sub_distrib]
  linarith
end ArithCoh.Faltings.RiemannRochConstruction
