import ActualNativeUnramifiedLogReduction
import ActualSourceInd2TensorAction

/-!
Exact native p* log shell at an odd unramified ORIGINAL completion.
The full invariant PREQUOTIENT unit image is retained. Finite residue-unit
reduction supplies a prime-to-p exponent; units are not called principal.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.ActualNativeUnramifiedLogShell

open NumberField Iut.LocalConstruct
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualLocalFieldRealization
open ActualNativeLogCompletion ActualNativeLogCompletionMarking ActualMonoanalyticIsometries
open ActualSourceInd2TensorAction ActualNativeUnramifiedLogReduction
open scoped Pointwise

universe u
variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)
variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : NormedField (completionAt F (finPart F v)) :=
  Valued.toNormedField (completionAt F (finPart F v)) (WithZero (Multiplicative ℤ))
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

theorem shellScalar_odd (hodd : Odd (p : ℕ)) : shellScalar p = (p : ℚ_[p])⁻¹ := by
  have hne : (p : ℕ) ≠ 2 := by
    intro h
    have : Odd (2 : ℕ) := h ▸ hodd
    norm_num at this
  simp only [shellScalar, if_neg hne]

/-- Uniformizer criterion on the original completion, derived from ramIdx=1. -/
theorem unramified_uniformizer (hur : ramIdx F (finPart F v) = 1)
    (a : completionAt F (finPart F v)) (ha : ‖a‖ < 1) :
    ‖a‖ ≤ ‖((p : ℕ) : completionAt F (finPart F v))‖ := by
  have hpv : Valued.v ((p : ℕ) : completionAt F (finPart F v)) = WithZero.exp (-1 : ℤ) := by
    have h := valued_residueChar (finPart F v)
    rw [hur, hv.out.residueChar_finPart, Nat.cast_one] at h
    rwa [map_natCast] at h
  rw [Valued.toNormedField.norm_le_iff, hpv]
  rw [Valued.toNormedField.norm_lt_one_iff] at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]; exact zero_le
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v a = WithZero.exp m :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 ha0)).symm⟩
    rw [hm] at ha ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    rw [WithZero.exp_le_exp]
    omega

/-- A genuinely fixed prequotient unit has an actual norm-one completion preimage. -/
theorem fixedUnit_completion_preimage (u : UnitsBar p)
    (hu : u ∈ invariantUnits (completionImage p (finPart F v)) ⊤) :
    ∃ a : completionAt F (finPart F v),
      completionEmbedding p (finPart F v) a = ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∧ ‖a‖ = 1 := by
  have hfixed : ∀ σ : GK p (completionImage p (finPart F v)),
      σ (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) = ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) := by
    intro σ
    exact congrArg (fun z : UnitsBar p => (((z : (PadicAlgCl p)ˣ) : PadicAlgCl p))) (hu σ trivial)
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p))).mpr hfixed
  let a := (completionImageEquiv p (finPart F v)).symm y
  have he : completionEmbedding p (finPart F v) a = ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) := by
    calc completionEmbedding p (finPart F v) a =
        (((completionImageEquiv p (finPart F v)) a : completionImage p (finPart F v)) :
          PadicAlgCl p) := rfl
      _ = (y : PadicAlgCl p) := congrArg Subtype.val
        ((completionImageEquiv p (finPart F v)).apply_symm_apply y)
      _ = ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) := hy
  refine ⟨a, he, norm_one_of_map_norm_one
    (completionEmbedding p (finPart F v)).toRingHom ?_ ?_⟩
  · simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      completionEmbedding_continuous p (finPart F v)
  · have hn : ‖(((u : (PadicAlgCl p)ˣ) : PadicAlgCl p))‖ = 1 := u.2
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, he] using hn

set_option maxHeartbeats 1000000 in
-- Actual Galois fixed-field transport and analytic norm estimates share a large instance graph.
theorem sourceCompletionShell_subset_integers (hodd : Odd (p : ℕ))
    (hur : ramIdx F (finPart F v) = 1) :
    sourceCompletionShell p L v ⊆ Metric.closedBall 0 1 := by
  intro x hx
  change completionEmbedding p (finPart F v) x ∈ shellScalar p •
    logUnitLattice p L (completionImage p (finPart F v)) ⊤ at hx
  obtain ⟨z, ⟨_, ⟨uc, huc, rfl⟩, rfl⟩, hzx⟩ := hx
  obtain ⟨u, hu, rfl⟩ := huc
  obtain ⟨a, ha, hnorm⟩ := fixedUnit_completion_preimage p v u hu
  obtain ⟨m, hmp, hm⟩ := exists_primeTo_principal_power p.property
    (norm_natCast_lt_one_completion hv.out.residueChar_finPart) a hnorm
  have hpu : completionPrincipalUnit p (finPart F v) (a ^ m) hm = u ^ m := by
    apply Subtype.ext
    apply Units.ext
    change completionEmbedding p (finPart F v) (a ^ m) =
      (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) ^ m
    rw [map_pow, ha]
  have hlogpow : completionEmbedding p (finPart F v) (PadicLogVolume.padicLog (a ^ m)) =
      (m : PadicAlgCl p) * L.log (Additive.ofMul (quotientMap p u)) := by
    rw [← nativeLog_completion p (finPart F v) L (a ^ m) hm, hpu, map_pow]
    change L.log (m • Additive.ofMul (quotientMap p u)) = _
    rw [map_nsmul, nsmul_eq_mul]
  have hpx : (p : PadicAlgCl p) * completionEmbedding p (finPart F v) x =
      L.log (Additive.ofMul (quotientMap p u)) := by
    have h := congrArg (fun y : PadicAlgCl p => (p : PadicAlgCl p) * y) hzx
    dsimp only at h
    rw [shellScalar_odd p hodd, Algebra.smul_def, map_inv₀, map_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr p.property.ne_zero)] at h
    exact h.symm
  have heq : (m : completionAt F (finPart F v)) * (p : ℕ) * x = PadicLogVolume.padicLog (a ^ m) := by
    apply (completionEmbedding p (finPart F v)).injective
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    rw [mul_assoc, hpx, ← hlogpow]
  have hb := PadicLogVolume.norm_padicLog_le_norm_p p.property
    (norm_natCast_lt_one_completion hv.out.residueChar_finPart)
      (unramified_uniformizer p v hur _ hm)
  rw [← heq, norm_mul, norm_mul, PadicLogVolume.norm_natCast_eq_one_of_not_dvd p.property
    (norm_natCast_lt_one_completion hv.out.residueChar_finPart) hmp, one_mul] at hb
  have hp0 : 0 < ‖((p : ℕ) : completionAt F (finPart F v))‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hxnorm : ‖x‖ ≤ 1 := (mul_le_iff_le_one_right hp0).mp hb
  simpa only [Metric.mem_closedBall, dist_zero_right] using hxnorm

theorem integers_subset_sourceCompletionShell (hodd : Odd (p : ℕ)) :
    Metric.closedBall (0 : completionAt F (finPart F v)) 1 ⊆ sourceCompletionShell p L v := by
  intro x hx
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hpk := norm_natCast_lt_one_completion hv.out.residueChar_finPart
  have hsmall : ‖((p : ℕ) : completionAt F (finPart F v)) * x‖ ≤
      ‖2 * ((p : ℕ) : completionAt F (finPart F v))‖ := by
    rw [norm_mul, norm_mul, PadicLogVolume.norm_two_eq_one p.property hpk hodd, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx'
  obtain ⟨b, hb, hlog⟩ := PadicLogVolume.exists_padicLog_eq p.property hpk hsmall
  have hu : ‖(1 + b : completionAt F (finPart F v)) - 1‖ < 1 := by
    simpa using hb.trans_lt (PadicLogVolume.norm_two_mul_lt_one hpk)
  change completionEmbedding p (finPart F v) x ∈ shellScalar p •
    logUnitLattice p L (completionImage p (finPart F v)) ⊤
  refine ⟨completionEmbedding p (finPart F v) (PadicLogVolume.padicLog (1 + b)),
    completion_padicLog_mem_logUnitLattice p (finPart F v) L (1 + b) hu, ?_⟩
  rw [hlog]
  have hm : shellScalar p • (((p : ℕ) : completionAt F (finPart F v)) * x) = x := by
    rw [shellScalar_odd p hodd, Algebra.smul_def, map_inv₀, map_natCast]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p.property.ne_zero) x
  exact ((completionEmbedding p (finPart F v)).toLinearMap.map_smul (shellScalar p)
    (((p : ℕ) : completionAt F (finPart F v)) * x)).symm.trans
      (congrArg (completionEmbedding p (finPart F v)).toLinearMap hm)

/-- Exact source native shell equality, with original full-unit/Galois provenance. -/
theorem sourceCompletionShell_eq_integers (hodd : Odd (p : ℕ))
    (hur : ramIdx F (finPart F v) = 1) :
    sourceCompletionShell p L v = Metric.closedBall 0 1 :=
  Set.Subset.antisymm (sourceCompletionShell_subset_integers p L v hodd hur)
    (integers_subset_sourceCompletionShell p L v hodd)

end Iut.SourceFaithful.ActualNativeUnramifiedLogShell
