import LocalSourceAssemblyNativeLogOmega

/-!
# Native logarithm kernel and surjectivity without the CFT tensor route

On each actual finite source field the PROVED principal-log limit formula
shows principal p-powers tend to1. If log vanishes, the PROVED small-ball
isometry forces one such power to equal1. Small exponential surjectivity
after p-scaling yields rational-span surjectivity in the SAME closure.
These supply the original logOmega kernel/span API with only analytic and
finite-residue prerequisites. No source comparisons or new axioms. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogKernel

open Filter Topology PadicField PadicLogVolume IntermediateField
open LocalSourceAssemblyNativeLogFinite LocalSourceAssemblyNativeLogOmega
open LocalSourceAssemblyNativeLogOmega.PadicSub
open scoped Valued WithZero

variable {p : ℕ} [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

/-- The finite analytic logarithm kills exactly torsion, with no volume or
local-class-field-theoretic input. -/
theorem exists_pow_eq_one_of_logU_eq_zero
    (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F]
    (u : unitGroup p F) (hu : (logU hball_auto u).toAdd = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
  let nf : NormedField F := Valued.toNormedField F ℤᵐ⁰
  letI : NormedField F := nf
  let nr : NonUnitalSeminormedRing F :=
    @SeminormedRing.toNonUnitalSeminormedRing F
      (@NormedRing.toSeminormedRing F
        (@NormedField.toNormedCommRing F nf).toNormedRing)
  letI : ContinuousMul F := @NonUnitalSeminormedRing.toContinuousMul F nr
  letI : SeparatelyContinuousMul F := {
    continuous_const_mul := continuous_const.mul continuous_id
    continuous_mul_const := continuous_id.mul continuous_const }
  let N := q p F - 1
  have hN : N ≠ 0 := by have := one_lt_q p F; dsimp [N]; omega
  let x : F := ((u : Fˣ) : F) ^ N
  have hx : ‖x - 1‖ < 1 := pow_q_sub_one_principal hball_auto u
  have hlog : padicLog x = 0 := by
    change (N : F)⁻¹ * padicLog x = 0 at hu
    exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hN))
  have hpk : ‖(p : F)‖ < 1 := norm_p_lt_one_auto
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have ht := tendsto_pow_sub_one_div hp.out hpk hx
  have hmul := ht.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpk)
  rw [mul_zero] at hmul
  have hseq : Tendsto (fun n : ℕ => x ^ (p ^ n) - 1) atTop (𝓝 (0 : F)) := by
    exact hmul.congr (fun n => div_mul_cancel₀ _ (pow_ne_zero _ hp0))
  have hr : 0 < ‖2 * (p : F)‖ := norm_pos_iff.mpr (mul_ne_zero two_ne_zero hp0)
  have he := Metric.tendsto_nhds.mp hseq ‖2 * (p : F)‖ hr
  obtain ⟨n, hn⟩ := he.exists
  rw [dist_zero_right] at hn
  have hz : padicLog (x ^ (p ^ n)) = 0 := by
    rw [padicLog_pow hp.out hpk hx, hlog, mul_zero]
  have hnorm := norm_padicLog_one_add hball_auto hn.le
  have harg : 1 + (x ^ (p ^ n) - 1) = x ^ (p ^ n) := by ring
  rw [harg, hz, norm_zero] at hnorm
  have hpow : x ^ (p ^ n) = 1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  refine ⟨N * p ^ n, mul_ne_zero hN (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  apply Subtype.ext
  apply Units.ext
  change ((u : Fˣ) : F) ^ (N * p ^ n) = 1
  rw [pow_mul]
  exact hpow

/-- The closure unit logarithm's kernel is its OWN full torsion subgroup. -/
theorem logΩ_eq_zero_iff (u : unitsΩ p Ω) :
    logΩ p u = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
  haveI := charZero_Ω p Ω
  constructor
  · intro h
    let F := ℚ_[p]⟮((u : Ωˣ) : Ω)⟯
    have h' : (logU hball_auto (finUnit F u (mem_adjoin_simple_self _ _))).toAdd = 0 := by
      apply Subtype.ext
      exact h
    obtain ⟨n, hn, hpow⟩ := exists_pow_eq_one_of_logU_eq_zero F _ h'
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    apply Units.ext
    have he := congrArg (fun z : unitGroup p F => (((z : Fˣ) : F) : Ω)) hpow
    simpa [coe_finUnit] using he
  · rintro ⟨n, hn, hpow⟩
    have h := logΩ_pow (p := p) u n
    rw [hpow, logΩ_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- Every closure element becomes an actual unit logarithm after a NONZERO
integer p-scaling; no tensor/perfected surrogate carrier appears. -/
theorem exists_logΩ_eq (y : Ω) :
    ∃ s : ℤ, s ≠ 0 ∧ ∃ u : unitsΩ p Ω, (s : Ω) * y = logΩ p u := by
  let F := ℚ_[p]⟮y⟯
  let nf : NormedField F := Valued.toNormedField F ℤᵐ⁰
  letI : NormedField F := nf
  let nr : NonUnitalSeminormedRing F :=
    @SeminormedRing.toNonUnitalSeminormedRing F
      (@NormedRing.toSeminormedRing F
        (@NormedField.toNormedCommRing F nf).toNormedRing)
  letI : ContinuousMul F := @NonUnitalSeminormedRing.toContinuousMul F nr
  letI : SeparatelyContinuousMul F := {
    continuous_const_mul := continuous_const.mul continuous_id
    continuous_mul_const := continuous_id.mul continuous_const }
  let yf : F := ⟨y, mem_adjoin_simple_self _ _⟩
  have hpk : ‖(p : F)‖ < 1 := norm_p_lt_one_auto
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hr : 0 < ‖2 * (p : F)‖ := norm_pos_iff.mpr (mul_ne_zero two_ne_zero hp0)
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpk).mul_const yf
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht ‖2 * (p : F)‖ hr).exists
  rw [dist_zero_right] at hn
  obtain ⟨a, ha, hloga⟩ := exists_padicLog_eq hp.out hpk hn.le
  have ha1 : ‖a‖ < 1 := ha.trans_lt (norm_two_mul_lt_one hpk)
  have hpr : ‖(1 + a) - 1‖ < 1 := by simpa only [add_sub_cancel_left] using ha1
  let u : unitGroup p F := ⟨Units.mk0 (1 + a) (ne_zero_of_norm_sub_one_lt hpr), by
    change nrm p F (1 + a) = 1
    exact (norm_eq_one_iff_nrm hball_auto _).mp (norm_eq_one_of_norm_sub_one_lt hpr)⟩
  refine ⟨(p ^ n : ℕ), by exact_mod_cast pow_ne_zero n hp.out.ne_zero,
    unitsΩOf F.val u, ?_⟩
  rw [logΩ_algHom hball_auto F.val u, logU_of_principal hball_auto u hpr]
  change (((p ^ n : ℕ) : ℤ) : Ω) * y = F.val (padicLog (1 + a))
  rw [hloga, map_mul, map_pow, map_natCast]
  simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow]
  rfl

end Iut.SourceFaithful.LocalSourceAssemblyNativeLogKernel

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogKernel.logΩ_eq_zero_iff
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogKernel.exists_logΩ_eq
