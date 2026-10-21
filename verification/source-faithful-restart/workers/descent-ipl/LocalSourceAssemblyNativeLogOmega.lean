/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import LocalSourceAssemblyNativeLogFinite

/-!
# Native closure logarithm recipe, narrow analytical prerequisites

Selected analytical proof port of LogShellGalois through the original unit
logarithm's naturality and multiplicativity. Finite fields carry exactly the
proved canonical valuation, with norm equal to the spectral norm. Generic
norm-ball identities below are supplied by that proved identity at every
actual application; no such additional hypothesis enters the final closure
logarithm. No MonoAnalytic, tensor-surjectivity or CFT imports. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogOmega

open PadicField PadicLogVolume IntermediateField Iut.LogLink
open LocalAllLogCompletionNorm LocalSourceAssemblyNativeValued
open LocalSourceAssemblyNativeLogFinite
open scoped Valued WithZero

section Generic
variable {p : ℕ} [hp : Fact p.Prime]
variable {K K' : Type*}
  [Field K] [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)]
  [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CompleteSpace K] [CharZero K]
  [Field K'] [Valued K' ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K' ℤᵐ⁰)]
  [Algebra ℚ_[p] K'] [FiniteDimensional ℚ_[p] K'] [CompleteSpace K'] [CharZero K']
  (hK : ∀ x : K, ‖x‖ ≤ 1 ↔ nrm p K x ≤ 1)
  (hK' : ∀ x : K', ‖x‖ ≤ 1 ↔ nrm p K' x ≤ 1)

include hK hK' in
theorem norm_sub_one_lt_map (f : K →ₐ[ℚ_[p]] K') {x : K} :
    ‖f x - 1‖ < 1 ↔ ‖x - 1‖ < 1 := by
  rw [← map_one f, ← map_sub, norm_lt_one_iff' hK', norm_lt_one_iff' hK, nrm_map]

include hK hK' in
/-- Continuous finite maps follow from the SAME norm balls, rather than an
assumed continuity premise on the reconstructed source map. -/
theorem continuous_algHom (f : K →ₐ[ℚ_[p]] K') : Continuous f := by
  have hpK : ‖(p : K)‖ < 1 := norm_p_lt_one hK
  have hpK' : ‖(p : K')‖ < 1 := norm_p_lt_one hK'
  have hp0 : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply continuous_of_continuousAt_zero f.toRingHom.toAddMonoidHom
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hpK'
  refine ⟨‖(p : K)‖ ^ n, pow_pos hp0 n, fun x hx => ?_⟩
  rw [dist_zero_right] at hx ⊢
  have hpne : (p : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have h1 : ‖x / (p : K) ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos hp0 n)]; exact hx.le
  have h2 : ‖f (x / (p : K) ^ n)‖ ≤ 1 := by
    rw [hK', nrm_map, ← hK]; exact h1
  have he : f x = f (x / (p : K) ^ n) * (p : K') ^ n := by
    rw [← map_natCast f, ← map_pow, ← map_mul, div_mul_cancel₀ _ hpne]
  change ‖f x‖ < ε
  rw [he, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) h2).trans_lt hn

include hK hK' in
theorem padicLog_map (f : K →ₐ[ℚ_[p]] K') {x : K} (hx : ‖x - 1‖ < 1) :
    f (padicLog x) = padicLog (f x) := by
  have h1 := (hasSum_padicLog hp.out (norm_p_lt_one hK) hx).map f
    (continuous_algHom hK hK' f)
  have h2 : (f ∘ logTerm x) = logTerm (f x) := by
    funext n
    simp only [Function.comp, logTerm, map_div₀, map_mul, map_pow, map_neg, map_one, map_sub,
      map_add, map_natCast]
  rw [h2] at h1
  exact h1.tsum_eq.symm

omit [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)] [CompleteSpace K]
  [CharZero K] [Valued K' ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K' ℤᵐ⁰)]
  [CompleteSpace K'] [CharZero K'] in
def unitGroupMap (f : K →ₐ[ℚ_[p]] K') : unitGroup p K →* unitGroup p K' where
  toFun u := ⟨Units.map (f : K →* K') (u : Kˣ), by
    change nrm p K' (f _) = 1
    rw [nrm_map]
    exact u.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

omit [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)] [CompleteSpace K]
  [CharZero K] [Valued K' ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K' ℤᵐ⁰)]
  [CompleteSpace K'] [CharZero K'] in
theorem coe_unitGroupMap (f : K →ₐ[ℚ_[p]] K') (u : unitGroup p K) :
    (((unitGroupMap f u : unitGroup p K') : K'ˣ) : K') = f ((u : Kˣ) : K) := rfl

theorem logU_eq_of_pow (u : unitGroup p K) {N : ℕ} (hN : N ≠ 0)
    (h : ‖((u : Kˣ) : K) ^ N - 1‖ < 1) :
    (logU hK u).toAdd = (N : K)⁻¹ * padicLog (((u : Kˣ) : K) ^ N) := by
  have hc : (((u ^ N : unitGroup p K) : Kˣ) : K) = ((u : Kˣ) : K) ^ N := by simp
  have h1 : (logU hK (u ^ N)).toAdd = N * (logU hK u).toAdd := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
  rw [logU_of_principal hK _ (by rw [hc]; exact h), hc] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN), one_mul]

theorem logU_map (f : K →ₐ[ℚ_[p]] K') (u : unitGroup p K) :
    f (logU hK u).toAdd = (logU hK' (unitGroupMap f u)).toAdd := by
  have hq := one_lt_q p K
  have hN : q p K - 1 ≠ 0 := by omega
  have hpr := pow_q_sub_one_principal hK u
  have hpr' : ‖(((unitGroupMap f u : unitGroup p K') : K'ˣ) : K') ^ (q p K - 1) - 1‖ < 1 := by
    rw [coe_unitGroupMap, ← map_pow, norm_sub_one_lt_map hK hK']
    exact hpr
  rw [logU_eq_of_pow hK u hN hpr, logU_eq_of_pow hK' _ hN hpr', coe_unitGroupMap,
    map_mul, map_inv₀, map_natCast, padicLog_map hK hK' f hpr, map_pow]
end Generic

theorem charZero_Ω (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] :
    CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective

namespace PadicSub
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
scoped instance instValued (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] :
    Valued F ℤᵐ⁰ := padicValued p F
scoped instance instRankOne (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] :
    Valuation.RankOne (Valued.v : Valuation F ℤᵐ⁰) := padicRankOne p F
scoped instance instCompleteSpace (F : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] F] : CompleteSpace F := completeSpace_padicValued
scoped instance instCharZero (F : IntermediateField ℚ_[p] Ω) : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
end PadicSub
open PadicSub

theorem hball_auto {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    {k : IntermediateField ℚ_[p] Ω} [FiniteDimensional ℚ_[p] k] (x : k) :
    ‖x‖ ≤ 1 ↔ nrm p k x ≤ 1 := by rw [norm_padicValued]

theorem norm_p_lt_one_auto {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    {k : IntermediateField ℚ_[p] Ω} [FiniteDimensional ℚ_[p] k] : ‖(p : k)‖ < 1 :=
  norm_p_lt_one hball_auto

/-! ### The logarithm on `𝒪^×_Ω` -/

section Omega

variable {p : ℕ} [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

variable (p Ω) in
/-- `𝒪^×_Ω = {u ∈ Ωˣ | ‖u‖ = 1}`. -/
def unitsΩ : Subgroup Ωˣ where
  carrier := {u | nrm p Ω (u : Ω) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp_all
  inv_mem' {a} ha := by simp_all [Units.val_inv_eq_inv_val]

theorem mem_unitsΩ {u : Ωˣ} : u ∈ unitsΩ p Ω ↔ nrm p Ω (u : Ω) = 1 := Iff.rfl

instance finiteDimensional_adjoin (x : Ω) : FiniteDimensional ℚ_[p] ℚ_[p]⟮x⟯ :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)

/-- A unit of `Ω` lying in a finite subextension `F`, as a unit of `𝒪_F`. -/
def finUnit (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (u : unitsΩ p Ω)
    (hF : ((u : Ωˣ) : Ω) ∈ F) : unitGroup p F :=
  ⟨Units.mk0 ⟨(u : Ωˣ), hF⟩ fun h => (u : Ωˣ).ne_zero (congrArg Subtype.val h), by
    change nrm p F ⟨_, hF⟩ = 1
    rw [← nrm_map F.val]
    exact u.2⟩

theorem coe_finUnit (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F]
    (u : unitsΩ p Ω) (hF : ((u : Ωˣ) : Ω) ∈ F) :
    ((((finUnit F u hF : unitGroup p F) : Fˣ) : F) : Ω) = ((u : Ωˣ) : Ω) := rfl

variable (p) in
/-- **The logarithm `𝒪^×_Ω → Ω`**, computed in `ℚ_p(u)`. -/
def logΩ (u : unitsΩ p Ω) : Ω :=
  ((logU hball_auto (finUnit ℚ_[p]⟮((u : Ωˣ) : Ω)⟯ u (mem_adjoin_simple_self _ _))).toAdd : Ω)

/-- **The logarithm may be computed in any finite subextension containing `u`.** -/
theorem logΩ_eq (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (u : unitsΩ p Ω)
    (hF : ((u : Ωˣ) : Ω) ∈ F) :
    logΩ p u = ((logU hball_auto (finUnit F u hF)).toAdd : Ω) := by
  set ι := IntermediateField.inclusion (adjoin_simple_le_iff.2 hF)
  have h := logU_map hball_auto hball_auto ι (finUnit ℚ_[p]⟮((u : Ωˣ) : Ω)⟯ u (mem_adjoin_simple_self _ _))
  have hu : unitGroupMap ι (finUnit ℚ_[p]⟮((u : Ωˣ) : Ω)⟯ u (mem_adjoin_simple_self _ _)) =
      finUnit F u hF := by
    apply Subtype.ext; apply Units.ext; rfl
  rw [hu] at h
  rw [← h]
  rfl

/-- The map `𝒪^×_K → 𝒪^×_Ω` induced by an embedding `f : K → Ω`. -/
def unitsΩOf {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (f : K →ₐ[ℚ_[p]] Ω) : unitGroup p K →* unitsΩ p Ω where
  toFun u := ⟨Units.map (f : K →* Ω) (u : Kˣ), by
    rw [mem_unitsΩ, Units.coe_map]
    change nrm p Ω (f _) = 1
    rw [nrm_map]
    exact u.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem coe_unitsΩOf {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (f : K →ₐ[ℚ_[p]] Ω) (u : unitGroup p K) :
    (((unitsΩOf f u : unitsΩ p Ω) : Ωˣ) : Ω) = f ((u : Kˣ) : K) := rfl

/-- **`log_Ω (f u) = f (log_K u)`** for every finite extension `K/ℚ_p` (with any valuation
structure) and every `ℚ_p`-embedding `f : K → Ω`. -/
theorem logΩ_algHom {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [CompleteSpace K] [CharZero K]
    (hK : ∀ x : K, ‖x‖ ≤ 1 ↔ nrm p K x ≤ 1)
    (f : K →ₐ[ℚ_[p]] Ω) (u : unitGroup p K) :
    logΩ p (unitsΩOf f u) = f (logU hK u).toAdd := by
  let g : K →ₐ[ℚ_[p]] f.fieldRange :=
    { toFun x := ⟨f x, x, rfl⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' x y := Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' x y := Subtype.ext (map_add f x y)
      commutes' r := Subtype.ext (f.commutes r) }
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  haveI : FiniteDimensional ℚ_[p] f.fieldRange := Module.Finite.of_surjective g.toLinearMap hg
  have hF : (((unitsΩOf f u : unitsΩ p Ω) : Ωˣ) : Ω) ∈ f.fieldRange := ⟨_, rfl⟩
  rw [logΩ_eq f.fieldRange _ hF]
  have h := logU_map hK hball_auto g u
  have hu : unitGroupMap g u = finUnit f.fieldRange _ hF := by
    apply Subtype.ext; apply Units.ext; rfl
  rw [hu] at h
  rw [← h]
  rfl

/-- The map `𝒪^×_Ω → 𝒪^×_{Ω'}` induced by a `ℚ_p`-embedding `τ : Ω → Ω'`. -/
def unitsΩMap {Ω' : Type*} [Field Ω'] [Algebra ℚ_[p] Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
    (τ : Ω →ₐ[ℚ_[p]] Ω') : unitsΩ p Ω →* unitsΩ p Ω' where
  toFun u := ⟨Units.map (τ : Ω →* Ω') (u : Ωˣ), by
    rw [mem_unitsΩ, Units.coe_map]
    change nrm p Ω' (τ _) = 1
    rw [nrm_map]
    exact u.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem coe_unitsΩMap {Ω' : Type*} [Field Ω'] [Algebra ℚ_[p] Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
    (τ : Ω →ₐ[ℚ_[p]] Ω') (u : unitsΩ p Ω) :
    (((unitsΩMap τ u : unitsΩ p Ω') : Ω'ˣ) : Ω') = τ ((u : Ωˣ) : Ω) := rfl

/-- **Naturality (equivariance) of the logarithm**: `log (τ u) = τ (log u)`. -/
theorem logΩ_unitsΩMap {Ω' : Type*} [Field Ω'] [Algebra ℚ_[p] Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
    (τ : Ω →ₐ[ℚ_[p]] Ω') (u : unitsΩ p Ω) : logΩ p (unitsΩMap τ u) = τ (logΩ p u) := by
  set F := ℚ_[p]⟮((u : Ωˣ) : Ω)⟯
  have h := logΩ_algHom hball_auto (τ.comp F.val) (finUnit F u (mem_adjoin_simple_self _ _))
  have hu : unitsΩOf (τ.comp F.val) (finUnit F u (mem_adjoin_simple_self _ _)) =
      unitsΩMap τ u := by
    apply Subtype.ext; apply Units.ext; rfl
  rw [hu] at h
  rw [h]
  rfl

theorem logΩ_mul (u v : unitsΩ p Ω) : logΩ p (u * v) = logΩ p u + logΩ p v := by
  set F := ℚ_[p]⟮((u : Ωˣ) : Ω)⟯ ⊔ ℚ_[p]⟮((v : Ωˣ) : Ω)⟯
  have hu : ((u : Ωˣ) : Ω) ∈ F := le_sup_left (a := ℚ_[p]⟮((u : Ωˣ) : Ω)⟯)
    (mem_adjoin_simple_self _ _)
  have hv : ((v : Ωˣ) : Ω) ∈ F := le_sup_right (a := ℚ_[p]⟮((u : Ωˣ) : Ω)⟯)
    (mem_adjoin_simple_self _ _)
  have huv : (((u * v : unitsΩ p Ω) : Ωˣ) : Ω) ∈ F := by
    simpa using F.mul_mem hu hv
  rw [logΩ_eq F _ huv, logΩ_eq F _ hu, logΩ_eq F _ hv]
  have : finUnit F (u * v) huv = finUnit F u hu * finUnit F v hv := by
    apply Subtype.ext; apply Units.ext; rfl
  rw [this, map_mul, toAdd_mul]
  rfl

theorem logΩ_one : logΩ p (1 : unitsΩ p Ω) = 0 := by
  have h := logΩ_mul (p := p) (1 : unitsΩ p Ω) 1
  rw [mul_one] at h
  linear_combination -h

theorem logΩ_pow (u : unitsΩ p Ω) (n : ℕ) : logΩ p (u ^ n) = n * logΩ p u := by
  induction n with
  | zero => simp [logΩ_one]
  | succ n ih => rw [pow_succ, logΩ_mul, ih]; push_cast; ring


variable (p Ω) in
/-- `log` as a homomorphism to `Multiplicative Ω`. -/
def logΩHom : unitsΩ p Ω →* Multiplicative Ω where
  toFun u := Multiplicative.ofAdd (logΩ p u)
  map_one' := by rw [logΩ_one]; rfl
  map_mul' u v := by rw [logΩ_mul]; rfl


end Omega
end Iut.SourceFaithful.LocalSourceAssemblyNativeLogOmega

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogOmega.logΩ_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogOmega.logΩ_unitsΩMap
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogOmega.logΩHom
