import RequestProject.Deligne.FRR.ZKCountMem
import RequestProject.Deligne.FRR.ZKLatticeH0
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Row Z15 `hdual` (R4), steps (a), (b): the chart rings are Dedekind, `Iᵛ = I⁻¹·Aᵛ` by orders (worker wF1)

Pure algebra. `R → E` a Dedekind domain and its fraction field, `F/E` finite separable, `B` an `R`-algebra
inside `F` (`F = Frac B`). On the generic fibre: `R = K[X]` acting through `x` (chart 0) or `y = x⁻¹` (chart 1),
`E = K(x)`, `F = K(X)`, `B = Aᵢ = K·Γ(Vᵢ, O)`.
* `zd_isIntegrallyClosed_of_iInf`: `B = ⋂_q O_q` with every `O_q` integrally closed in `F` ⇒ `B` integrally
  closed (with `O_q = O_{X,q}`, `q` horizontal in `Vᵢ`, DVRs);
* **`zd_isIntegralClosure`**, **`zd_isDedekindDomain`**: `B` finite over `R`, integrally closed ⇒ `B` is the
  integral closure of `R` in `F`, hence Dedekind;
* `zd_trDual0_coe`, `zd_trDual1_coe`: the basis-free duals `zdTrDual0`, `zdTrDual1` of `ZKLatticeH0` are
  Mathlib's `Submodule.traceDual R E` for `R = K[x]` (resp. `K[y]`, twisted by `x²`);
* **`zd_trDual0_mem_iff`**, **`zd_trDual1_mem_iff`**: for a nonzero fractional ideal `I` of `B` and `z ≠ 0`,
  `z ∈ Iᵛ ↔ ∀ v, count_v(Bᵛ) − count_v(I) ≤ ord_v z` (`dual_eq_mul_inv`: `Iᵛ = Bᵛ·I⁻¹`), resp. with
  `count_v(Bᵛ) − count_v(x²)` (the `x⁻²` twist of chart 1).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial IsDedekindDomain FractionalIdeal Submodule
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

section Closed
variable {B F : Type*} [CommRing B] [Field F] [Algebra B F]

/-- `B = ⋂_q O_q` with integrally closed `O_q ⊆ F` ⇒ every element of `F` integral over `B` lies in `B`. -/
theorem zd_isIntegrallyClosed_of_iInf [IsFractionRing B F] {Q : Type*} (O : Q → Subring F)
    (hO : ∀ q (z : F), IsIntegral (O q) z → z ∈ O q)
    (hB : ∀ z : F, z ∈ (algebraMap B F).range ↔ ∀ q, z ∈ O q) : IsIntegrallyClosed B := by
  refine (isIntegrallyClosed_iff F).mpr fun {z} hz => (hB z).mpr fun q => hO q z ?_
  have hsub : ∀ b : B, algebraMap B F b ∈ O q := fun b => (hB _).mp ⟨b, rfl⟩ q
  exact IsIntegral.map_of_comp_eq ((algebraMap B F).codRestrict (O q) hsub) (RingHom.id F)
    (RingHom.ext fun _ => rfl) hz

variable (R : Type*) [CommRing R] [Algebra R B] [Algebra R F] [IsScalarTower R B F]

/-- **The chart ring is the integral closure of `R` in `F`.** -/
theorem zd_isIntegralClosure [IsDomain B] [IsFractionRing B F] [IsIntegrallyClosed B] [Module.Finite R B] :
    IsIntegralClosure B R F :=
  IsIntegralClosure.of_isIntegrallyClosed B R F

variable (E : Type*) [IsDedekindDomain R] [Field E] [Algebra R E] [IsFractionRing R E]
  [Algebra E F] [IsScalarTower R E F] [FiniteDimensional E F] [Algebra.IsSeparable E F]

include E in
/-- **The chart ring is a Dedekind domain.** -/
theorem zd_isDedekindDomain [IsDomain B] [IsFractionRing B F] [IsIntegrallyClosed B] [Module.Finite R B] :
    IsDedekindDomain B :=
  haveI := zd_isIntegralClosure (B := B) (F := F) R
  IsIntegralClosure.isDedekindDomain R E F B

end Closed

section Dual
universe u
variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] [FiniteDimensional E F] [Algebra.IsSeparable E F] (x : Eˣ)
  [Algebra k[X] E] [Algebra k[X] F] [IsScalarTower k[X] E F]
  {B : Type*} [CommRing B] [Algebra k[X] B] [Algebra B F] [IsScalarTower k[X] B F]

/-- `zdTrDual0` is Mathlib's trace dual over `k[x]` (`k[X]` acting on `E` through `x`). -/
theorem zd_trDual0_coe (hφ : ∀ p, algebraMap k[X] E p = zdφ0 k x p) (M : Submodule k F)
    (I : Submodule B F) (hMI : (M : Set F) = I) :
    (zdTrDual0 x M : Set F) = (traceDual k[X] E I : Set F) := by
  ext z
  change (∀ m ∈ M, _) ↔ z ∈ traceDual k[X] E I
  rw [mem_traceDual]
  have hm : ∀ m, m ∈ M ↔ m ∈ I := fun m => by rw [← SetLike.mem_coe, hMI, SetLike.mem_coe]
  refine forall_congr' fun m => imp_congr (hm m) ?_
  rw [Algebra.traceForm_apply]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (hφ p).trans hp⟩
  · rintro ⟨p, hp⟩; exact ⟨p, (hφ p).symm.trans hp⟩

/-- `zdTrDual1` is `x⁻²·(trace dual over k[y])` (`k[X]` acting on `E` through `y = x⁻¹`). -/
theorem zd_trDual1_mem (hφ : ∀ p, algebraMap k[X] E p = zdφ1 k x p) (M : Submodule k F)
    (I : Submodule B F) (hMI : (M : Set F) = I) (z : F) :
    z ∈ zdTrDual1 x M ↔ algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E) * z ∈ traceDual k[X] E I := by
  change (∀ m ∈ M, _) ↔ _
  rw [mem_traceDual]
  have hm : ∀ m, m ∈ M ↔ m ∈ I := fun m => by rw [← SetLike.mem_coe, hMI, SetLike.mem_coe]
  refine forall_congr' fun m => imp_congr (hm m) ?_
  rw [Algebra.traceForm_apply, ← Algebra.smul_def]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (hφ p).trans hp⟩
  · rintro ⟨p, hp⟩; exact ⟨p, (hφ p).symm.trans hp⟩

variable [IsFractionRing k[X] E] [IsDedekindDomain B] [IsFractionRing B F] [IsIntegralClosure B k[X] F]

/-- The trace dual of a nonzero fractional ideal as a fractional ideal: `Iᵛ = Bᵛ·I⁻¹`. -/
theorem zd_traceDual_coe_eq {I : FractionalIdeal B⁰ F} (hI : I ≠ 0) :
    traceDual k[X] E (I : Submodule B F) = ((dual k[X] E 1 * I⁻¹ : FractionalIdeal B⁰ F) : Submodule B F) := by
  rw [← dual_eq_mul_inv, coe_dual _ _ hI]

/-- Membership in `Iᵛ` by orders. -/
theorem zd_traceDual_mem_iff {I : FractionalIdeal B⁰ F} (hI : I ≠ 0) {z : F} (hz : z ≠ 0) :
    z ∈ traceDual k[X] E (I : Submodule B F) ↔
      ∀ v : HeightOneSpectrum B, count F v (dual k[X] E 1) - count F v I ≤ zdOrd v z := by
  have hd : (dual k[X] E (1 : FractionalIdeal B⁰ F)) ≠ 0 := dual_ne_zero _ _ one_ne_zero
  rw [zd_traceDual_coe_eq hI, mem_coe, zd_mem_iff_count (mul_ne_zero hd (inv_ne_zero hI)) hz]
  simp only [count_mul F _ hd (inv_ne_zero hI), count_inv, sub_eq_add_neg]

/-- **Chart 0: `z ∈ Iᵛ ↔ ord_v z ≥ count_v(Bᵛ) − count_v(I)` for all `v`.** -/
theorem zd_trDual0_mem_iff (hφ : ∀ p, algebraMap k[X] E p = zdφ0 k x p) (M : Submodule k F)
    {I : FractionalIdeal B⁰ F} (hI : I ≠ 0) (hMI : (M : Set F) = (I : Submodule B F)) {z : F} (hz : z ≠ 0) :
    z ∈ zdTrDual0 x M ↔
      ∀ v : HeightOneSpectrum B, count F v (dual k[X] E 1) - count F v I ≤ zdOrd v z := by
  rw [← SetLike.mem_coe, zd_trDual0_coe x hφ M _ hMI, SetLike.mem_coe, zd_traceDual_mem_iff hI hz]

/-- **Chart 1: `z ∈ x⁻²Iᵛ ↔ ord_v z ≥ count_v(Bᵛ) − count_v(x²) − count_v(I)` for all `v`.** -/
theorem zd_trDual1_mem_iff (hφ : ∀ p, algebraMap k[X] E p = zdφ1 k x p) (M : Submodule k F)
    {I : FractionalIdeal B⁰ F} (hI : I ≠ 0) (hMI : (M : Set F) = (I : Submodule B F)) {z : F} (hz : z ≠ 0) :
    z ∈ zdTrDual1 x M ↔
      ∀ v : HeightOneSpectrum B, count F v (dual k[X] E 1) -
        zdOrd v (algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E)) - count F v I ≤ zdOrd v z := by
  have hx2 : algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  rw [zd_trDual1_mem x hφ M _ hMI, zd_traceDual_mem_iff hI (mul_ne_zero hx2 hz)]
  refine forall_congr' fun v => ?_
  rw [zdOrd, ← spanSingleton_mul_spanSingleton,
    count_mul F v (spanSingleton_ne_zero_iff.mpr hx2) (spanSingleton_ne_zero_iff.mpr hz)]
  constructor <;> intro h <;> linarith

end Dual

end ArithCoh.Deligne.FRR
