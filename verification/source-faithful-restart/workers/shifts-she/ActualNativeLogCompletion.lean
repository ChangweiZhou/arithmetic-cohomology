import ActualTautologicalLogFrobenioid
import ActualLocalFieldRealization
import Iut.Concrete.LocalConstruct.LogShell

/-!
# Native analytic log and the actual selected completion

The sole analytic upstream input is NativeLogarithm. This file identifies
its principal-unit series with the already checked series on the ORIGINAL
number-field completion, along the actual completionEmbedding. The native
completion norm and the closure spectral norm are not identified: continuity
is derived from the finite-dimensional Qp-linear embedding instead.

No all-log synchronization or bounded-family membership is assumed/proved.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Iut.SourceFaithful.ActualNativeLogCompletion

open NumberField Iut.LocalConstruct Filter Topology
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualLocalFieldRealization

universe u
variable {F : Type u} [Field F] [NumberField F]
variable (prime : Nat.Primes) (w : FinitePlace F)
variable [hw : Fact (residueChar w = prime)]

/- Scope the valuation-induced norm ONLY to the source completion. Opening
the Valued scope globally would replace the closure's native spectral norm. -/
local instance : NormedField (completionAt F w) :=
  Valued.toNormedField (completionAt F w) (WithZero (Multiplicative ℤ))
noncomputable local instance : Algebra ℚ_[prime] (completionAt F w) := padicAlgebra hw.out
local instance : Module.Finite ℚ_[prime] (completionAt F w) := finite_padicAlgebra hw.out
local instance : ContinuousSMul ℚ_[prime] (completionAt F w) :=
  continuousSMul_of_algebraMap ℚ_[prime] _ (continuous_padicEmb hw.out)

/-- Continuity follows from the genuine finite-dimensional scalar action. -/
theorem completionEmbedding_continuous : Continuous (completionEmbedding prime w) :=
  (completionEmbedding prime w).toLinearMap.continuous_of_finiteDimensional

/-- Principal units are preserved despite the different norm normalization. -/
theorem embedding_principal {a : completionAt F w} (ha : ‖a - 1‖ < 1) :
    ‖completionEmbedding prime w a - 1‖ < 1 := by
  rw [Iut.norm_lt_one_iff_tendsto_pow] at ha ⊢
  have h := ((completionEmbedding_continuous prime w).tendsto 0).comp ha
  rw [map_zero] at h
  exact h.congr (fun n => by simp only [Function.comp_apply, map_pow, map_sub, map_one])

/-- The actual embedded principal unit, with its proved norm-one property. -/
def completionPrincipalUnit (a : completionAt F w) (ha : ‖a - 1‖ < 1) : UnitsBar prime :=
  ⟨Units.mk0 (completionEmbedding prime w a)
    (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero] using
      (completionEmbedding prime w).injective.ne (PadicLogVolume.ne_zero_of_norm_sub_one_lt ha)), by
    change ‖completionEmbedding prime w a‖ = 1
    have h := embedding_principal prime w ha
    have he := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := completionEmbedding prime w a - 1) (y := 1) (by rw [norm_one]; exact h.ne)
    rw [sub_add_cancel, norm_one, max_eq_right h.le] at he
    exact he⟩

@[simp] theorem completionPrincipalUnit_val (a : completionAt F w) (ha : ‖a - 1‖ < 1) :
    (((completionPrincipalUnit prime w a ha : UnitsBar prime) : (PadicAlgCl prime)ˣ) :
      PadicAlgCl prime) = completionEmbedding prime w a := rfl

/-- Exact series compatibility, by continuous transport and uniqueness of sums.
This identifies the native analytic input with the real completion formula;
it does not assert equality of whole source hulls or all-unit lattices. -/
theorem nativeLog_completion (L : NativeLogarithm prime)
    (a : completionAt F w) (ha : ‖a - 1‖ < 1) :
    L.log (Additive.ofMul (quotientMap prime (completionPrincipalUnit prime w a ha))) =
      completionEmbedding prime w (PadicLogVolume.padicLog a) := by
  have hs0 := (PadicLogVolume.hasSum_padicLog prime.property
    (norm_natCast_lt_one_completion hw.out) ha).map
      (completionEmbedding prime w).toRingHom (completionEmbedding_continuous prime w)
  have hs : HasSum ((completionEmbedding prime w) ∘ PadicLogVolume.logTerm a)
      (completionEmbedding prime w (PadicLogVolume.padicLog a)) := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hs0
  have ht : ((completionEmbedding prime w) ∘ PadicLogVolume.logTerm a) =
      nativeLogTerm prime (completionPrincipalUnit prime w a ha) := by
    funext n
    simp only [Function.comp_apply, PadicLogVolume.logTerm, nativeLogTerm,
      completionPrincipalUnit_val, map_div₀, map_mul, map_pow, map_neg, map_one,
      map_sub, map_add, map_natCast]
  rw [ht] at hs
  have hp : ‖(((completionPrincipalUnit prime w a ha : UnitsBar prime) :
      (PadicAlgCl prime)ˣ) : PadicAlgCl prime) - 1‖ < 1 := by
    rw [completionPrincipalUnit_val]
    exact embedding_principal prime w ha
  have hn := L.principal_series (completionPrincipalUnit prime w a ha) hp
  exact hn.unique hs

end Iut.SourceFaithful.ActualNativeLogCompletion
