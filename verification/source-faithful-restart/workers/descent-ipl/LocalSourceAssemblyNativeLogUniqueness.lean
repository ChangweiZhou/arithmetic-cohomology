import LocalSourceAssemblyNativeLogAnalysis

/-!
# The original analytic series determines the native logarithm uniquely

Every actual closure unit lies in one finite generated field. Its nonzero
residue-cardinality power is principal, where the original power series pins
any NativeLogarithm to the same sum. Additive cancellation then determines
its value on the original unit quotient. This compares genuine analytic log
inputs only: it does not make a categorical post-map additive. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness

open PadicField IntermediateField
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open LocalSourceAssemblyNativeLogFinite LocalSourceAssemblyNativeLogOmega
open LocalSourceAssemblyNativeLogOmega.PadicSub
open LocalSourceAssemblyNativeLogAlgebraic LocalSourceAssemblyNativeLogAnalysis
open scoped Valued WithZero

variable (p : ℕ) [Fact p.Prime]

local instance finiteNormedField (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : NormedField F := Valued.toNormedField F ℤᵐ⁰

/-- The series on principal units determines the SAME raw-unit value,
including units outside the principal ball. -/
theorem rawValue_eq (L₁ L₂ : NativeLogarithm p) (u : UnitsBar p) :
    L₁.log (Additive.ofMul (quotientMap p u)) =
      L₂.log (Additive.ofMul (quotientMap p u)) := by
  let F := ℚ_[p]⟮(u.val : PadicAlgCl p)⟯
  let v := finUnit F (unitEquiv p u) (mem_adjoin_simple_self _ _)
  let N := q p F - 1
  have hN : N ≠ 0 := by have := one_lt_q p F; dsimp [N]; omega
  have hmap : F.val (((v.val : F) ^ N) - 1) =
      (u.val : PadicAlgCl p) ^ N - 1 := by
    rw [map_sub, map_pow, map_one]
    rfl
  have hnorm := finite_norm_eq p F (((v.val : F) ^ N) - 1)
  change ‖(v.val : F) ^ N - 1‖ = ‖F.val ((v.val : F) ^ N - 1)‖ at hnorm
  rw [hmap] at hnorm
  have hprincipal : ‖(((u ^ N).val : PadicAlgCl p)) - 1‖ < 1 := by
    change ‖(u.val : PadicAlgCl p) ^ N - 1‖ < 1
    rw [← hnorm]
    exact pow_q_sub_one_principal hball_auto v
  have hpow (L : NativeLogarithm p) :
      L.log (Additive.ofMul (quotientMap p (u ^ N))) =
        N • L.log (Additive.ofMul (quotientMap p u)) := by
    rw [map_pow]
    change L.log (N • Additive.ofMul (quotientMap p u)) = _
    exact map_nsmul L.log _ _
  have h := (L₁.principal_series (u ^ N) hprincipal).unique
    (L₂.principal_series (u ^ N) hprincipal)
  rw [hpow, hpow] at h
  exact IsAddTorsionFree.nsmul_right_injective hN h

/-- Two genuine native analytic logarithms agree on the ORIGINAL own-torsion
quotient, not merely after a rational tensor or on selected field copies. -/
theorem log_eq (L₁ L₂ : NativeLogarithm p) : L₁.log = L₂.log := by
  apply AddEquiv.ext
  intro x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  have hx : Additive.ofMul (quotientMap p u) = x :=
    congrArg Additive.ofMul hu
  rw [← hx]
  exact rawValue_eq p L₁ L₂ u

/-- The analytic-input record has no residual per-vertex logarithm choice. -/
theorem nativeLogarithm_eq (L₁ L₂ : NativeLogarithm p) : L₁ = L₂ := by
  have h := log_eq p L₁ L₂
  cases L₁
  cases L₂
  cases h
  rfl

/-- Any supplied exact upstream analytic log is the constructed log. -/
theorem eq_constructed (L : NativeLogarithm p) : L = nativeLogarithm p :=
  nativeLogarithm_eq p L (nativeLogarithm p)

end Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness.rawValue_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness.log_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness.nativeLogarithm_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogUniqueness.eq_constructed
