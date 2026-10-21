import ActualTautologicalLogFrobenioid
import LocalSourceAssemblyNativeLogKernel

/-!
# The actual native logarithm: algebraic-closure unit quotient

Use Lana's PROVED finite-stage analytic logOmega on the SAME PadicAlgCl,
with its SAME spectral norm. Algebraic closedness supplies roots, so rational
span surjectivity is strengthened to surjectivity on units themselves. No
tensor carrier replaces the original UnitsModTorsion. The resulting actual
quotient log is Galois equivariant. NativeLogarithm's finite-stage continuity
and principal-series fields still require their exact analytic verification;
this draft does not declare that record inhabited. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic

open PadicField LocalSourceAssemblyNativeLogOmega LocalSourceAssemblyNativeLogKernel
open ActualGaloisUnits ActualTautologicalLogFrobenioid

variable (p : ℕ) [Fact p.Prime]

/-- Identity on the ORIGINAL algebraic-closure units: Lana's nrm is exactly
the existing spectral norm, not a substitute norm or closure. -/
def unitEquiv : UnitsBar p ≃* unitsΩ p (PadicAlgCl p) where
  toFun u := ⟨u.val, by
    change nrm p (PadicAlgCl p) (u.val : PadicAlgCl p) = 1
    have hu := u.property
    change ‖(u.val : PadicAlgCl p)‖ = 1 at hu
    simpa only [nrm_apply, PadicAlgCl.spectralNorm_eq] using hu⟩
  invFun u := ⟨u.val, by
    change ‖(u.val : PadicAlgCl p)‖ = 1
    have hu := u.property
    change nrm p (PadicAlgCl p) (u.val : PadicAlgCl p) = 1 at hu
    simpa only [nrm_apply, PadicAlgCl.spectralNorm_eq] using hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The actual analytic unit logarithm before the actual OWN torsion quotient. -/
def rawLogHom : UnitsBar p →* Multiplicative (PadicAlgCl p) :=
  (logΩHom p (PadicAlgCl p)).comp (unitEquiv p).toMonoidHom

theorem rawLogHom_ker : (rawLogHom p).ker = CommGroup.torsion (UnitsBar p) := by
  ext u
  change logΩ p (unitEquiv p u) = 0 ↔ IsOfFinOrder u
  rw [logΩ_eq_zero_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    apply (unitEquiv p).injective
    simpa only [map_pow, map_one] using h
  · intro h
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact ⟨n, hn.ne', by simpa only [map_pow, map_one] using congrArg (unitEquiv p) h⟩

/-- Algebraic closedness upgrades rational-span surjectivity to a genuine
unit logarithm surjectivity, keeping the ORIGINAL field and unit carrier. -/
theorem logOmega_surjective :
    Function.Surjective (fun u : unitsΩ p (PadicAlgCl p) => logΩ p u) := by
  intro y
  obtain ⟨s, hs, u, hu⟩ := exists_logΩ_eq (p := p) y
  have hn : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((u.val : (PadicAlgCl p)ˣ) :
    PadicAlgCl p) hn
  have hz0 : z ≠ 0 := by
    intro h
    apply u.val.ne_zero
    rw [h, zero_pow hn.ne'] at hz
    exact hz.symm
  have hnorm : nrm p (PadicAlgCl p) z = 1 := by
    apply (pow_eq_one_iff_of_nonneg (nrm_nonneg _) hn.ne').mp
    rw [← map_pow, hz]
    exact u.property
  let v : unitsΩ p (PadicAlgCl p) := ⟨Units.mk0 z hz0, hnorm⟩
  have hv : v ^ s.natAbs = u := by
    apply Subtype.ext
    apply Units.ext
    exact hz
  have he : (s.natAbs : PadicAlgCl p) * logΩ p v = (s : PadicAlgCl p) * y := by
    rw [← logΩ_pow, hv]
    exact hu.symm
  have hzlog : logΩ p (v ^ s.sign) = (s.sign : PadicAlgCl p) * logΩ p v := by
    have h := (logΩHom p (PadicAlgCl p)).map_zpow v s.sign
    have h' := congrArg Multiplicative.toAdd h
    change logΩ p (v ^ s.sign) = s.sign • logΩ p v at h'
    simpa only [zsmul_eq_mul] using h'
  refine ⟨v ^ s.sign, ?_⟩
  apply mul_left_cancel₀ (show (s.natAbs : PadicAlgCl p) ≠ 0 from
    Nat.cast_ne_zero.mpr hn.ne')
  change (s.natAbs : PadicAlgCl p) * logΩ p (v ^ s.sign) =
    (s.natAbs : PadicAlgCl p) * y
  rw [hzlog]
  calc (s.natAbs : PadicAlgCl p) * ((s.sign : PadicAlgCl p) * logΩ p v) =
      (s.sign : PadicAlgCl p) * ((s.natAbs : PadicAlgCl p) * logΩ p v) := by ring
    _ = (s.sign : PadicAlgCl p) * ((s : PadicAlgCl p) * y) := by rw [he]
    _ = (s.natAbs : PadicAlgCl p) * y := by
      rw [← mul_assoc]
      congr 1
      have hc := congrArg (fun t : ℤ => (t : PadicAlgCl p))
        (Int.sign_mul_self_eq_natAbs s)
      simpa only [Int.cast_mul, Int.cast_natCast] using hc

theorem rawLogHom_surjective : Function.Surjective (rawLogHom p) := by
  intro y
  obtain ⟨u, hu⟩ := logOmega_surjective p y.toAdd
  change logΩ p u = y.toAdd at hu
  refine ⟨(unitEquiv p).symm u, ?_⟩
  change Multiplicative.ofAdd (logΩ p ((unitEquiv p) ((unitEquiv p).symm u))) = y
  rw [(unitEquiv p).apply_symm_apply, hu]
  rfl

/-- The genuine logarithm on the SAME original quotient, with no rational
tensor replacement and no analytic-log isomorphism as an input. -/
def analyticLog : Additive (UnitsModTorsion p) ≃+ PadicAlgCl p :=
  ((QuotientGroup.quotientMulEquivOfEq (rawLogHom_ker p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (rawLogHom p)
      (rawLogHom_surjective p))).toAdditive

@[simp] theorem analyticLog_mk (u : UnitsBar p) :
    analyticLog p (Additive.ofMul (quotientMap p u)) = logΩ p (unitEquiv p u) := rfl

theorem analyticLog_galois (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : ActualGaloisUnits.GK p K) (x : UnitsModTorsion p) :
    analyticLog p (Additive.ofMul (σ • x)) = σ (analyticLog p (Additive.ofMul x)) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change analyticLog p (Additive.ofMul (σ • quotientMap p u)) =
      σ (analyticLog p (Additive.ofMul (quotientMap p u)))
    rw [← quotientMap_equivariant, analyticLog_mk, analyticLog_mk]
    have he : unitEquiv p (σ • u) =
        unitsΩMap (σ.restrictScalars ℚ_[p]).toAlgHom (unitEquiv p u) := by
      apply Subtype.ext
      apply Units.ext
      rfl
    rw [he, logΩ_unitsΩMap]
    rfl

end Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic.unitEquiv
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic.logOmega_surjective
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic.analyticLog
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAlgebraic.analyticLog_galois
