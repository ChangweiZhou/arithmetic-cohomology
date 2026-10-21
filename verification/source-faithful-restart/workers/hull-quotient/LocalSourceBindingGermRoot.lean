import LocalSourceBindingOddGerm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Ring.GeomSum

/-!
# The marked root of the actual normalized theta germ

Hensel's theorem constructs the root of a unit germ with its prescribed
constant coefficient. Characteristic zero makes that root UNIQUE. Applied
to the actual reciprocal normalized odd-theta germ, the checked analytic
equation supplies the original `z^(j²)` marking, rather than an assumed
Kummer value or a replacement theta function.

This is a construction on the completed local ring. It does not identify
its Galois group with the original tempered source, or assert that the
global EtTh root torsor restricts to this branch.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.LocalSourceBindingGermRoot

open PowerSeries KummerTheory TateCurvesTheta
open LocalSourceBindingOddGerm

section General

variable {k : Type*} [Field k] [CharZero k]

/-- The local root exists on the ACTUAL power series ring. Its value is
prescribed before applying Hensel; no root-of-unit premise is used. -/
theorem exists_root_with_constant (g : k⟦X⟧) (n : ℕ) (hn : 0 < n)
    (a : k) (ha : a ≠ 0) (hpow : a^n = constantCoeff g) :
    ∃ r : k⟦X⟧, r^n = g ∧ constantCoeff r = a := by
  let f : Polynomial (k⟦X⟧) := Polynomial.X^n - Polynomial.C g
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C g hn.ne'
  have heval : f.eval (PowerSeries.C a) ∈
      Ideal.span ({PowerSeries.X} : Set k⟦X⟧) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hpow]
  have hderiv : IsUnit (f.derivative.eval (PowerSeries.C a)) := by
    apply isUnit_iff_constantCoeff.mpr
    have hc : constantCoeff (f.derivative.eval (PowerSeries.C a)) =
        (n : k) * a^(n-1) := by
      simp [f, Polynomial.derivative_X_pow]
    rw [hc]
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha)).isUnit
  obtain ⟨r, hr, hra⟩ := HenselianRing.is_henselian
    (I := Ideal.span ({PowerSeries.X} : Set k⟦X⟧)) f hf (PowerSeries.C a) heval
    (hderiv.map (Ideal.Quotient.mk _))
  refine ⟨r, ?_, ?_⟩
  · have h : r^n - g = 0 := by simpa [f, Polynomial.IsRoot] using hr
    exact sub_eq_zero.mp h
  · have hc := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hra)
    have h : constantCoeff r - a = 0 := by simpa using hc
    exact sub_eq_zero.mp h

/-- The prescribed residue removes ALL root-of-unity ambiguity in this
local ring. The argument is ordinary characteristic-zero algebra. -/
theorem root_unique_with_constant (n : ℕ) (hn : 0 < n) (a : k) (ha : a ≠ 0)
    (r s : k⟦X⟧) (hpow : r^n = s^n)
    (hr : constantCoeff r = a) (hs : constantCoeff s = a) : r = s := by
  let S : k⟦X⟧ := ∑ i ∈ Finset.range n, r^i * s^(n-1-i)
  have hc : constantCoeff S = (n : k) * a^(n-1) := by
    change constantCoeff (∑ i ∈ Finset.range n, r^i * s^(n-1-i)) = _
    rw [map_sum]
    calc
      ∑ i ∈ Finset.range n, constantCoeff (r^i * s^(n-1-i)) =
          ∑ _i ∈ Finset.range n, a^(n-1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_mul, map_pow, map_pow, hr, hs, ← pow_add]
        congr 1
        have hi' := Finset.mem_range.mp hi
        omega
      _ = (n : k) * a^(n-1) := by simp [nsmul_eq_mul]
  have hS : S ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    rw [hc, map_zero] at h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha)) h
  have hm : S * (r-s) = 0 := by
    change (∑ i ∈ Finset.range n, r^i * s^(n-1-i)) * (r-s) = 0
    rw [geom_sum₂_mul, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hS)

theorem exists_unit_root_with_constant (g : (k⟦X⟧)ˣ) (n : ℕ) (hn : 0 < n)
    (a : kˣ) (hpow : a^n = Units.map constantCoeff.toMonoidHom g) :
    ∃ r : (k⟦X⟧)ˣ, r^n = g ∧ Units.map constantCoeff.toMonoidHom r = a := by
  have hp : (a : k)^n = constantCoeff (g : k⟦X⟧) :=
    congrArg (fun b : kˣ => (b : k)) hpow
  obtain ⟨r, hr, hc⟩ := exists_root_with_constant (g : k⟦X⟧) n hn (a : k) a.ne_zero hp
  have hu : IsUnit r := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact a.isUnit)
  refine ⟨hu.unit, ?_, ?_⟩
  · apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using hr
  · apply Units.ext
    change constantCoeff (hu.unit : k⟦X⟧) = (a : k)
    rw [IsUnit.unit_spec, hc]

/-- The root is selected by an existence PROOF with a unique prescribed
mark, not by an independent root choice at each Kummer level. -/
def markedRoot (g : (k⟦X⟧)ˣ) (n : ℕ) (hn : 0 < n)
    (a : kˣ) (hpow : a^n = Units.map constantCoeff.toMonoidHom g) : (k⟦X⟧)ˣ :=
  (exists_unit_root_with_constant g n hn a hpow).choose

theorem markedRoot_pow (g : (k⟦X⟧)ˣ) (n : ℕ) (hn : 0 < n)
    (a : kˣ) (hpow : a^n = Units.map constantCoeff.toMonoidHom g) :
    markedRoot g n hn a hpow ^ n = g :=
  (exists_unit_root_with_constant g n hn a hpow).choose_spec.1

theorem markedRoot_constant (g : (k⟦X⟧)ˣ) (n : ℕ) (hn : 0 < n)
    (a : kˣ) (hpow : a^n = Units.map constantCoeff.toMonoidHom g) :
    Units.map constantCoeff.toMonoidHom (markedRoot g n hn a hpow) = a :=
  (exists_unit_root_with_constant g n hn a hpow).choose_spec.2

end General

section Native

open NumberField Iut.Anabelian ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hb in
/-- The residue-root equation is PROVED from the original theta series,
not inserted as an input to the local branch construction. -/
theorem native_residue_root_equation (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    (z.val^(j^2))^D.ℓ = Units.map constantCoeff.toMonoidHom
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)⁻¹ := by
  apply Units.ext
  simp only [map_inv, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  change (((z.val : K h27 D w)^(j^2))^D.ℓ) =
    ((Units.map (pointEval : (K h27 D w)⟦X⟧ →ₐ[K h27 D w] K h27 D w).toMonoidHom
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j) : K h27 D w))⁻¹
  rw [nativeRelativeOddGerm_value]
  exact normalized_inverse_ell_equation h27 D htwo w hw hb z tau htau j

include hb in
/-- The marked reciprocal ell-root germ on the ORIGINAL native local ring,
with original root and Gaussian label retained. -/
def nativeRootGerm (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : ((K h27 D w)⟦X⟧)ˣ :=
  markedRoot (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)⁻¹
    D.ℓ D.prime.ℓ_prime.pos (z.val^(j^2))
    (native_residue_root_equation h27 D htwo w hw hb z tau htau j)

include hb in
theorem nativeRootGerm_pow (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    nativeRootGerm h27 D htwo w hw hb z tau htau j ^ D.ℓ =
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)⁻¹ :=
  markedRoot_pow _ _ _ _ _

include hb in
theorem nativeRootGerm_value (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    Units.map constantCoeff.toMonoidHom (nativeRootGerm h27 D htwo w hw hb z tau htau j) =
      z.val^(j^2) := markedRoot_constant _ _ _ _ _

include hb in
/-- ALL finite Kummer levels of the SAME marked root germ specialize to
the SAME original Gaussian unit. No levelwise value is assumed. -/
theorem nativeRootGerm_kummerValue (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j N : ℕ)
    (Ω : Type*) [Field Ω] [Algebra (K h27 D w) Ω]
    [Algebra.IsIntegral (K h27 D w) Ω] [HasKummerRoots N (K h27 D w) Ω] :
    kummerValue N (K h27 D w) Ω pointEval (nativeRootGerm h27 D htwo w hw hb z tau htau j) =
      kummer N (K h27 D w) Ω (z.val^(j^2)) := by
  rw [kummerValue_apply]
  congr 1
  exact nativeRootGerm_value h27 D htwo w hw hb z tau htau j

end Native

end Iut.SourceFaithful.LocalSourceBindingGermRoot

#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.exists_root_with_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.root_unique_with_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.exists_unit_root_with_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.markedRoot
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.markedRoot_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.markedRoot_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.native_residue_root_equation
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.nativeRootGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.nativeRootGerm_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.nativeRootGerm_value
#print axioms Iut.SourceFaithful.LocalSourceBindingGermRoot.nativeRootGerm_kummerValue
