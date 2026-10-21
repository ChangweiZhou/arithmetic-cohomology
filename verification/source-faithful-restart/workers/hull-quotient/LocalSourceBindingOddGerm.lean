import Iut.EtaleTheta.KummerClass
import ActualOriginalThetaQEvaluationIntegral
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The actual odd-theta germ in the doubled coordinate

The already proved theta germ has coordinate `-U²(1+X)` and value
`U⁻¹ * Θ̈(U)`. On the doubled cover the actual coordinate is `U(1+X)`;
its square therefore uses the substitution `(1+X)²-1`. The additional
factor is the whole series `U(1+X)`, not just its constant term.

This constructs that literal pullback germ and proves its ordinary Kummer
specialization, including the actual native Gaussian points and common
zero point. The field receiving the germ is explicit. It is not relabeled
as the original `Genuine.QFieldX`, and no homomorphism out of the original
tempered group or canonical eta identification is assumed or constructed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.LocalSourceBindingOddGerm

open PowerSeries TateCurvesTheta
open KummerTheory IsLocalRing Iut.EtaleTheta

variable {k : Type*} [NormedField k]

/-- The actual square-coordinate change on the original doubled germ. -/
def squareCoordinate : k⟦X⟧ := (1 + X)^2 - 1

@[simp]
theorem squareCoordinate_constant : constantCoeff (squareCoordinate (k := k)) = 0 := by
  simp [squareCoordinate]

/-- A substitution through the same closed point preserves its value. -/
theorem constantCoeff_subst_point (f g : k⟦X⟧) (hg : constantCoeff g = 0) :
    constantCoeff (PowerSeries.subst g f) = constantCoeff f := by
  have hz : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have h := PowerSeries.constantCoeff_subst_eq_zero hg (f - C (constantCoeff f)) hz
  change constantCoeff (PowerSeries.subst g (f - C (constantCoeff f))) = 0 at h
  rw [PowerSeries.subst_sub (HasSubst.of_constantCoeff_zero' hg),
    PowerSeries.subst_C] at h
  rw [map_sub] at h
  change constantCoeff (PowerSeries.subst g f) - constantCoeff f = 0 at h
  exact sub_eq_zero.mp h

/-- The genuine odd germ, retaining BOTH the squared argument and geometric
`U(1+X)` factor. The theta series and Tate parameter are unchanged. -/
def oddGerm (t : TateParameter k) (U : kˣ) : k⟦X⟧ :=
  C (U : k) * (1 + X) *
    PowerSeries.subst squareCoordinate (t.thetaGerm (-(U^2)))

@[simp]
theorem oddGerm_constant (t : TateParameter k) (U : kˣ) :
    constantCoeff (oddGerm t U) = etaleTheta t U := by
  simp only [oddGerm, map_mul, constantCoeff_C, map_add, map_one, constantCoeff_X,
    add_zero, mul_one]
  rw [constantCoeff_subst_point _ _ squareCoordinate_constant,
    TateParameter.constantCoeff_thetaGerm, etaleTheta_def]

/-- Off the original theta divisor the actual doubled germ is a unit. -/
theorem oddGerm_isUnit (t : TateParameter k) (U : kˣ)
    (hU : etaleTheta t U ≠ 0) : IsUnit (oddGerm t U) :=
  isUnit_iff_constantCoeff.mpr (by rw [oddGerm_constant]; exact hU.isUnit)

def oddGermUnit (t : TateParameter k) (U : kˣ)
    (hU : etaleTheta t U ≠ 0) : (k⟦X⟧)ˣ := (oddGerm_isUnit t U hU).unit

@[simp]
theorem coe_oddGermUnit (t : TateParameter k) (U : kˣ)
    (hU : etaleTheta t U ≠ 0) :
    (oddGermUnit t U hU : k⟦X⟧) = oddGerm t U := IsUnit.unit_spec _

/-- Unlike the undoubled germ, the corrected germ specializes to the RAW
odd theta value, with no missing `U` factor. This holds for every level. -/
theorem kummerValue_oddGerm (t : TateParameter k) (n : ℕ) (Ω : Type*)
    [Field Ω] [Algebra k Ω] [Algebra.IsIntegral k Ω] [HasKummerRoots n k Ω]
    (U : kˣ) (hU : etaleTheta t U ≠ 0) :
    kummerValue n k Ω pointEval (oddGermUnit t U hU) =
      kummer n k Ω (etaleThetaUnit t U hU) := by
  rw [kummerValue_apply]
  congr 1
  ext
  simp

/-- Normalize by the SAME theta series' value at `V`, embedded as a
CONSTANT unit. A quotient by the varying germ at `V` would change the
geometric class and is deliberately not the normalization used here. -/
def relativeOddGermUnit (t : TateParameter k) (U V : kˣ)
    (hU : etaleTheta t U ≠ 0) (hV : etaleTheta t V ≠ 0) : (k⟦X⟧)ˣ :=
  oddGermUnit t U hU /
    Units.map (C : k →+* k⟦X⟧).toMonoidHom (etaleThetaUnit t V hV)

theorem kummerValue_relativeOddGerm (t : TateParameter k) (n : ℕ) (Ω : Type*)
    [Field Ω] [Algebra k Ω] [Algebra.IsIntegral k Ω] [HasKummerRoots n k Ω]
    (U V : kˣ) (hU : etaleTheta t U ≠ 0) (hV : etaleTheta t V ≠ 0) :
    kummerValue n k Ω pointEval (relativeOddGermUnit t U V hU hV) =
      kummer n k Ω (etaleThetaUnit t U hU / etaleThetaUnit t V hV) := by
  rw [kummerValue_apply]
  congr 1
  ext
  simp [relativeOddGermUnit]

section Decomposition

variable (F : Type*) {Ω : Type*} [Field F] [Field Ω]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  [Algebra k⟦X⟧ F]
variable (hCF : ∀ c : k, algebraMap k⟦X⟧ F (C c) = algebraMap k F c)
variable (A : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ A)
  [Algebra k (ResidueField A)]
  (hkres : ∀ c : k, residue A ⟨algebraMap k Ω c, hk c⟩ =
    algebraMap k (ResidueField A) c)
  (hA : ∀ r : k⟦X⟧, algebraMap F Ω (algebraMap k⟦X⟧ F r) ∈ A)
  (hX : residue A ⟨_, hA X⟩ = 0)
variable (n : ℕ) (hn : n ≠ 0) [Algebra.IsIntegral F Ω]
  [Algebra.IsIntegral k (ResidueField A)]
  [HasKummerRoots n F Ω] [HasKummerRoots n k (ResidueField A)]

include hCF hX in
/-- Genuine specialization on the decomposition group of the completed
doubled-coordinate germ. The monodromy map goes INTO the germ Galois
group; this statement supplies no map from the original source `H`. -/
theorem decomposition_kummer_oddGerm (t : TateParameter k) (U : kˣ)
    (hU : etaleTheta t U ≠ 0) :
    letI := Decomposition.muAction F A hk hkres n
    ContH1.map (A.decompositionSubgroup F).subtype continuous_subtype_val
        (Decomposition.reduceMu A n hn) continuous_of_discreteTopology
        (Decomposition.reduceMu_smul F A hk hkres n hn)
        (kummer n F Ω (Units.map (algebraMap k⟦X⟧ F : k⟦X⟧ →* F)
          (oddGermUnit t U hU))) =
      ContH1.map (Decomposition.decompositionMap F A hk hkres)
        (Decomposition.continuous_decompositionMap F A hk hkres)
        (MonoidHom.id _) continuous_id (fun _ _ => rfl)
        (kummer n k (ResidueField A) (etaleThetaUnit t U hU)) := by
  have h := Decomposition.decomposition_kummerValue F A hk hkres n hn pointEval hA
    (TateParameter.residue_eq_pointEval F hCF A hk hkres hA hX) (oddGermUnit t U hU)
  rwa [kummerValue_oddGerm] at h

include hCF hX in
/-- The same specialization after the SINGLE constant zero normalization,
for every Kummer level. It changes no geometric coordinate factor. -/
theorem decomposition_kummer_relativeOddGerm (t : TateParameter k) (U V : kˣ)
    (hU : etaleTheta t U ≠ 0) (hV : etaleTheta t V ≠ 0) :
    letI := Decomposition.muAction F A hk hkres n
    ContH1.map (A.decompositionSubgroup F).subtype continuous_subtype_val
        (Decomposition.reduceMu A n hn) continuous_of_discreteTopology
        (Decomposition.reduceMu_smul F A hk hkres n hn)
        (kummer n F Ω (Units.map (algebraMap k⟦X⟧ F : k⟦X⟧ →* F)
          (relativeOddGermUnit t U V hU hV))) =
      ContH1.map (Decomposition.decompositionMap F A hk hkres)
        (Decomposition.continuous_decompositionMap F A hk hkres)
        (MonoidHom.id _) continuous_id (fun _ _ => rfl)
        (kummer n k (ResidueField A) (etaleThetaUnit t U hU / etaleThetaUnit t V hV)) := by
  have h := Decomposition.decomposition_kummerValue F A hk hkres n hn pointEval hA
    (TateParameter.residue_eq_pointEval F hCF A hk hkres hA hX)
    (relativeOddGermUnit t U V hU hV)
  rwa [kummerValue_relativeOddGerm] at h

end Decomposition

section Native

open NumberField Iut.Anabelian ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hb in
/-- The SAME actual Gaussian double-coordinate point is off the original
theta divisor, including label zero and its common fourth-root choice. -/
theorem native_doubleTheta_ne_zero (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    rawTheta h27 D w hw (doubleUnit h27 D htwo w z tau j) ≠ 0 := by
  rw [rawTheta_period h27 D htwo w hw hb z tau htau j]
  exact mul_ne_zero (zpow_ne_zero _ z.val.ne_zero)
    (rawTheta_tau_ne_zero h27 D w hw tau htau)

include hb in
/-- The corrected germ uses the ORIGINAL local Tate parameter and every
original Gaussian label. No replacement curve or field is introduced. -/
def nativeOddGermUnit (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : ((K h27 D w)⟦X⟧)ˣ :=
  oddGermUnit (localTate h27 D w hw).t (doubleUnit h27 D htwo w z tau j)
    (native_doubleTheta_ne_zero h27 D htwo w hw hb z tau htau j)

include hb in
/-- The actual ZERO-germ value is an integral unit by the checked native
theta product theorem. The allowed source ambiguity is not enlarged to
all nonzero constants. -/
theorem nativeOddGerm_zero_norm_one (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) :
    ‖(Units.map (pointEval : (K h27 D w)⟦X⟧ →ₐ[K h27 D w] K h27 D w).toMonoidHom
      (nativeOddGermUnit h27 D htwo w hw hb z tau htau 0) : K h27 D w)‖ = 1 := by
  simpa [nativeOddGermUnit, doubleUnit, rawTheta] using
    ActualOriginalThetaQEvaluationIntegral.raw_normalizer_norm_one h27 D w hw hb tau htau

include hb in
/-- One genuine CONSTANT zero normalization is shared by every label,
retaining the original theta series, root choice, and fourth-root unit. -/
def nativeRelativeOddGermUnit (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) : ((K h27 D w)⟦X⟧)ˣ :=
  relativeOddGermUnit (localTate h27 D w hw).t
    (doubleUnit h27 D htwo w z tau j) tau
    (native_doubleTheta_ne_zero h27 D htwo w hw hb z tau htau j)
    (rawTheta_tau_ne_zero h27 D w hw tau htau)

include hb in
/-- The value of the relative ORIGINAL germ is the literal standard
normalization already computed by the native analytic theorem. -/
theorem nativeRelativeOddGerm_value (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    (Units.map (pointEval : (K h27 D w)⟦X⟧ →ₐ[K h27 D w] K h27 D w).toMonoidHom
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j) : K h27 D w) =
    normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j) := by
  simp [nativeRelativeOddGermUnit, relativeOddGermUnit, normalizedTheta, rawTheta]

end Native

end Iut.SourceFaithful.LocalSourceBindingOddGerm

#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.squareCoordinate
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.squareCoordinate_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.constantCoeff_subst_point
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.oddGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.oddGerm_constant
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.oddGerm_isUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.oddGermUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.coe_oddGermUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.kummerValue_oddGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.relativeOddGermUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.kummerValue_relativeOddGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.decomposition_kummer_oddGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.decomposition_kummer_relativeOddGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.native_doubleTheta_ne_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.nativeOddGermUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.nativeOddGerm_zero_norm_one
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.nativeRelativeOddGermUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingOddGerm.nativeRelativeOddGerm_value
