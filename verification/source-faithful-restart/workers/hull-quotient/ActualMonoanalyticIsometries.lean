import ActualTautologicalLogFrobenioid
import Mathlib

/-!
# The genuine mono-analytic isometries on actual logarithmic unit data

IUT II Example1.8(iv), p39, and III Proposition1.2(vi)/Theorem3.11(i)(Ind2).
The native analytic logarithm is the exact, explicitly scoped upstream input
already defined in ActualTautologicalLogFrobenioid. All lattices here are
images of ACTUAL invariant PREQUOTIENT units, not quotient invariants.

The automorphisms are Qp-LINEAR, Galois-equivariant and preserve EVERY open
subgroup's source unit-image lattice. They need not preserve multiplication.
On each actual finite fixed-field stage their restrictions are continuous;
no single ambient norm topology is substituted for the ind-stage system.
This is the native arithmetic Ism action, not the original whole R_LGP family.
-/

noncomputable section
namespace Iut.SourceFaithful.ActualMonoanalyticIsometries

open Iut.Frobenioid
open Iut.SourceFaithful.ActualGaloisUnits
open Iut.SourceFaithful.ActualLocalUnitSystem
open Iut.SourceFaithful.ActualTautologicalLogFrobenioid

variable (p : ℕ) [Fact p.Prime]
variable (L : NativeLogarithm p)
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The actual log-image of the source H-unit lattice. -/
def logUnitLattice (H : Subgroup (GK p K)) : Set (PadicAlgCl p) :=
  L.log '' (Additive.ofMul '' (invariantLattice K H : Set (UnitsModTorsion p)))

@[simp] theorem mem_logUnitLattice (H : Subgroup (GK p K)) (u : UnitsModTorsion p) :
    L.log (Additive.ofMul u) ∈ logUnitLattice p L K H ↔ u ∈ invariantLattice K H := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have h : v = u := congrArg Additive.toMul (L.log.injective he)
    exact h ▸ hv
  · intro hu
    exact ⟨Additive.ofMul u, ⟨u, hu, rfl⟩, rfl⟩

/-- Source Ism on the actual module: all native Qp-linear G-isometries,
with preservation demanded on every source lattice, not only maximal orders. -/
def Ism : Subgroup (PadicAlgCl p ≃ₗ[ℚ_[p]] PadicAlgCl p) where
  carrier := {e | (∀ (σ : GK p K) x, e (σ x) = σ (e x)) ∧
    ∀ (H : Subgroup (GK p K)), IsOpen (H : Set (GK p K)) →
      ∀ x, e x ∈ logUnitLattice p L K H ↔ x ∈ logUnitLattice p L K H}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro e f ⟨he, heL⟩ ⟨hf, hfL⟩
    constructor
    · intro σ x
      exact (congrArg e (hf σ x)).trans (he σ (f x))
    · intro H hH x
      exact (heL H hH (f x)).trans (hfL H hH x)
  inv_mem' := by
    rintro e ⟨he, heL⟩
    constructor
    · intro σ x
      apply e.injective
      change e (e.symm (σ x)) = e (σ (e.symm x))
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    · intro H hH x
      exact (heL H hH (e.symm x)).symm.trans (by rw [e.apply_symm_apply])

/-- The same actual isometry on the ORIGINAL quotient-unit carrier. -/
def unitIsometry (e : Ism p L K) :
    Additive (UnitsModTorsion p) ≃+ Additive (UnitsModTorsion p) :=
  L.log.trans (e.val.toAddEquiv.trans L.log.symm)

@[simp] theorem unitIsometry_log (e : Ism p L K) (u : Additive (UnitsModTorsion p)) :
    L.log (unitIsometry p L K e u) = e.val (L.log u) :=
  L.log.apply_symm_apply _

/-- The full original Galois action is retained after transporting back to unit data. -/
theorem unitIsometry_galois (e : Ism p L K) (σ : GK p K) (u : UnitsModTorsion p) :
    unitIsometry p L K e (Additive.ofMul (σ • u)) =
      Additive.ofMul (σ • (unitIsometry p L K e (Additive.ofMul u)).toMul) := by
  apply L.log.injective
  rw [unitIsometry_log, L.galois, e.property.1, L.galois]
  change σ (e.val (L.log (Additive.ofMul u))) =
    σ (L.log (unitIsometry p L K e (Additive.ofMul u)))
  rw [unitIsometry_log]

/-- Ind2 retains the actual PREQUOTIENT-unit lattice at every open H. -/
theorem unitIsometry_lattice (e : Ism p L K) (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) (u : UnitsModTorsion p) :
    (unitIsometry p L K e (Additive.ofMul u)).toMul ∈ invariantLattice K H ↔
      u ∈ invariantLattice K H := by
  rw [← mem_logUnitLattice p L K H, ← mem_logUnitLattice p L K H]
  change L.log (unitIsometry p L K e (Additive.ofMul u)) ∈ logUnitLattice p L K H ↔
    L.log (Additive.ofMul u) ∈ logUnitLattice p L K H
  rw [unitIsometry_log]
  exact e.property.2 H hH _

/-- Galois equivariance restricts the actual isometry to EVERY actual finite stage. -/
theorem map_mem_stage (e : Ism p L K) (E : FiniteExtension p K)
    (x : PadicAlgCl p) (hx : x ∈ E.val) : e.val x ∈ E.val := by
  rw [← stage_fixedField p K E, IntermediateField.mem_fixedField_iff] at hx ⊢
  intro σ hσ
  rw [← e.property.1 σ x, hx σ hσ]

/-- The actual finite-stage additive map is Qp-linear; no ring homomorphism is imposed. -/
def stageLinearEquiv (e : Ism p L K) (E : FiniteExtension p K) :
    E.val ≃ₗ[ℚ_[p]] E.val where
  toFun x := ⟨e.val x, map_mem_stage p L K e E x x.property⟩
  invFun x := ⟨e.val.symm x, map_mem_stage p L K e⁻¹ E x x.property⟩
  left_inv x := Subtype.ext (e.val.symm_apply_apply x)
  right_inv x := Subtype.ext (e.val.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.val.map_add x y)
  map_smul' r x := Subtype.ext (e.val.map_smul r x)

/-- Genuine finite-stage continuity, with the inherited actual p-adic topology. -/
theorem stageLinearEquiv_continuous [FiniteDimensional ℚ_[p] K]
    (e : Ism p L K) (E : FiniteExtension p K) :
    Continuous (stageLinearEquiv p L K e E) := by
  letI : NormedSpace ℚ_[p] E.val :=
    { (inferInstance : Module ℚ_[p] E.val) with
      norm_smul_le r x := by
        change ‖r • (x : PadicAlgCl p)‖ ≤ ‖r‖ * ‖(x : PadicAlgCl p)‖
        exact norm_smul_le r (x : PadicAlgCl p) }
  letI : FiniteDimensional ℚ_[p] E.val := FiniteDimensional.trans ℚ_[p] K E.val
  exact (stageLinearEquiv p L K e E).toLinearMap.continuous_of_finiteDimensional

/-- The inverse is continuous on each same actual finite stage. -/
theorem stageLinearEquiv_symm_continuous [FiniteDimensional ℚ_[p] K]
    (e : Ism p L K) (E : FiniteExtension p K) :
    Continuous (stageLinearEquiv p L K e E).symm := by
  letI : NormedSpace ℚ_[p] E.val :=
    { (inferInstance : Module ℚ_[p] E.val) with
      norm_smul_le r x := by
        change ‖r • (x : PadicAlgCl p)‖ ≤ ‖r‖ * ‖(x : PadicAlgCl p)‖
        exact norm_smul_le r (x : PadicAlgCl p) }
  letI : FiniteDimensional ℚ_[p] E.val := FiniteDimensional.trans ℚ_[p] K E.val
  exact (stageLinearEquiv p L K e E).symm.toLinearMap.continuous_of_finiteDimensional

/-- Restriction is the original field-element map, not a separately chosen action. -/
@[simp] theorem stageLinearEquiv_val (e : Ism p L K) (E : FiniteExtension p K) (x : E.val) :
    ((stageLinearEquiv p L K e E x : E.val) : PadicAlgCl p) = e.val (x : PadicAlgCl p) := rfl

/-- The actual ground local field as a finite stage of its fixed closure. -/
def baseStage : FiniteExtension p K := ⟨⊥, inferInstance⟩

/-- The SAME isometry on the actual ground local field. -/
def baseLinearEquiv (e : Ism p L K) : K ≃ₗ[ℚ_[p]] K :=
  ((IntermediateField.botEquiv K (PadicAlgCl p)).symm.restrictScalars ℚ_[p]).toLinearEquiv |>.trans
    ((stageLinearEquiv p L K e (baseStage p K)).trans
      ((IntermediateField.botEquiv K (PadicAlgCl p)).restrictScalars ℚ_[p]).toLinearEquiv)

/-- Coercion of the actual bottom-field isomorphism retains the field element. -/
theorem coe_botEquiv (x : (⊥ : IntermediateField K (PadicAlgCl p))) :
    (((IntermediateField.botEquiv K (PadicAlgCl p)) x : K) : PadicAlgCl p) =
      (x : PadicAlgCl p) := by
  exact (IsScalarTower.algebraMap_apply (⊥ : IntermediateField K (PadicAlgCl p))
    K (PadicAlgCl p) x).symm

/-- The base restriction has the exact original ambient action. -/
theorem baseLinearEquiv_val (e : Ism p L K) (x : K) :
    ((baseLinearEquiv p L K e x : K) : PadicAlgCl p) = e.val (x : PadicAlgCl p) := by
  change (((IntermediateField.botEquiv K (PadicAlgCl p))
    (stageLinearEquiv p L K e (baseStage p K)
      ((IntermediateField.botEquiv K (PadicAlgCl p)).symm x)) : K) : PadicAlgCl p) = _
  rw [coe_botEquiv, stageLinearEquiv_val, IntermediateField.botEquiv_symm]
  rfl

end Iut.SourceFaithful.ActualMonoanalyticIsometries

/- Own declaration audit, exported in the same compiler pass. -/
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.logUnitLattice
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.mem_logUnitLattice
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.Ism
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.unitIsometry
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.unitIsometry_log
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.unitIsometry_galois
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.unitIsometry_lattice
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.map_mem_stage
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.stageLinearEquiv
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.stageLinearEquiv_continuous
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.stageLinearEquiv_symm_continuous
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.stageLinearEquiv_val
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.baseStage
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.baseLinearEquiv
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.coe_botEquiv
#print axioms Iut.SourceFaithful.ActualMonoanalyticIsometries.baseLinearEquiv_val
