import ActualArchimedeanCAF
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Actual finite-torsion archimedean Kummer stages of the horizontal prime-strip

IUT II Definition4.9(v), pp156-157, retains the INDUCTIVE system of the actual
split CAF Frobenioid modulo N-torsion, N>=1, and compatible surjections from
its SAME compact circle. The full-torsion quotient alone does not supply this
source object. Here every stage is the quotient of the ACTUAL complex function
group; all divisors, Frobenius degrees, effective divisors and radial splittings
are retained. The circle surjection has exactly the actual N-torsion kernel.

This constructs that native archimedean component, not the entire globally
marked F-prime-strip or a horizontal Lambda. In particular it supplies no
identification of an Env/Gau/LGP source realization, no preceding vertical
link, and no comparison or membership statement.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch
open CategoryTheory Iut.Frobenioid

/-- Literal N-torsion in the source complex function group, BEFORE quotient. -/
def functionTorsion (N : ℕ+) : AddSubgroup (Additive ℂˣ) :=
  (nsmulAddMonoidHom (N : ℕ) : Additive ℂˣ →+ Additive ℂˣ).ker

@[simp] theorem mem_functionTorsion (N : ℕ+) (u : Additive ℂˣ) :
    u ∈ functionTorsion N ↔ (N : ℕ) • u = 0 := Iff.rfl

/-- Source positive-integer stage, rather than the quotient by ALL torsion. -/
abbrev Functions (N : ℕ+) := (Additive ℂˣ) ⧸ functionTorsion N

def functionMap (N : ℕ+) : Additive ℂˣ →+ Functions N :=
  QuotientAddGroup.mk' (functionTorsion N)

theorem functionTorsion_le_ord (N : ℕ+) : functionTorsion N ≤ ActualArchimedeanCAF.ord.ker := by
  intro u hu
  change (N : ℕ) • u = 0 at hu
  change ActualArchimedeanCAF.ord u = 0
  apply Subtype.ext
  have h := congrArg (fun v : Additive ℂˣ => (ActualArchimedeanCAF.ord v : ℝ)) hu
  simp only [map_nsmul, map_zero, AddSubgroup.coe_nsmul, AddSubgroup.coe_zero,
    nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast N.ne_zero)

def stageOrd (N : ℕ+) : Functions N →+ (⊤ : AddSubgroup ℝ) :=
  QuotientAddGroup.lift _ ActualArchimedeanCAF.ord (functionTorsion_le_ord N)

@[simp] theorem stageOrd_map (N : ℕ+) (u : Additive ℂˣ) :
    stageOrd N (functionMap N u) = ActualArchimedeanCAF.ord u := rfl

/-- Actual source Frobenioid after quotienting its rational functions by N-torsion. -/
abbrev stageFunctions (N : ℕ+) : GrpOn.{0} Pt := constGrpOn (Functions N)
abbrev stageDivisor (N : ℕ+) : DivHom (stageFunctions N) ActualArchimedeanCAF.phi.toGrpOn :=
  constDivHom (stageOrd N)
abbrev Stage (N : ℕ+) := Model ActualArchimedeanCAF.phi (stageFunctions N) (stageDivisor N)

theorem stage_isFrobenioid (N : ℕ+) :
    IsFrobenioid (Model.toElem ActualArchimedeanCAF.phi (stageFunctions N) (stageDivisor N)) :=
  Model.isFrobenioid

/-- The ACTUAL CAF quotient, preserving the base, all degrees and effective divisors. -/
def quotientFunctor (N : ℕ+) : ActualArchimedeanCAF.Frobenioid ⥤ Stage N where
  obj X := ⟨X.base,X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := functionMap N f.u
      rel := f.rel }
  map_id X := by apply Model.hom_ext <;> rfl
  map_comp f g := by apply Model.hom_ext <;> rfl

theorem functionTorsion_mono {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    functionTorsion N ≤ functionTorsion M := by
  rintro u hu
  change (N : ℕ) • u = 0 at hu
  obtain ⟨k,hk⟩ := h
  change (M : ℕ) • u = 0
  rw [hk,mul_comm,mul_smul,hu,smul_zero]

/-- The source's N -> M transition for EVERY positive multiple M of N. -/
def transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : Functions N →+ Functions M :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (functionTorsion_mono h)

@[simp] theorem transition_map {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ))
    (u : Additive ℂˣ) : transition h (functionMap N u) = functionMap M u := rfl

@[simp] theorem transition_refl (N : ℕ+) (u : Functions N) :
    transition (dvd_refl (N : ℕ)) u = u := by
  induction u using QuotientAddGroup.induction_on with
  | H u => rfl

@[simp] theorem transition_comp {N M L : ℕ+}
    (h : (N : ℕ) ∣ (M : ℕ)) (k : (M : ℕ) ∣ (L : ℕ)) (u : Functions N) :
    transition k (transition h u) = transition (h.trans k) u := by
  induction u using QuotientAddGroup.induction_on with
  | H u => rfl

@[simp] theorem stageOrd_transition {N M : ℕ+}
    (h : (N : ℕ) ∣ (M : ℕ)) (u : Functions N) :
    stageOrd M (transition h u) = stageOrd N u := by
  induction u using QuotientAddGroup.induction_on with
  | H u => rfl

/-- Inductive transition of genuine split Frobenioids, not only of unit groups. -/
def transitionFunctor {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : Stage N ⥤ Stage M where
  obj X := ⟨X.base,X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := transition h f.u
      rel := by simpa only [stageDivisor, constDivHom, stageOrd_transition] using f.rel }
  map_id X := by
    refine Model.hom_ext rfl rfl rfl ?_
    change transition h 0 = 0
    exact map_zero _
  map_comp f g := by
    refine Model.hom_ext rfl rfl rfl ?_
    change transition h (g.u + (g.deg : ℕ) • f.u) =
      transition h g.u + (g.deg : ℕ) • transition h f.u
    rw [map_add,map_nsmul]

/-- The radial splitting is genuinely inherited from the SAME CAF functions. -/
def radial (N : ℕ+) (r : ℝ) : Functions N := functionMap N (ActualArchimedeanCAF.radialFunction r)

@[simp] theorem radial_divisor (N : ℕ+) (r : ℝ) : (stageOrd N (radial N r) : ℝ) = r :=
  ActualArchimedeanCAF.radialFunction_divisor r

@[simp] theorem transition_radial {N M : ℕ+}
    (h : (N : ℕ) ∣ (M : ℕ)) (r : ℝ) : transition h (radial N r) = radial M r := rfl

/-- Literal compact units in the original complex field. -/
def circleFunction : Circle →* ℂˣ := Circle.toUnits

/-- Source unit group at the N-torsion stage (units of its own function group). -/
abbrev UnitsAt (N : ℕ+) := (stageOrd N).ker

/-- The SAME compact circle surjects to the units at every stage. -/
def kummer (N : ℕ+) : Circle →* Multiplicative (UnitsAt N) where
  toFun z := Multiplicative.ofAdd ⟨functionMap N (Additive.ofMul (circleFunction z)),by
    change ActualArchimedeanCAF.ord (Additive.ofMul (circleFunction z)) = 0
    exact (ActualArchimedeanCAF.unit_iff _).mpr (Circle.norm_coe z)⟩
  map_one' := by
    apply Subtype.ext
    change functionMap N (Additive.ofMul (circleFunction 1)) = 0
    rw [map_one]
    exact map_zero _
  map_mul' x y := by
    apply Subtype.ext
    change functionMap N (Additive.ofMul (circleFunction (x*y))) =
      functionMap N (Additive.ofMul (circleFunction x)) +
        functionMap N (Additive.ofMul (circleFunction y))
    rw [map_mul]
    exact map_add (functionMap N) _ _

theorem kummer_surjective (N : ℕ+) : Function.Surjective (kummer N) := by
  intro x
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk'_surjective (functionTorsion N) x.toAdd.val
  change functionMap N u = x.toAdd.val at hu
  have hz : ‖(u.toMul : ℂ)‖ = 1 := (ActualArchimedeanCAF.unit_iff _).mp (by
    change ActualArchimedeanCAF.ord u = 0
    rw [← stageOrd_map N u,hu]
    exact x.toAdd.property)
  refine ⟨⟨(u.toMul : ℂ),mem_sphere_zero_iff_norm.mpr hz⟩,?_⟩
  apply Subtype.ext
  change functionMap N (Additive.ofMul (Circle.toUnits _)) = x.toAdd.val
  convert hu using 1
  apply congrArg (functionMap N)
  apply congrArg Additive.ofMul
  exact Units.ext rfl

/-- The kernel is exactly N-torsion, not all roots of unity. -/
theorem kummer_kernel (N : ℕ+) (z : Circle) : kummer N z = 1 ↔ z ^ (N : ℕ) = 1 := by
  change (⟨functionMap N (Additive.ofMul (circleFunction z)),_⟩ : UnitsAt N) = 0 ↔ _
  rw [Subtype.ext_iff]
  change (functionMap N (Additive.ofMul (circleFunction z)) = 0) ↔ _
  change ((Additive.ofMul (circleFunction z) : Additive ℂˣ) : Functions N) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (Additive.ofMul (circleFunction z ^ (N : ℕ)) = 0) ↔ _
  change circleFunction z ^ (N : ℕ) = 1 ↔ _
  rw [← map_pow]
  constructor
  · intro h
    apply Circle.ext
    exact Units.ext_iff.mp h
  · intro h
    simpa only [map_one] using congrArg circleFunction h

/-- Compatible unit transition, using the SAME function transition as the Frobenioid. -/
def unitTransition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    Multiplicative (UnitsAt N) →* Multiplicative (UnitsAt M) where
  toFun x := Multiplicative.ofAdd ⟨transition h x.toAdd.val,by
    change stageOrd M (transition h x.toAdd.val) = 0
    rw [stageOrd_transition]
    exact x.toAdd.property⟩
  map_one' := by apply Subtype.ext; exact map_zero _
  map_mul' x y := by apply Subtype.ext; exact map_add _ _ _

@[simp] theorem kummer_transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) (z : Circle) :
    unitTransition h (kummer N z) = kummer M z := rfl


/-- The actual quotient topology is retained at each finite torsion stage. -/
theorem functionMap_continuous (N : ℕ+) : Continuous (functionMap N) :=
  QuotientAddGroup.continuous_mk

theorem transition_continuous {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    Continuous (transition h) := by
  apply (QuotientAddGroup.isQuotientMap_mk (functionTorsion N)).continuous_iff.mpr
  exact functionMap_continuous M

theorem circleFunction_continuous : Continuous circleFunction := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)

theorem kummer_continuous (N : ℕ+) : Continuous (kummer N) := by
  apply Continuous.subtype_mk
  exact (functionMap_continuous N).comp circleFunction_continuous

theorem unitTransition_continuous {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    Continuous (unitTransition h) := by
  apply Continuous.subtype_mk
  exact (transition_continuous h).comp continuous_subtype_val

/-- The quotient-of-function realization and all split Frobenioid transitions
are SAME-data compatible; no stage-dependent independent arrows are selected. -/
theorem quotient_transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    quotientFunctor N ⋙ transitionFunctor h = quotientFunctor M := rfl


/-- The additive type tag retains the Hausdorff topology of ACTUAL complex units. -/
instance additiveFunctions_T2 : T2Space (Additive ℂˣ) := inferInstanceAs (T2Space ℂˣ)

/-- N-torsion is closed in the original complex topological function group. -/
instance functionTorsion_closed (N : ℕ+) : IsClosed (functionTorsion N : Set (Additive ℂˣ)) := by
  change IsClosed {u : Additive ℂˣ | (N : ℕ) • u = 0}
  exact isClosed_eq (continuous_id.nsmul (N : ℕ)) continuous_const

/-- Actual stage realification retains the SAME archimedean divisor map. -/
def realify (N : ℕ+) : Stage N ⥤ ActualArchimedeanCAF.Realified where
  obj X := ⟨X.base,X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := stageOrd N f.u
      rel := f.rel }
  map_id X := by
    refine Model.hom_ext rfl rfl rfl ?_
    exact map_zero _
  map_comp f g := by
    refine Model.hom_ext rfl rfl rfl ?_
    change stageOrd N (g.u + (g.deg : ℕ) • f.u) =
      stageOrd N g.u + (g.deg : ℕ) • stageOrd N f.u
    rw [map_add,map_nsmul]

/-- These are the original CAF realification arrows, not independent scales. -/
theorem quotient_realification (N : ℕ+) :
    quotientFunctor N ⋙ realify N = ActualArchimedeanCAF.realify := rfl

end Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch

-- Exhaustive fresh scoped named-declaration axiom audit.
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionTorsion
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.mem_functionTorsion
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.Functions
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionMap
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionTorsion_le_ord
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stageOrd
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stageOrd_map
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stageFunctions
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stageDivisor
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.Stage
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stage_isFrobenioid
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.quotientFunctor
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionTorsion_mono
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition_map
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition_refl
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition_comp
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.stageOrd_transition
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transitionFunctor
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.radial
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.radial_divisor
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition_radial
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.circleFunction
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.UnitsAt
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.kummer
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.kummer_surjective
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.kummer_kernel
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.unitTransition
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.kummer_transition
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionMap_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.transition_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.circleFunction_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.kummer_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.unitTransition_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.quotient_transition
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.additiveFunctions_T2
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.functionTorsion_closed
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.realify
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArch.quotient_realification
