import ActualGlobalRealified
import ActualGaloisMuFrobenioid
import ActualArchimedeanUnits
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The genuine complex-archimedean arithmetic and Kummer component

Sources: IUT I Example3.4(i),(ii), Remark3.4.2; II Definition4.9;
III Proposition1.2(v),(vii), Remark1.2.2(ii); AbsTopIII Definition4.1(i).
The field here is the ACTUAL complex archimedean field `ℂ`, with its usual
norm/topology, actual nonzero elements, full torsion subgroup, exponential
covering and radius-π log-shell. No quotient invariant group is substituted
for a quotient of prequotient units. The Frobenioid retains all complex
rational functions until the own-torsion quotient, then maps to realification.

This is the arithmetic component in an actual complex coordinate. It does
NOT construct the Aut-holomorphic orbispace D_v, its holomorphic automorphism
assignment on every connected open, the CAF reconstruction by elliptic
cuspidalization, or the co-holomorphicization sheaf. Thus it is not presented
as the whole source F-prime-strip. Those additional source objects must still
identify this coordinate with A_(D_v) before a source-prime-strip application.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualArchimedeanCAF

open CategoryTheory Iut.Frobenioid
open Iut.SourceFaithful.ActualGaloisMuFrobenioid
open Complex

abbrev phi : DivMonoid.{0} Pt := constPhi Pt ⊤
abbrev functions : GrpOn.{0} Pt := constGrpOn (Additive ℂˣ)

/-- The actual archimedean divisor, not an unconstrained real parameter. -/
def ord : Additive ℂˣ →+ (⊤ : AddSubgroup ℝ) where
  toFun u := ⟨-Real.log ‖(u.toMul : ℂ)‖, AddSubgroup.mem_top _⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' u v := by
    apply Subtype.ext
    change -Real.log ‖((u.toMul * v.toMul : ℂˣ) : ℂ)‖ = _
    rw [Units.val_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr u.toMul.ne_zero)
        (norm_ne_zero_iff.mpr v.toMul.ne_zero)]
    change -(Real.log ‖(u.toMul : ℂ)‖ + Real.log ‖(v.toMul : ℂ)‖) = _
    exact neg_add _ _

def divisor : DivHom functions phi.toGrpOn := constDivHom ord
abbrev Frobenioid := Model phi functions divisor

theorem isFrobenioid : IsFrobenioid (Model.toElem phi functions divisor) :=
  Model.isFrobenioid

/-- The true monoid O^▷ inside the actual complex field. -/
def nonzeroIntegers : Submonoid ℂˣ where
  carrier := {u | ‖(u : ℂ)‖ ≤ 1}
  one_mem' := by simp
  mul_mem' {a b} hu hv := by
    change ‖(a : ℂ)‖ ≤ 1 at hu
    change ‖(b : ℂ)‖ ≤ 1 at hv
    change ‖((a * b : ℂˣ) : ℂ)‖ ≤ 1
    rw [Units.val_mul, norm_mul]
    exact mul_le_one₀ hu (norm_nonneg _) hv

/-- IUT I Example3.4(i)'s arithmetic Kummer inclusion in a chosen CAF coordinate. -/
def kummer : nonzeroIntegers →* ℂ :=
  (Units.coeHom ℂ).comp nonzeroIntegers.subtype

theorem kummer_injective : Function.Injective kummer := by
  intro x y h
  apply Subtype.ext
  exact Units.ext h

theorem kummer_continuous : Continuous kummer := by
  exact Units.continuous_val.comp continuous_subtype_val

theorem effective_iff (u : ℂˣ) :
    ord (Additive.ofMul u) ∈ phi.pos pt ↔ u ∈ nonzeroIntegers := by
  change 0 ≤ -Real.log ‖(u : ℂ)‖ ↔ ‖(u : ℂ)‖ ≤ 1
  rw [neg_nonneg]
  exact Real.log_nonpos_iff (norm_nonneg _)

theorem unit_iff (u : ℂˣ) :
    ord (Additive.ofMul u) = 0 ↔ ‖(u : ℂ)‖ = 1 := by
  rw [Subtype.ext_iff]
  change -Real.log ‖(u : ℂ)‖ = 0 ↔ _
  rw [neg_eq_zero]
  exact ⟨Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr u.ne_zero),
    fun h => by rw [h, Real.log_one]⟩

/-- Every real principal divisor is genuinely realized by exp(-r) in ℂ×. -/
def radialFunction (r : ℝ) : Additive ℂˣ :=
  Additive.ofMul (Units.mk0 (Complex.exp (-r)) (Complex.exp_ne_zero _))

@[simp] theorem radialFunction_divisor (r : ℝ) : (ord (radialFunction r) : ℝ) = r := by
  change -Real.log ‖Complex.exp (- (r : ℂ))‖ = r
  rw [Complex.norm_exp]
  simp

/-- Full roots-of-unity quotient of the actual prequotient group. -/
abbrev muFunctions := muGrpOn functions

def muDivisor : DivHom muFunctions phi.toGrpOn where
  app A := QuotientAddGroup.lift _ ord (torsion_le_ker_real_div ⊤ ord)
  natural _ x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => rfl

@[simp] theorem muDivisor_mk (A : Pt) (u : Additive ℂˣ) :
    muDivisor.app A (muMap functions A u) = ord u := rfl

abbrev MuFrobenioid := Model phi muFunctions muDivisor

theorem mu_isFrobenioid : IsFrobenioid (Model.toElem phi muFunctions muDivisor) :=
  Model.isFrobenioid

/-- Quotient of actual prequotient functions, keeping objects, degrees and divisors. -/
def quotientFunctor : Frobenioid ⥤ MuFrobenioid where
  obj X := ⟨X.base, X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := muMap functions _ f.u
      rel := f.rel }
  map_id X := by apply Model.hom_ext <;> rfl
  map_comp f g := by apply Model.hom_ext <;> rfl

/-- Units FIRST in ℂ×, before taking the full torsion quotient. -/
def prequotientUnits : AddSubgroup (Additive ℂˣ) := ord.ker

def muUnitImage (A : Pt) : AddSubgroup (muFunctions.obj A) :=
  prequotientUnits.map (muMap functions A)

theorem muUnitImage_eq_ker_div (A : Pt) :
    muUnitImage A = (muDivisor.app A).ker := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    induction x using QuotientAddGroup.induction_on with
    | H u => exact ⟨u, hx, rfl⟩

def realDivisor : DivHom phi.toGrpOn phi.toGrpOn := constDivHom (AddMonoidHom.id _)
abbrev Realified := Model phi phi.toGrpOn realDivisor

/-- Source realification: take the actual principal divisor, retaining the base. -/
def realify : Frobenioid ⥤ Realified where
  obj X := ⟨X.base, X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := ord f.u
      rel := f.rel }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    exact map_zero _
  map_comp f g := by
    apply Model.hom_ext <;> try rfl
    change ord (g.u + (g.deg : ℕ) • f.u) = ord g.u + (g.deg : ℕ) • ord f.u
    rw [map_add, map_nsmul]

/-- Same operation after the ACTUAL own-torsion quotient. -/
def muRealify : MuFrobenioid ⥤ Realified where
  obj X := ⟨X.base, X.α⟩
  map f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := muDivisor.app _ f.u
      rel := f.rel }
  map_id X := by
    apply Model.hom_ext <;> try rfl
    exact map_zero _
  map_comp {X Y Z} f g := by
    apply Model.hom_ext <;> try rfl
    change muDivisor.app X.base (muFunctions.pb f.base g.u + (g.deg : ℕ) • f.u) = _
    rw [map_add, map_nsmul, muDivisor.natural]
    rfl

/-- The realification triangle is literal equality, not a new compatibility input. -/
theorem realify_after_mu : quotientFunctor ⋙ muRealify = realify := rfl

/-- Actual complex exponential, valued in the actual multiplicative units. -/
def exponential (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

@[simp] theorem exponential_coe (z : ℂ) : (exponential z : ℂ) = Complex.exp z := rfl

/-- Actual covering theorem; no replacement log-link is postulated. -/
theorem exponential_isCovering :
    IsCoveringMap (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) :=
  Complex.isCoveringMap_exp

/-- The exact actual deck subgroup of the exponential covering. -/
theorem exponential_deck (z w : ℂ) :
    exponential z = exponential w ↔ ∃ n : ℤ, z = w + n * (2 * Real.pi * Complex.I) := by
  rw [← Units.val_inj]
  exact Complex.exp_eq_exp_iff_exists_int

/-- The concrete holomorphic log-shell from III Remark1.2.2(ii). -/
def logShell : Set ℂ := Metric.closedBall 0 Real.pi

/-- The source archimedean Ind3 surjectivity is actual circle coverage by exp. -/
theorem circle_lifts_to_logShell (u : Circle) :
    ∃ z ∈ logShell, exponential z = u.toUnits := by
  refine ⟨Complex.log (u : ℂ), ?_, ?_⟩
  · rw [logShell, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have hr : (Complex.log (u : ℂ)).re = 0 := by
      rw [Complex.log_re, Circle.norm_coe, Real.log_one]
    have hz : Complex.log (u : ℂ) = Complex.I * (u : ℂ).arg := by
      apply Complex.ext <;> simp [hr, Complex.log_im]
    rw [hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi _
  · apply Units.ext
    exact Complex.exp_log (Circle.coe_ne_zero u)

theorem nonzeroIntegers_subset_logShell (u : nonzeroIntegers) :
    kummer u ∈ logShell := by
  rw [logShell, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact u.property.trans (by linarith [Real.one_le_pi_div_two])

/-- Angular sign reversal is actual complex conjugation on the covering. -/
theorem exponential_conjugation (z : ℂ) :
    exponential (star z) = Units.map (starRingEnd ℂ).toMonoidHom (exponential z) := by
  apply Units.ext
  exact Complex.exp_conj z

/-- Simultaneously reversing both real factors is actual additive negation. -/
theorem exponential_negation (z : ℂ) : exponential (-z) = (exponential z)⁻¹ := by
  apply Units.ext
  exact Complex.exp_neg z

/-- The four independent sign choices on the two actual real covering factors. -/
def signTransform (radial angular : Bool) (z : ℂ) : ℂ :=
  if radial then (if angular then -z else -star z)
  else (if angular then star z else z)

theorem signTransform_involutive (radial angular : Bool) :
    Function.Involutive (signTransform radial angular) := by
  intro z
  cases radial <;> cases angular <;> simp [signTransform]

theorem signTransform_norm (radial angular : Bool) (z : ℂ) :
    ‖signTransform radial angular z‖ = ‖z‖ := by
  cases radial <;> cases angular <;> simp [signTransform]

theorem signTransform_logShell (radial angular : Bool) (z : ℂ) :
    signTransform radial angular z ∈ logShell ↔ z ∈ logShell := by
  simp only [logShell, Metric.mem_closedBall, dist_eq_norm, sub_zero, signTransform_norm]

/-- The corresponding actual sign operations on complex multiplicative units. -/
def signOnUnits (radial angular : Bool) (u : ℂˣ) : ℂˣ :=
  if radial then (if angular then u⁻¹ else
    (Units.map (starRingEnd ℂ).toMonoidHom u)⁻¹)
  else (if angular then Units.map (starRingEnd ℂ).toMonoidHom u else u)

/-- ALL four independent sign choices commute with the ACTUAL exponential. -/
theorem exponential_sign (radial angular : Bool) (z : ℂ) :
    exponential (signTransform radial angular z) =
      signOnUnits radial angular (exponential z) := by
  cases radial <;> cases angular
  · rfl
  · exact exponential_conjugation z
  · exact (exponential_negation (star z)).trans
      (congrArg (fun u : ℂˣ => u⁻¹) (exponential_conjugation z))
  · exact exponential_negation z

/-- The genuine complex Kummer power map is a covering with its exact kernel. -/
theorem kummer_power_covering (N : ℕ) [NeZero N] :
    IsQuotientCoveringMap (fun z : ℂˣ => z ^ N) (powMonoidHom (α := ℂˣ) N).ker :=
  Complex.isQuotientCoveringMap_npow N

end Iut.SourceFaithful.ActualArchimedeanCAF
