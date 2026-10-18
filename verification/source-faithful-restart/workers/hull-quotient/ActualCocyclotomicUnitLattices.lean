import ActualGaloisMuFrobenioid
import Mathlib

/-!
# Actual cocyclotomic unit module and every fixed-prequotient lattice

Source: IUT II Example1.8(iv), p39, and III Proposition1.2(vi), pp32-33;
Theorem3.11(i)(Ind2), p154. O^{x mu}(G) is the ACTUAL norm-one unit group
of the algebraic closure modulo its OWN full torsion. For every open H,
the source integral lattice is the IMAGE of fixed PREQUOTIENT units in
that ambient quotient. It is not replaced by invariants of the quotient.

This implements the actual algebraic groups, embeddings, Galois action and
lattice-preserving automorphism group. It does not yet construct the source
ind-topology, its p-adic linear structure or the compact topology on Ism;
therefore AlgebraicIsm is explicitly only the algebraic portion of Ism.
No native Theta region, Ind3 relation or full R_LGP instance is asserted.
-/

noncomputable section
namespace Iut.SourceFaithful.ActualCocyclotomicUnitLattices

open Iut.Frobenioid CategoryTheory
open Iut.SourceFaithful.ActualGaloisMuFrobenioid

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Actual local units in the algebraic closure, written additively. -/
abbrev AmbientUnits := (PAdicGalois.ord p).ker

/-- The kernel is literally the norm-one units in the actual algebraic closure. -/
theorem mem_ambientUnits_iff_norm (x : PAdicGalois.Mul p) :
    x ∈ AmbientUnits p ↔ ‖(x.toMul : PadicAlgCl p)‖ = 1 := by
  change -Real.logb p ‖(x.toMul : PadicAlgCl p)‖ = 0 ↔ _
  constructor
  · intro hx
    exact Real.eq_one_of_pos_of_logb_eq_zero
      (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      (norm_pos_iff.mpr x.toMul.ne_zero) (neg_eq_zero.mp hx)
  · intro hx
    rw [hx, Real.logb_one, neg_zero]

/-- The actual cocyclotomic unit group; roots of unity are killed only here. -/
abbrev Cocyclotomic := AmbientUnits p ⧸ AddCommGroup.torsion (AmbientUnits p)

/-- The literal quotient of the actual unit group. -/
def unitQuotient : AmbientUnits p →+ Cocyclotomic p := QuotientAddGroup.mk' _

/-- Actual H-fixed units, formed BEFORE quotienting by roots of unity. -/
abbrev FixedUnits (A : OrbitObj (PAdicGalois.GK p K)) :=
  prequotientUnits (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ A

/-- An actual fixed unit retains its original algebraic-closure element. -/
def fixedUnitInclusion (A : OrbitObj (PAdicGalois.GK p K)) :
    FixedUnits p K A →+ AmbientUnits p where
  toFun x := ⟨x.val.val, by
    have hx := congrArg (fun r : PAdicGalois.gammaQ => (r : ℝ)) x.property
    exact hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fixedUnitInclusion_injective (A : OrbitObj (PAdicGalois.GK p K)) :
    Function.Injective (fixedUnitInclusion p K A) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : AmbientUnits p => z.val) h

/-- The own-torsion quotient at the ACTUAL H-fixed stage. -/
abbrev FixedMuUnits (A : OrbitObj (PAdicGalois.GK p K)) :=
  FixedUnits p K A ⧸ AddCommGroup.torsion (FixedUnits p K A)

/-- The correct own-stage quotient embeds in the ambient cocyclotomic group. -/
def fixedMuEmbedding (A : OrbitObj (PAdicGalois.GK p K)) :
    FixedMuUnits p K A →+ Cocyclotomic p :=
  QuotientAddGroup.map _ _ (fixedUnitInclusion p K A) (AddCommGroup.le_comap_torsion _)

theorem fixedMuEmbedding_injective (A : OrbitObj (PAdicGalois.GK p K)) :
    Function.Injective (fixedMuEmbedding p K A) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, fixedMuEmbedding, QuotientAddGroup.ker_map,
    AddCommGroup.comap_torsion_of_injective (fixedUnitInclusion_injective p K A)]
  exact QuotientAddGroup.map_mk'_self _

/-- The exact lattice of II Example1.8(iv): IMAGE of prequotient H-fixed units. -/
def fixedUnitLattice (A : OrbitObj (PAdicGalois.GK p K)) : AddSubgroup (Cocyclotomic p) :=
  (fixedUnitInclusion p K A).range.map (unitQuotient p)

theorem mem_fixedUnitLattice (A : OrbitObj (PAdicGalois.GK p K)) (x : Cocyclotomic p) :
    x ∈ fixedUnitLattice p K A ↔
      ∃ u : FixedUnits p K A, unitQuotient p (fixedUnitInclusion p K A u) = x := by
  constructor
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, rfl⟩

/-- This lattice is exactly the embedded OWN-stage quotient, not ambient fixed points. -/
theorem fixedUnitLattice_eq_range (A : OrbitObj (PAdicGalois.GK p K)) :
    fixedUnitLattice p K A = (fixedMuEmbedding p K A).range := by
  ext x
  rw [mem_fixedUnitLattice, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨QuotientAddGroup.mk u, rfl⟩
  · rintro ⟨u, rfl⟩
    induction u using QuotientAddGroup.induction_on with
    | H u => exact ⟨u, rfl⟩

/-- The genuine G_K action on actual norm-one units. -/
def unitGalois (σ : PAdicGalois.GK p K) : AmbientUnits p ≃+ AmbientUnits p where
  toFun x := ⟨σ • x.val, (PAdicGalois.ord_smul p K σ x.val).trans x.property⟩
  invFun x := ⟨σ⁻¹ • x.val, (PAdicGalois.ord_smul p K σ⁻¹ x.val).trans x.property⟩
  left_inv x := Subtype.ext (inv_smul_smul σ x.val)
  right_inv x := Subtype.ext (smul_inv_smul σ x.val)
  map_add' x y := Subtype.ext (smul_add σ x.val y.val)

/-- Galois acts on the ambient quotient through the ACTUAL field action. -/
def cocyclotomicGalois (σ : PAdicGalois.GK p K) : Cocyclotomic p ≃+ Cocyclotomic p :=
  QuotientAddGroup.congr _ _ (unitGalois p K σ) (unitGalois p K σ).map_torsion

@[simp] theorem cocyclotomicGalois_mk (σ : PAdicGalois.GK p K) (u : AmbientUnits p) :
    cocyclotomicGalois p K σ (unitQuotient p u) =
      unitQuotient p (unitGalois p K σ u) := rfl

@[simp] theorem cocyclotomicGalois_one (x : Cocyclotomic p) :
    cocyclotomicGalois p K 1 x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change unitQuotient p (unitGalois p K 1 x) = unitQuotient p x
    congr 1

theorem cocyclotomicGalois_mul (σ τ : PAdicGalois.GK p K) (x : Cocyclotomic p) :
    cocyclotomicGalois p K (σ * τ) x =
      cocyclotomicGalois p K σ (cocyclotomicGalois p K τ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change unitQuotient p (unitGalois p K (σ * τ) x) =
      unitQuotient p (unitGalois p K σ (unitGalois p K τ x))
    congr 1

/-- Source Galois invariance holds for every element of the actual lattice IMAGE. -/
theorem fixedUnitLattice_galois_fixed (A : OrbitObj (PAdicGalois.GK p K))
    (σ : PAdicGalois.GK p K) (hσ : σ ∈ A.H) (x : Cocyclotomic p)
    (hx : x ∈ fixedUnitLattice p K A) : cocyclotomicGalois p K σ x = x := by
  obtain ⟨u, rfl⟩ := (mem_fixedUnitLattice p K A x).mp hx
  change unitQuotient p (unitGalois p K σ (fixedUnitInclusion p K A u)) = _
  congr 1
  apply Subtype.ext
  exact u.val.property.2 σ hσ

/-- Genuine orbit-base pullback on the actual fixed units. -/
def fixedUnitPullback {A B : OrbitObj (PAdicGalois.GK p K)} (f : A ⟶ B) :
    FixedUnits p K B →+ FixedUnits p K A where
  toFun u := ⟨(bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).pb f u.val, by
    change (divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app A
      ((bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
        (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).pb f u.val) = 0
    rw [(divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).natural]
    exact u.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- On the ambient unit quotient, cover pullback is the genuine Galois representative action. -/
theorem fixedUnitPullback_ambient {A B : OrbitObj (PAdicGalois.GK p K)} (f : A ⟶ B)
    (u : FixedUnits p K B) :
    unitQuotient p (fixedUnitInclusion p K A (fixedUnitPullback p K f u)) =
      cocyclotomicGalois p K (OrbitHom.rep f)
        (unitQuotient p (fixedUnitInclusion p K B u)) := rfl

/-- The genuine cover pullback maps the entire source lattice into the target lattice. -/
theorem galois_image_lattice {A B : OrbitObj (PAdicGalois.GK p K)} (f : A ⟶ B)
    (x : Cocyclotomic p) (hx : x ∈ fixedUnitLattice p K B) :
    cocyclotomicGalois p K (OrbitHom.rep f) x ∈ fixedUnitLattice p K A := by
  obtain ⟨u, rfl⟩ := (mem_fixedUnitLattice p K B x).mp hx
  exact (mem_fixedUnitLattice p K A _).mpr
    ⟨fixedUnitPullback p K f u, fixedUnitPullback_ambient p K f u⟩

/-- Every actual unit quotient class occurs in an actual open-subgroup lattice.
The source stage system covers the whole cocyclotomic object. -/
theorem exists_fixedUnitLattice (x : Cocyclotomic p) :
    ∃ A : OrbitObj (PAdicGalois.GK p K), x ∈ fixedUnitLattice p K A := by
  induction x using QuotientAddGroup.induction_on with
  | H u =>
    haveI : Algebra.IsAlgebraic K (PadicAlgCl p) :=
      Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (A := PadicAlgCl p) K
    let A : OrbitObj (PAdicGalois.GK p K) :=
      ⟨MulAction.stabilizer (PAdicGalois.GK p K) (u.val.toMul : PadicAlgCl p),
        stabilizer_isOpen_of_isIntegral (u.val.toMul : PadicAlgCl p)⟩
    let v : FixedUnits p K A :=
      ⟨⟨u.val, ⟨by change PAdicGalois.ord p u.val ∈ PAdicGalois.gammaQ; rw [u.property]; exact AddSubgroup.zero_mem _, by
        intro σ hσ
        apply Additive.toMul.injective
        apply Units.ext
        exact hσ⟩⟩, Subtype.ext u.property⟩
    exact ⟨A, (mem_fixedUnitLattice p K A _).mpr ⟨v, rfl⟩⟩

/-- Algebraic portion of source Ism, on the ACTUAL cocyclotomic group and
EVERY actual open-subgroup prequotient lattice. Ind-topological continuity
and the compact group topology have not been supplied by this definition. -/
def algebraicIsm : AddSubgroup (AddAut (Cocyclotomic p)) where
  carrier := {e | (∀ (σ : PAdicGalois.GK p K) x,
      e (cocyclotomicGalois p K σ x) = cocyclotomicGalois p K σ (e x)) ∧
    ∀ A x, e x ∈ fixedUnitLattice p K A ↔ x ∈ fixedUnitLattice p K A}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  add_mem' := by
    rintro e f ⟨he, heL⟩ ⟨hf, hfL⟩
    constructor
    · intro σ x
      exact (congrArg e (hf σ x)).trans (he σ (f x))
    · intro A x
      exact (heL A (f x)).trans (hfL A x)
  neg_mem' := by
    rintro e ⟨he, heL⟩
    constructor
    · intro σ x
      apply e.injective
      change e (e.symm (cocyclotomicGalois p K σ x)) =
        e (cocyclotomicGalois p K σ (e.symm x))
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    · intro A x
      exact (heL A (e.symm x)).symm.trans (by rw [e.apply_symm_apply])

/-- Every original stage lattice is retained under each algebraic source isometry. -/
theorem algebraicIsm_lattice (e : algebraicIsm p K) (A : OrbitObj (PAdicGalois.GK p K))
    (x : Cocyclotomic p) : e.val x ∈ fixedUnitLattice p K A ↔ x ∈ fixedUnitLattice p K A :=
  e.property.2 A x

end Iut.SourceFaithful.ActualCocyclotomicUnitLattices
