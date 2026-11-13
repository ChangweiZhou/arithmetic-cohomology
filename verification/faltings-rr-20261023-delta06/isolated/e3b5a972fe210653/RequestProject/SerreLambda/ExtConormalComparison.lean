module

public import RequestProject.SerreLambda.RegularSequenceAllCodimensions
public import RequestProject.SerreLambda.QuotientExtScalars
public import RequestProject.SerreLambda.DualConormalFrame
public import RequestProject.SerreLambda.ExtEquationChangeOrientation
public import RequestProject.SerreLambda.RegularSequenceAllCodimensionsContinuation

/-! The actual quotient-linear local Ext comparison with the dual conormal
exterior power. Its orientation is certified against the actual exterior
adapter on cochain representatives, including the retained reversal sign. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

universe u
variable {B : Type u} [CommRing B]

/-- The existing actual Ext comparison respects the genuine quotient action
obtained by descending the ambient-ring action through its annihilating ideal. -/
def equationExtTopQuotientLinearEquiv {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    letI : Module (B ⧸ familyIdeal f) (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
      quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
    Ext (equationSyzygy f 0) (ModuleCat.of B B) n ≃ₗ[B ⧸ familyIdeal f]
      B ⧸ familyIdeal f := by
  letI : Module (B ⧸ familyIdeal f) (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
      quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
  refine { (equationExtTopQuotientEquiv f hf).toAddEquiv with map_smul' := ?_ }
  intro a x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (equationExtTopQuotientEquiv f hf).map_smul b x

/-- The explicit orientation unit furnished by the proved recursive adapter. -/
def equationOrientationUnit (A : Type*) [CommRing A] (n : ℕ) : Aˣ :=
  (-1 : Aˣ) ^ (n * (n - 1) / 2)

@[simp] theorem equationOrientationUnit_val (A : Type*) [CommRing A] (n : ℕ) :
    (equationOrientationUnit A n : A) = (-1 : A) ^ (n * (n - 1) / 2) := by
  simp [equationOrientationUnit]

/-- Actual top Ext to the actual dual conormal determinant, linear over the
actual quotient ring. The comparison's cochain formula is proved below. -/
def equationExtConormalEquiv {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    letI : Module (B ⧸ familyIdeal f) (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
      quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
    Ext (equationSyzygy f 0) (ModuleCat.of B B) n ≃ₗ[B ⧸ familyIdeal f]
      Module.Dual (B ⧸ familyIdeal f)
        (⋀[B ⧸ familyIdeal f]^n (familyIdeal f).Cotangent) := by
  letI : Module (B ⧸ familyIdeal f) (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
      quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
  exact (equationExtTopQuotientLinearEquiv f hf).trans
    ((LinearEquiv.smulOfUnit (M := B ⧸ familyIdeal f)
      (equationOrientationUnit (B ⧸ familyIdeal f) n)).trans
      (dualDeterminantFrame (regularConormalBasis f hf)).symm)

/-- The literal coordinate formula fixes the quotient and the sign. -/
theorem equationExtConormalEquiv_coordinate {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    dualDeterminantFrame (regularConormalBasis f hf) (equationExtConormalEquiv f hf e) =
      (-1 : B ⧸ familyIdeal f) ^ (n * (n - 1) / 2) * equationExtTopQuotientEquiv f hf e := by
  change dualDeterminantFrame (regularConormalBasis f hf)
      ((dualDeterminantFrame (regularConormalBasis f hf)).symm
        ((equationOrientationUnit (B ⧸ familyIdeal f) n : B ⧸ familyIdeal f) •
          equationExtTopQuotientEquiv f hf e)) = _
  rw [LinearEquiv.apply_symm_apply, equationOrientationUnit_val]
  rfl

/-- The recorded Ext generator carries the reversal factor when evaluated
against the increasing-order conormal wedge. -/
theorem equationExtConormalEquiv_generator {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    equationExtConormalEquiv f hf (equationExtTopGenerator f hf) =
      (-1 : B ⧸ familyIdeal f) ^ (n * (n - 1) / 2) •
        normalizedDualGenerator (regularConormalBasis f hf) := by
  apply (dualDeterminantFrame (regularConormalBasis f hf)).injective
  rw [equationExtConormalEquiv_coordinate, equationExtTopGenerator_normalization,
    map_smul, dualDeterminantFrame_normalizedDualGenerator]
  simp

/-- The inverse actual exterior adapter carries the ordered wedge to the
signed original top vector. This derives the functional orientation. -/
theorem equationExteriorEquiv_symm_ordered (n : ℕ) :
    (equationExteriorEquiv B n n).symm
      (exteriorPower.ιMulti B n (Pi.basisFun B (Fin n))) =
        (-1 : B) ^ (n * (n - 1) / 2) • equationTopGenerator B n := by
  apply (equationExteriorEquiv B n n).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti B n (Pi.basisFun B (Fin n)) =
    (-1 : B) ^ (n * (n - 1) / 2) •
      (equationExteriorEquiv B n n (equationTopGenerator B n) : ExteriorAlgebra B (Fin n → B))
  rw [equationExteriorEquiv_top, smul_smul, ← mul_pow]
  simp

/-- The scalar is computed by transporting the actual cochain through the
proved adapter and evaluating the actual increasing-order wedge. -/
theorem equationTopCochain_ordered_value (n : ℕ) (φ : EquationHomTerm B n n) :
    φ ((equationExteriorEquiv B n n).symm
      (exteriorPower.ιMulti B n (Pi.basisFun B (Fin n)))) =
        (-1 : B) ^ (n * (n - 1) / 2) * φ (equationTopGenerator B n) := by
  rw [equationExteriorEquiv_symm_ordered, map_smul]
  rfl

/-- Actual positive-codimension cochain-to-Ext representatives have precisely
the comparison induced by the actual exterior adapter and quotient map.
This prevents the local equivalence from being an arbitrary rank-one choice. -/
theorem equationExtConormalEquiv_topExtMap {k : ℕ} (f : Fin (k + 1) → B)
    (hf : RegularEquationFamily (k + 1) f)
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    equationExtConormalEquiv f hf (equationTopExtMap f hf φ) =
      Ideal.Quotient.mk (familyIdeal f)
        (φ ((equationExteriorEquiv B (k + 1) (k + 1)).symm
          (exteriorPower.ιMulti B (k + 1) (Pi.basisFun B (Fin (k + 1)))))) •
        normalizedDualGenerator (regularConormalBasis f hf) := by
  apply (dualDeterminantFrame (regularConormalBasis f hf)).injective
  rw [equationExtConormalEquiv_coordinate]
  change (-1 : B ⧸ familyIdeal f) ^ ((k + 1) * ((k + 1) - 1) / 2) *
      equationTopExtQuotientEquiv f hf (equationTopExtMap f hf φ) = _
  rw [equationTopExtQuotientEquiv_map, map_smul,
    dualDeterminantFrame_normalizedDualGenerator, equationTopCochain_ordered_value]
  simp

end ArithCoh.SerreLambda
