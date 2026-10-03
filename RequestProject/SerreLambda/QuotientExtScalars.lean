module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The genuine quotient-ring action on actual Ext

The equation ideal annihilates Ext with first argument B/I because it already
annihilates the identity of B/I. The quotient scalar action is descended from
the actual ambient-ring action, not transported from a chosen rank-one
equivalence. This is the scalar structure needed for the conormal comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

universe u

variable {B : Type u} [CommRing B] (I : Ideal B) (T : ModuleCat B) (q : ℕ)

/-- An element of the actual quotient ideal kills every actual Ext class by
precomposition with its zero scalar identity map on the first argument. -/
theorem quotientExt_smul_eq_zero_of_mem (r : B) (hr : r ∈ I)
    (e : Ext (ModuleCat.of B (B ⧸ I)) T q) : r • e = 0 := by
  have hid : r • (𝟙 (ModuleCat.of B (B ⧸ I))) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Ideal.Quotient.mk I r * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  calc
    r • e = (r • Ext.mk₀ (𝟙 _)).comp e (zero_add q) := by
      rw [Ext.smul_comp, Ext.mk₀_id_comp]
    _ = (Ext.mk₀ (r • 𝟙 _)).comp e (zero_add q) := by rw [Ext.mk₀_smul]
    _ = 0 := by rw [hid, Ext.mk₀_zero, Ext.zero_comp]

theorem quotientExt_isTorsionByIdeal :
    Module.IsTorsionBySet B (Ext (ModuleCat.of B (B ⧸ I)) T q) I :=
  fun e r => quotientExt_smul_eq_zero_of_mem I T q r r.property e

/-- The quotient action is the standard descent of the original scalar
action through the proved annihilating ideal. It is kept explicit. -/
def quotientExtModule : Module (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) T q) :=
  (quotientExt_isTorsionByIdeal I T q).module

@[simp] theorem quotientExt_mk_smul (r : B)
    (e : Ext (ModuleCat.of B (B ⧸ I)) T q) :
    letI := quotientExtModule I T q
    Ideal.Quotient.mk I r • e = r • e := rfl

/-- Compatibility with the original ambient-ring scalar action is proved
by the standard quotient construction, not supplied as a new assumption. -/
theorem quotientExt_isScalarTower :
    letI := quotientExtModule I T q
    IsScalarTower B (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) T q) :=
  (quotientExt_isTorsionByIdeal I T q).isScalarTower

end ArithCoh.SerreLambda
