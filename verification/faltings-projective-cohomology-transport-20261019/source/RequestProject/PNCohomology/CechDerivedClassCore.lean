module

public import RequestProject.PNCohomology.CechInjectiveResolutionCore
public import RequestProject.PNCohomology.ExtResolutionClassCore

/-! Original positive Cech-to-Ext comparison declarations on the existing resolution and cochains.
Verification status is recorded by source-bound receipts under verification/.
This cut does not assert smart-truncation exactness, finite models or signed determinant coherence. -/

@[expose] public section
noncomputable section
universe u u'
namespace ArithCoh.CechRes
open CategoryTheory Limits Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
variable {X : TopCat.{u}}
variable {ι : Type u'} [LinearOrder ι] [Fintype ι] (O : OpenSys X ι)
variable [EnoughInjectives (Sh X)]
variable [HasExt.{u} (Sh X)] (hcov : O.O ∅ ≤ ⨆ i, O.O {i})

omit [EnoughInjectives (Sh X)] [HasExt.{u} (Sh X)] in
lemma dK_comp_eq_zero {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F)
    (hdc : (sys F O).d (toCoch O (m + 2) g) = 0) : dK O (m + 2) ≫ g = 0 := by
  apply toCoch_injective O (m + 3)
  rw [toCoch_d, hdc]
  funext J; simp [toCoch]

/-- The class of a morphism-level Čech cocycle. -/
def cechClassHom {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F) (hg : dK O (m + 2) ≫ g = 0) :
    F.H' (m + 1) (O.O ∅) :=
  (Ext.mk₀ (k0Iso O).hom).comp
    (ExtRes.extMap (K O) (dK O) (dK_dK O) (epi_π O hcov) m g hg) (zero_add _)

/-- **The Čech-to-derived comparison map**: a Čech cocycle of `F` of cardinality `m + 2` (Čech
degree `m + 1`) defines a class in Mathlib's sheaf cohomology `H^{m+1}(O ∅, F)`. -/
def cechClass {F : Sh X} (m : ℕ) (c : (sys F O).Cochain) (hc : (sys F O).Conc (m + 2) c)
    (hdc : (sys F O).d c = 0) : F.H' (m + 1) (O.O ∅) :=
  cechClassHom O hcov m (toCoch_surjective O (m + 2) c hc).choose
    (dK_comp_eq_zero O m _ (by rw [(toCoch_surjective O (m + 2) c hc).choose_spec, hdc]))

lemma cechClass_toCoch {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F) (hc) (hdc) :
    cechClass O hcov m (toCoch O (m + 2) g) hc hdc =
      cechClassHom O hcov m g (dK_comp_eq_zero O m g hdc) := by
  have h := toCoch_injective O (m + 2) (toCoch_surjective O (m + 2) _ hc).choose_spec
  unfold cechClass
  congr 1

end ArithCoh.CechRes
