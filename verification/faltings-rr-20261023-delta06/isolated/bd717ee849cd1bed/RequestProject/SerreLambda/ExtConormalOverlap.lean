module

public import RequestProject.SerreLambda.ExtConormalComparison
public import RequestProject.SerreLambda.ExtEquationChangeConormalTransition
public import RequestProject.SerreLambda.ExtEquationChangeFundamentalClass

/-! Agreement of the actual Ext-to-conormal maps for two regular equation
presentations of one actual ideal. All source and target identifications use
the given ideal equalities and the genuine quotient action. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

universe u
variable {B : Type u} [CommRing B] {n : ℕ}

/-- The canonical identification of the actual equation quotient with a
specified equal quotient. -/
def equationQuotientIdealIso (f : Fin n → B) (I : Ideal B)
    (hI : familyIdeal f = I) :
    equationSyzygy f 0 ≅ ModuleCat.of B (B ⧸ I) := by
  subst I
  exact Iso.refl _

@[simp] theorem equationQuotientIdealIso_hom_mk (f : Fin n → B) (I : Ideal B)
    (hI : familyIdeal f = I) (b : B) :
    (equationQuotientIdealIso f I hI).hom (Ideal.Quotient.mk (familyIdeal f) b) =
      Ideal.Quotient.mk I b := by
  subst I
  rfl

@[simp] theorem equationQuotientIdealIso_inv_mk (f : Fin n → B) (I : Ideal B)
    (hI : familyIdeal f = I) (b : B) :
    (equationQuotientIdealIso f I hI).inv (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mk (familyIdeal f) b := by
  subst I
  rfl

/-- The generator is pulled back along the actual quotient identification. -/
def equationExtGeneratorAtIdeal (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n :=
  (Ext.mk₀ (equationQuotientIdealIso f I hI).inv).comp
    (equationExtTopGenerator f hf) (zero_add n)

/-- The actual scalar coordinate on a common quotient. -/
def equationExtQuotientAtIdeal (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    letI := quotientExtModule I (ModuleCat.of B B) n
    Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n ≃ₗ[B ⧸ I] B ⧸ I := by
  subst I
  exact equationExtTopQuotientLinearEquiv f hf

/-- The local comparison, transported only along the actual ideal equality. -/
def equationExtConormalAtIdeal (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    letI := quotientExtModule I (ModuleCat.of B B) n
    Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n ≃ₗ[B ⧸ I]
      Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent) := by
  subst I
  exact equationExtConormalEquiv f hf

@[simp] theorem equationExtQuotientAtIdeal_generator (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hI : familyIdeal f = I) :
    equationExtQuotientAtIdeal f hf I hI (equationExtGeneratorAtIdeal f hf I hI) = 1 := by
  subst I
  change equationExtTopQuotientEquiv f hf
    ((Ext.mk₀ (𝟙 (equationSyzygy f 0))).comp
      (equationExtTopGenerator f hf) (zero_add n)) = 1
  rw [Ext.mk₀_id_comp, equationExtTopGenerator_normalization]

/-- The comparison retains the actual adapter orientation on the common ideal. -/
theorem equationExtConormalAtIdeal_generator (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hI : familyIdeal f = I) :
    equationExtConormalAtIdeal f hf I hI (equationExtGeneratorAtIdeal f hf I hI) =
      (-1 : B ⧸ I) ^ (n * (n - 1) / 2) •
        normalizedDualGenerator (regularConormalBasisOfIdeal f hf I hI) := by
  subst I
  change equationExtConormalEquiv f hf
    ((Ext.mk₀ (𝟙 (equationSyzygy f 0))).comp
      (equationExtTopGenerator f hf) (zero_add n)) = _
  rw [Ext.mk₀_id_comp]
  exact equationExtConormalEquiv_generator f hf

/-- The concrete matrix quotient map becomes the identity on the common
actual quotient. Its action is checked on actual residue classes. -/
theorem equationQuotientIdealIso_matrix (f g : Fin n → B) (I : Ideal B)
    (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    (equationQuotientIdealIso g I hgI).inv ≫ equationQuotientMap f g a ha =
      (equationQuotientIdealIso f I hfI).inv := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  change equationQuotientMap f g a ha
    ((equationQuotientIdealIso g I hgI).inv (Ideal.Quotient.mk I b)) = _
  rw [equationQuotientIdealIso_inv_mk, equationQuotientIdealIso_inv_mk]
  rfl

/-- Actual Yoneda generators on one quotient obey the proved matrix law. -/
theorem equationExtGeneratorAtIdeal_matrix (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    equationExtGeneratorAtIdeal f hf I hfI = a.det • equationExtGeneratorAtIdeal g hg I hgI := by
  have h := congrArg (fun e => (Ext.mk₀ (equationQuotientIdealIso g I hgI).inv).comp e
      (zero_add n)) (equationExtTopGenerator_matrix f g a ha hf hg)
  dsimp only at h
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    equationQuotientIdealIso_matrix f g I hfI hgI a ha, Ext.comp_smul] at h
  exact h

/-- The two concrete local comparisons agree on their actual common Ext
module. No overlap-comparison equality is a hypothesis. -/
theorem equationExtConormalAtIdeal_independent_of_matrix (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    equationExtConormalAtIdeal f hf I hfI = equationExtConormalAtIdeal g hg I hgI := by
  letI := quotientExtModule I (ModuleCat.of B B) n
  have hgen : equationExtGeneratorAtIdeal f hf I hfI =
      Ideal.Quotient.mk I a.det • equationExtGeneratorAtIdeal g hg I hgI :=
    equationExtGeneratorAtIdeal_matrix f g hf hg I hfI hgI a ha
  have hcmp : equationExtConormalAtIdeal f hf I hfI (equationExtGeneratorAtIdeal f hf I hfI) =
      equationExtConormalAtIdeal g hg I hgI (equationExtGeneratorAtIdeal f hf I hfI) := by
    rw [equationExtConormalAtIdeal_generator]
    rw [hgen, map_smul, equationExtConormalAtIdeal_generator]
    rw [smul_comm]
    congr 1
    exact normalizedDualGenerator_equations f g hf hg I hfI hgI a ha
  apply LinearEquiv.ext
  intro x
  let c := equationExtQuotientAtIdeal f hf I hfI x
  have hx : x = c • equationExtGeneratorAtIdeal f hf I hfI := by
    apply (equationExtQuotientAtIdeal f hf I hfI).injective
    rw [map_smul, equationExtQuotientAtIdeal_generator]
    simp [c]
  rw [hx, map_smul, map_smul, hcmp]

/-- Equality of actual equation ideals supplies the needed matrix; it is not
an additional datum of the overlap comparison. -/
theorem equationExtConormalAtIdeal_independent (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I) :
    equationExtConormalAtIdeal f hf I hfI = equationExtConormalAtIdeal g hg I hgI := by
  classical
  have hm (i : Fin n) : g i ∈ familyIdeal f := by
    rw [hfI, ← hgI]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hex (i : Fin n) : ∃ a : Fin n → B, ∑ j, a j * f j = g i := by
    simpa only [smul_eq_mul] using
      (Submodule.mem_span_range_iff_exists_fun B).mp (hm i)
  choose a ha using hex
  exact equationExtConormalAtIdeal_independent_of_matrix f g hf hg I hfI hgI a
    (fun i => (ha i).symm)

end ArithCoh.SerreLambda
