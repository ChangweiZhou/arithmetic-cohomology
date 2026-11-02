module

public import RequestProject.SerreLambda.ExtSheafCoefficientRestriction
public import RequestProject.SerreLambda.ExtConormalOverlap

/-! Actual Ext restriction and comparison on specified geometric ideals.
Only the proved equalities of the equation ideals transport the modules;
the restriction itself remains the genuine exact-functor map. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

variable {B S : Type} [CommRing B] [CommRing S] {n : ℕ}

/-- Genuine categorical Ext with the descended quotient action. -/
def idealTopExtModule (I : Ideal B) (n : ℕ) : ModuleCat.{0} (B ⧸ I) := by
  letI : Module (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :=
    quotientExtModule I (ModuleCat.of B B) n
  exact ModuleCat.of (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n)

/-- The actual dual determinant of the specified conormal ideal. -/
def idealDualConormalModule (I : Ideal B) (n : ℕ) : ModuleCat.{0} (B ⧸ I) :=
  ModuleCat.of (B ⧸ I) (Module.Dual (B ⧸ I) (⋀[B ⧸ I]^n I.Cotangent))

/-- Containment is derived from the two actual equation-ideal equalities. -/
theorem equationIdeals_coefficient_le (ρ : B →+* S) (f : Fin n → B)
    (I : Ideal B) (J : Ideal S) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) : I ≤ J.comap ρ := by
  subst I; subst J
  exact equationIdealCoeff_le ρ f

/-- The same original restriction map with actual geometric quotient endpoints. -/
def equationExtQuotientRestrictionAtIdeal (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (I : Ideal B) (J : Ideal S)
    (hfI : familyIdeal f = I) (hfJ : familyIdeal (ρ ∘ f) = J) :
    idealTopExtModule I n →ₛₗ[Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ)] idealTopExtModule J n := by
  subst I; subst J
  exact equationExtQuotientRestriction ρ hρ f

/-- The actual comparison at a specified ideal, with its genuine scalar action. -/
def equationExtConormalModuleIsoAtIdeal (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I) :
    idealTopExtModule I n ≅ idealDualConormalModule I n :=
  (equationExtConormalAtIdeal f hf I hfI).toModuleIso

/-- The genuine equation-independent comparison of actual module sheaves. -/
def equationExtConormalTildeIsoAtIdeal (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I) :
    tilde (R := CommRingCat.of (B ⧸ I)) (idealTopExtModule I n) ≅ tilde (R := CommRingCat.of (B ⧸ I)) (idealDualConormalModule I n) :=
  (tilde.functor (CommRingCat.of (B ⧸ I))).mapIso
    (equationExtConormalModuleIsoAtIdeal f hf I hfI)

/-- Equation changes do not alter this comparison on the same actual Ext sheaf. -/
theorem equationExtConormalTildeIsoAtIdeal_independent (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I) :
    equationExtConormalTildeIsoAtIdeal f hf I hfI =
      equationExtConormalTildeIsoAtIdeal g hg I hgI := by
  unfold equationExtConormalTildeIsoAtIdeal equationExtConormalModuleIsoAtIdeal
  rw [equationExtConormalAtIdeal_independent f g hf hg I hfI hgI]

/-- Restriction of the independently defined actual Ext sheaf at equal ideals. -/
def equationExtTildeRestrictionAtIdeal (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (I : Ideal B) (J : Ideal S)
    (hfI : familyIdeal f = I) (hfJ : familyIdeal (ρ ∘ f) = J) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ))))).obj
        (tilde (R := CommRingCat.of (B ⧸ I)) (idealTopExtModule I n)) ⟶ tilde (R := CommRingCat.of (S ⧸ J)) (idealTopExtModule J n) :=
  affineTildeCoefficientMap
    (CommRingCat.ofHom (Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ)))
    (ModuleCat.semilinearMapAddEquiv _ _ _
      (equationExtQuotientRestrictionAtIdeal ρ hρ f I J hfI hfJ))

/-- Actual dual conormal restriction, transported only through ideal equalities. -/
def equationDualConormalRestrictionAtIdeal (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) (I : Ideal B) (J : Ideal S)
    (hfI : familyIdeal f = I) (hfJ : familyIdeal (ρ ∘ f) = J) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ))))).obj
        (tilde (R := CommRingCat.of (B ⧸ I)) (idealDualConormalModule I n)) ⟶ tilde (R := CommRingCat.of (S ⧸ J)) (idealDualConormalModule J n) := by
  subst I; subst J
  exact equationConormalDualTildeRestriction ρ f hf (equationFamily_regular_of_flat ρ hρ f hf)

/-- The actual Ext/dual-conormal square on two specified geometric ideals. -/
theorem equationExtConormalTildeIsoAtIdeal_restriction
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (J : Ideal S) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ))))).map
        (equationExtConormalTildeIsoAtIdeal f hf I hfI).hom ≫
      equationDualConormalRestrictionAtIdeal ρ hρ f hf I J hfI hfJ =
    equationExtTildeRestrictionAtIdeal ρ hρ f I J hfI hfJ ≫
      (equationExtConormalTildeIsoAtIdeal (ρ ∘ f)
        (equationFamily_regular_of_flat ρ hρ f hf) J hfJ).hom := by
  subst I; subst J
  exact equationExtConormalTildeIso_restriction ρ hρ f hf

end ArithCoh.SerreLambda
