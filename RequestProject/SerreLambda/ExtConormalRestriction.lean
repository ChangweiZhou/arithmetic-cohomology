module

public import RequestProject.SerreLambda.ExtConormalComparison
public import RequestProject.SerreLambda.EquationExtRestriction
public import RequestProject.SerreLambda.ExtEquationChangeConormalRestriction

/-! The full restriction square for the actual local Ext/conormal comparison.
The Ext map is the actual exact-functor map. The dual-conormal map is certified
against the actual map on I/I² by its every-wedge evaluation theorem. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

/-- Ambient scalars act through the genuine quotient on the comparison. -/
theorem equationExtConormalEquiv_smul_ambient {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) (r : B)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    equationExtConormalEquiv f hf (r • e) =
      Ideal.Quotient.mk (familyIdeal f) r • equationExtConormalEquiv f hf e := by
  letI : Module (B ⧸ familyIdeal f)
      (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
    quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
  exact (equationExtConormalEquiv f hf).map_smul (Ideal.Quotient.mk (familyIdeal f) r) e

/-- The actual comparison commutes with every flat coefficient restriction,
for every Ext class and in every codimension. -/
theorem equationExtConormalEquiv_restriction (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    equationExtConormalEquiv (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
        (equationExtRestriction ρ hρ f e) =
      equationConormalDualCoeffMap ρ f hf (equationFamily_regular_of_flat ρ hρ f hf)
        (equationExtConormalEquiv f hf e) := by
  obtain ⟨r, rfl⟩ := equationExtTopGenerator_smul_surjective f hf e
  rw [equationExtRestriction_smul, equationExtRestriction_generator,
    equationExtConormalEquiv_smul_ambient, equationExtConormalEquiv_smul_ambient,
    equationExtConormalEquiv_generator, equationExtConormalEquiv_generator,
    map_smulₛₗ, map_smulₛₗ, equationConormalDualCoeffMap_generator]
  simp

end ArithCoh.SerreLambda
