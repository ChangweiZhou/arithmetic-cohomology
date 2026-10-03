module

public import RequestProject.SerreLambda.RegularSequenceExt
public import RequestProject.SerreLambda.RegularSequenceTopHom
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The actual top Ext generator of the regular-equation quotient

The comparison is induced by the actual top differential and the Yoneda
product of all the retained short exact resolution rows. Its kernel is proved
to be the actual Hom coboundaries. Only then is the actual Ext group identified
with B/I. Equation-change naturality and the conormal orientation comparison
remain separate requirements for gluing.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u

variable {B : Type u} [CommRing B] {n : ℕ}

/-- The actual top differential identifies top cochains with maps from the
actual final syzygy, before forming any Ext class. -/
def equationTopSyzygyHomEquiv (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    EquationHomTerm B (n + 1) (n + 1) ≃ₗ[B]
      (equationSyzygy f (n + 1) ⟶ ModuleCat.of B B) :=
  (equationTopImageEquiv f hf).symm.dualMap.trans
    (ModuleCat.homLinearEquiv (R := B) (S := B)
      (M := ModuleCat.of B (EquationImage f n)) (N := ModuleCat.of B B)).symm

/-- An actual top cochain gives an actual categorical Ext class. -/
def equationTopExtMap (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    EquationHomTerm B (n + 1) (n + 1) →ₗ[B]
      Ext (equationSyzygy f 0) (ModuleCat.of B B) (n + 1) :=
  (equationExtensionMap f hf (n + 1) (ModuleCat.of B B)).comp
    (equationTopSyzygyHomEquiv f hf).toLinearMap

theorem equationTopExtMap_surjective (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) : Function.Surjective (equationTopExtMap f hf) :=
  (equationExtensionMap_surjective f hf n _).comp
    (equationTopSyzygyHomEquiv f hf).surjective

/-- The top Ext relation is exactly the actual penultimate Hom boundary,
proved by the retained-row Yoneda kernel calculation. -/
theorem equationTopExtMap_eq_zero_iff (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f)
    (φ : EquationHomTerm B (n + 1) (n + 1)) :
    equationTopExtMap f hf φ = 0 ↔
      ∃ ψ : EquationHomTerm B (n + 1) n, equationHomDifferential f n ψ = φ := by
  change equationExtensionMap f hf (n + 1) (ModuleCat.of B B)
    (equationTopSyzygyHomEquiv f hf φ) = 0 ↔ _
  rw [equationExtensionMap_eq_zero_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.hom, ?_⟩
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun g => g (equationTopImageEquiv f hf x)) hψ
    change ψ.hom (equationTopImageEquiv f hf x).val =
      φ ((equationTopImageEquiv f hf).symm (equationTopImageEquiv f hf x)) at hx
    rw [LinearEquiv.symm_apply_apply] at hx
    exact hx
  · rintro ⟨ψ, hψ⟩
    refine ⟨ModuleCat.ofHom ψ, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ψ z.val = φ ((equationTopImageEquiv f hf).symm z)
    have hz := LinearMap.congr_fun hψ ((equationTopImageEquiv f hf).symm z)
    change ψ (equationDifferential f n ((equationTopImageEquiv f hf).symm z)) = _ at hz
    have he : equationDifferential f n ((equationTopImageEquiv f hf).symm z) = z.val :=
      congrArg Subtype.val ((equationTopImageEquiv f hf).apply_symm_apply z)
    rw [he] at hz
    exact hz

theorem equationTopExtMap_ker (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    LinearMap.ker (equationTopExtMap f hf) = LinearMap.range (equationHomDifferential f n) := by
  ext φ
  exact equationTopExtMap_eq_zero_iff f hf φ

/-- The induced comparison from the actual top Hom quotient to actual Ext
is an isomorphism, by the proved surjectivity and kernel statement. -/
def equationTopHomExtEquiv (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    EquationTopHomQuotient f ≃ₗ[B]
      Ext (equationSyzygy f 0) (ModuleCat.of B B) (n + 1) :=
  (Submodule.quotEquivOfEq _ _ (equationTopExtMap_ker f hf).symm).trans
    ((equationTopExtMap f hf).quotKerEquivOfSurjective (equationTopExtMap_surjective f hf))

@[simp] theorem equationTopHomExtEquiv_mk (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f)
    (φ : EquationHomTerm B (n + 1) (n + 1)) :
    equationTopHomExtEquiv f hf (Submodule.Quotient.mk φ) = equationTopExtMap f hf φ := rfl

/-- Actual categorical top Ext, identified with the actual equation quotient
through the constructed comparison, not by defining Ext to be that quotient. -/
def equationTopExtQuotientEquiv (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) (n + 1) ≃ₗ[B]
      B ⧸ Ideal.span (Set.range f) :=
  (equationTopHomExtEquiv f hf).symm.trans (equationTopHomQuotientEquiv f)

@[simp] theorem equationTopExtQuotientEquiv_map (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f)
    (φ : EquationHomTerm B (n + 1) (n + 1)) :
    equationTopExtQuotientEquiv f hf (equationTopExtMap f hf φ) =
      Ideal.Quotient.mk (Ideal.span (Set.range f)) (φ (equationTopGenerator B (n + 1))) := by
  change equationTopHomQuotientEquiv f
    ((equationTopHomExtEquiv f hf).symm (equationTopExtMap f hf φ)) = _
  rw [← equationTopHomExtEquiv_mk, LinearEquiv.symm_apply_apply,
    equationTopHomQuotientEquiv_mk]

/-- The generator is the Yoneda class of the explicitly normalized actual
top cochain. Its convention is the recorded recursive generator order. -/
def equationTopExtGenerator (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) (n + 1) :=
  equationTopExtMap f hf ((equationTopHomEquiv B (n + 1)).symm 1)

@[simp] theorem equationTopExtGenerator_normalization (f : Fin (n + 1) → B)
    (hf : RegularEquationFamily (n + 1) f) :
    equationTopExtQuotientEquiv f hf (equationTopExtGenerator f hf) = 1 := by
  rw [equationTopExtGenerator, equationTopExtQuotientEquiv_map]
  change Ideal.Quotient.mk (Ideal.span (Set.range f))
    (equationTopHomEquiv B (n + 1) ((equationTopHomEquiv B (n + 1)).symm 1)) = 1
  rw [LinearEquiv.apply_symm_apply, map_one]

end ArithCoh.SerreLambda
