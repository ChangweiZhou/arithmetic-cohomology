module

public import RequestProject.Archimedean.AffineComplexPoint
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Genuine complex points of an affine open

The scalar structure on `Γ(X,U)` is constructed from the given morphism to
`Spec ℂ`. Points are genuine scheme morphisms over this same base. Their
analytic topology is induced by evaluation of sections into the usual complex
numbers. It is not the Zariski topology of `X` or of `U`.

This module constructs the point/section-algebra homeomorphism. No manifold,
chart, dimension, gluing, or analytic compactness assertion is made.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens)

/-- The actual scalar map induced by the structure morphism on the open. -/
def affineSectionScalarMap : CommRingCat.of ℂ ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U (by simp)

/-- The scalar structure is exactly the one induced by `affineSectionScalarMap`. -/
def affineSectionAlgebra : Algebra ℂ Γ(X, U) :=
  (affineSectionScalarMap f U).hom.toAlgebra

/-- Algebra points with the scalar map fixed explicitly by the geometric morphism. -/
abbrev AffineSectionComplexPoint : Type :=
  @AffineComplexPoint Γ(X, U) inferInstance (affineSectionAlgebra f U)

/-- The spectrum of the actual section scalar map is the actual structure morphism. -/
theorem spec_affineSectionScalarMap (hU : IsAffineOpen U) :
    Spec.map (affineSectionScalarMap f U) = hU.fromSpec ≫ f := by
  rw [affineSectionScalarMap, Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec f
      (isAffineOpen_top (Spec (CommRingCat.of ℂ))) hU (by simp))

/-- Genuine `Spec ℂ`-valued points of the open, over the prescribed complex base. -/
def AffineSchemePoint : Type :=
  {p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme //
    p ≫ U.ι ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))}

variable {U}

/-- The ring map obtained by full faithfulness of `Spec`, on the actual affine open. -/
def affinePointSectionHom (hU : IsAffineOpen U)
    (p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) :
    Γ(X, U) ⟶ CommRingCat.of ℂ :=
  Spec.homEquiv (p ≫ hU.isoSpec.hom)

@[simp] theorem spec_affinePointSectionHom (hU : IsAffineOpen U)
    (p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) :
    Spec.map (affinePointSectionHom hU p) = p ≫ hU.isoSpec.hom :=
  Spec.map_preimage _

@[simp] theorem affinePointSectionHom_spec (hU : IsAffineOpen U)
    (φ : Γ(X, U) ⟶ CommRingCat.of ℂ) :
    affinePointSectionHom hU (Spec.map φ ≫ hU.isoSpec.inv) = φ := by
  change Spec.preimage ((Spec.map φ ≫ hU.isoSpec.inv) ≫ hU.isoSpec.hom) = φ
  simp

/-- The `Spec` preimage is precisely pullback of sections followed by evaluation on `Spec ℂ`. -/
theorem affinePointSectionHom_eq_appTop (hU : IsAffineOpen U)
    (p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) :
    affinePointSectionHom hU p =
      U.topIso.inv ≫ p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
  have hn := Scheme.ΓSpecIso_naturality (affinePointSectionHom hU p)
  rw [spec_affinePointSectionHom, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at hn
  apply (cancel_epi (Scheme.ΓSpecIso Γ(X, U)).hom).1
  simpa only [Category.assoc] using hn.symm

/-- The geometric equation over the base is the scalar-composition equation. -/
theorem affinePoint_over_iff_sectionHom (hU : IsAffineOpen U)
    (p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) :
    p ≫ U.ι ≫ f = 𝟙 (Spec (CommRingCat.of ℂ)) ↔
      affineSectionScalarMap f U ≫ affinePointSectionHom hU p =
        𝟙 (CommRingCat.of ℂ) := by
  rw [← Spec.map_eq_id, Spec.map_comp, spec_affinePointSectionHom,
    spec_affineSectionScalarMap f U hU]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]

/-- In this precise scalar structure, the geometric equation is exactly `AlgHom.commutes`. -/
theorem affinePoint_over_iff_commutes (hU : IsAffineOpen U)
    (p : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) :
    letI := affineSectionAlgebra f U
    p ≫ U.ι ≫ f = 𝟙 (Spec (CommRingCat.of ℂ)) ↔
      ∀ c : ℂ, (affinePointSectionHom hU p).hom (algebraMap ℂ Γ(X, U) c) =
        algebraMap ℂ ℂ c := by
  letI := affineSectionAlgebra f U
  rw [affinePoint_over_iff_sectionHom f hU p]
  constructor
  · intro h c
    exact congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ.hom c) h
  · intro h
    ext c
    exact h c

namespace AffineSchemePoint

/-- The genuine point gives an algebra point through the actual section pullback. -/
def toAffineComplexPoint (hU : IsAffineOpen U) (p : AffineSchemePoint f U) :
    AffineSectionComplexPoint f U := by
  letI := affineSectionAlgebra f U
  exact { toAlgHom :=
    { toRingHom := (affinePointSectionHom hU p.1).hom
      commutes' := (affinePoint_over_iff_commutes f hU p.1).mp p.2 } }

/-- An algebra point gives its actual scheme morphism, with the over-base equation proved. -/
def ofAffineComplexPoint (hU : IsAffineOpen U) (x : AffineSectionComplexPoint f U) :
    AffineSchemePoint f U := by
  letI := affineSectionAlgebra f U
  refine ⟨Spec.map (CommRingCat.ofHom x.toAlgHom.toRingHom) ≫ hU.isoSpec.inv, ?_⟩
  apply (affinePoint_over_iff_commutes f hU _).mpr
  intro c
  rw [affinePointSectionHom_spec]
  exact x.toAlgHom.commutes c

/-- Full faithfulness of `Spec` identifies genuine points with section-algebra points. -/
def equivAffineComplexPoint (hU : IsAffineOpen U) :
    AffineSchemePoint f U ≃ AffineSectionComplexPoint f U := by
  letI := affineSectionAlgebra f U
  refine
    { toFun := toAffineComplexPoint f hU
      invFun := ofAffineComplexPoint f hU
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply Subtype.ext
    change Spec.map (affinePointSectionHom hU p.1) ≫ hU.isoSpec.inv = p.1
    rw [spec_affinePointSectionHom]
    simp
  · intro x
    apply AffineComplexPoint.ext
    intro s
    change (affinePointSectionHom hU
      (Spec.map (CommRingCat.ofHom x.toAlgHom.toRingHom) ≫ hU.isoSpec.inv)).hom s = x s
    rw [affinePointSectionHom_spec]
    rfl

/-- Evaluation of a section at a genuine point, using its actual sheaf map. -/
def sectionEvaluation (p : AffineSchemePoint f U) : Γ(X, U) → ℂ :=
  (U.topIso.inv ≫ p.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

/-- Pointwise agreement with actual section evaluation. -/
theorem toAffineComplexPoint_apply (hU : IsAffineOpen U)
    (p : AffineSchemePoint f U) (s : Γ(X, U)) :
    toAffineComplexPoint f hU p s = sectionEvaluation f p s := by
  letI := affineSectionAlgebra f U
  change (affinePointSectionHom hU p.1).hom s = _
  rw [affinePointSectionHom_eq_appTop]
  rfl

/-- The analytic point topology uses all section evaluations into standard complex space. -/
instance instTopologicalSpace : TopologicalSpace (AffineSchemePoint f U) :=
  TopologicalSpace.induced (sectionEvaluation f) inferInstance

/-- A map to these points is continuous exactly when every section evaluation is. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] (g : T → AffineSchemePoint f U) :
    Continuous g ↔ ∀ s : Γ(X, U), Continuous (fun t => sectionEvaluation f (g t) s) := by
  change Continuous (show T → @AffineSchemePoint X f U from g) ↔ _
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- Individual actual section evaluations are continuous. -/
theorem continuous_sectionEvaluation (s : Γ(X, U)) :
    Continuous (fun p : AffineSchemePoint f U => sectionEvaluation f p s) :=
  (continuous_apply s).comp continuous_induced_dom

/-- The scheme-valued and algebra-valued point descriptions have the same analytic topology. -/
def homeomorphAffineComplexPoint (hU : IsAffineOpen U) :
    AffineSchemePoint f U ≃ₜ AffineSectionComplexPoint f U where
  toEquiv := equivAffineComplexPoint f hU
  continuous_toFun := by
    letI := affineSectionAlgebra f U
    apply (AffineComplexPoint.continuous_iff _).mpr
    intro s
    change Continuous (fun p : AffineSchemePoint f U => toAffineComplexPoint f hU p s)
    simpa only [toAffineComplexPoint_apply] using
      continuous_sectionEvaluation f (U := U) s
  continuous_invFun := by
    letI := affineSectionAlgebra f U
    change Continuous (ofAffineComplexPoint f hU)
    apply (continuous_iff f _).mpr
    intro s
    have he : (fun x : AffineSectionComplexPoint f U =>
        sectionEvaluation f (ofAffineComplexPoint f hU x) s) = (fun x => x s) := by
      funext x
      rw [← toAffineComplexPoint_apply f hU]
      exact congrArg (fun y : AffineSectionComplexPoint f U => y s)
        ((equivAffineComplexPoint f hU).apply_symm_apply x)
    rw [he]
    exact AffineComplexPoint.continuous_eval s

end AffineSchemePoint

end ArithCoh.Archimedean
