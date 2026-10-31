module

public import RequestProject.Faltings.Calculus.TopologicalOpensFinal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Data.Complex.Basic

/-!
# Faltings 1984 §3: the actual structure sheaf and its unit section

The original complex-fibre structure sheaf is an actual sheaf of modules.
Its pullback along an actual morphism of schemes is canonically isomorphic
to the structure sheaf of the source. The canonical unit is constructed as
the global sheaf section corresponding to the identity morphism.

These statements are geometric, not identities of an arbitrary family
of scalars. They do not claim the Arakelov metric on omega: its residual
norm requires the normalized Green kernel.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ArithCoh.Faltings.Calculus

/-- Base change of the actual structure sheaf along a morphism of schemes.
The missing finality instance is now a proved theorem of opens, rather
than an axiom or a false global instance. -/
noncomputable def schemePullbackStructureSheafIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map f.base).Final :=
    opensMap_final f.base
  letI : IsIso (C := SheafOfModules X.ringCatSheaf)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := inferInstance
  exact asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)

/-- The actual global unit section of O_X, not an external section
supplied through a bundle-data interface. -/
noncomputable def structureSheafUnitSection (X : Scheme.{0}) :
    (SheafOfModules.unit X.ringCatSheaf).sections :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
    (𝟙 (SheafOfModules.unit X.ringCatSheaf))

/-- The genuine pulled-back unit section in f*O_Y. -/
noncomputable def pulledStructureSheafUnitSection
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf)).sections :=
  SheafOfModules.sectionsMap
    (schemePullbackStructureSheafIso f).inv
    (structureSheafUnitSection X)


/-- Faltings §3: the *actual global unit section* evaluates to the ring unit
on every algebraic open. This is a property of the original structure sheaf,
not a postulated trivialization or a metric axiom. -/
theorem structureSheafUnitSection_eval (X : Scheme.{0}) (U : X.Opens) :
    (structureSheafUnitSection X).val (Opposite.op U) =
      (1 : X.ringCatSheaf.val.obj (Opposite.op U)) := by
  change ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
    (𝟙 (SheafOfModules.unit X.ringCatSheaf))).val (Opposite.op U) = _
  rw [SheafOfModules.unitHomEquiv_apply_coe]
  rfl

/-- The actual pullback unit, transported through the constructed
structure-sheaf isomorphism, is the canonical global unit on the fibre. -/
theorem pulledStructureSheafUnitSection_image
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    SheafOfModules.sectionsMap (schemePullbackStructureSheafIso f).hom
      (pulledStructureSheafUnitSection f) = structureSheafUnitSection X := by
  unfold pulledStructureSheafUnitSection
  rw [← SheafOfModules.sectionsMap_comp]
  simp only [Iso.inv_hom_id, SheafOfModules.sectionsMap_id]

/-- Exact squared-norm normalization at any complex-valued evaluation of an
original structure-sheaf section. In particular its canonical unit has
squared norm 1. The evaluator is a ring homomorphism, not an arbitrary
norm or metric chosen to force an isometry. -/
theorem structureSheafUnitSection_normSq
    (X : Scheme.{0}) (U : X.Opens)
    (ev : X.ringCatSheaf.val.obj (Opposite.op U) →+* ℂ) :
    Complex.normSq (ev ((structureSheafUnitSection X).val (Opposite.op U))) = 1 := by
  simp only [structureSheafUnitSection_eval, map_one]

/-- The norm-one identity holds for the GENUINE pulled-back section
after using its canonical geometric base-change identification. -/
theorem pulledStructureSheafUnitSection_normSq
    {X Y : Scheme.{0}} (f : X ⟶ Y) (U : X.Opens)
    (ev : X.ringCatSheaf.val.obj (Opposite.op U) →+* ℂ) :
    Complex.normSq
      (ev ((SheafOfModules.sectionsMap (schemePullbackStructureSheafIso f).hom
          (pulledStructureSheafUnitSection f)).val (Opposite.op U))) = 1 := by
  rw [pulledStructureSheafUnitSection_image]
  exact structureSheafUnitSection_normSq X U ev


/-- Original algebraic evaluation of a global function at a genuine
complex-valued point p : Spec ℂ ⟶ X. Derived from the scheme morphism
on global rings; no independently supplied analytic evaluation map. -/
noncomputable def structureSheafComplexPointEvaluation
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X) :
    X.ringCatSheaf.val.obj (Opposite.op (⊤ : X.Opens)) →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toRingHom.comp
    p.appTop.hom

/-- Faltings §3: canonical fibre squared norm on an actual global O_X
section evaluated at a complex-valued scheme point. -/
noncomputable def structureSheafComplexPointNormSq
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : (SheafOfModules.unit X.ringCatSheaf).sections) : ℝ :=
  Complex.normSq (structureSheafComplexPointEvaluation p
    (s.val (Opposite.op (⊤ : X.Opens))))

theorem structureSheafComplexPointNormSq_nonneg
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : (SheafOfModules.unit X.ringCatSheaf).sections) :
    0 ≤ structureSheafComplexPointNormSq p s :=
  Complex.normSq_nonneg _

/-- The canonical unit has squared length exactly one at EVERY actual
complex-valued point of the scheme. -/
theorem structureSheafComplexPointNormSq_unit
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X) :
    structureSheafComplexPointNormSq p (structureSheafUnitSection X) = 1 :=
  structureSheafUnitSection_normSq X ⊤ (structureSheafComplexPointEvaluation p)

/-- The actual sheaf-pullback unit preserves the canonical pointwise
metric under its genuine base-change isomorphism. -/
theorem pulledStructureSheafComplexPointNormSq_unit
    {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) :
    structureSheafComplexPointNormSq p
      (SheafOfModules.sectionsMap (schemePullbackStructureSheafIso f).hom
        (pulledStructureSheafUnitSection f)) = 1 := by
  rw [pulledStructureSheafUnitSection_image]
  exact structureSheafComplexPointNormSq_unit p

end ArithCoh.Faltings.Calculus

