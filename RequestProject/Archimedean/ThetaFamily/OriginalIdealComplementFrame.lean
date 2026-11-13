import RequestProject.Vasiu.IdealSheafModules
import RequestProject.Archimedean.ComplexPointInsertion.KernelSections
import RequestProject.Archimedean.ComplexPointInsertion.OffSupportSections
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorDualFrame

/-! Canonical original ideal and dual frames on the global closed-support
complement. The section is constructed by inverting the literal inclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexPointInsertion.KernelSections
open ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} (I : X.IdealSheafData)

/-- The original ideal inclusion is invertible on every open disjoint from
its actual closed subscheme. -/
theorem originalIdealInclusion_isIso_offSupport (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) : IsIso (I.toModulesι.app U) := by
  have he : I.subschemeι ⁻¹ᵁ U = ⊥ := by
    ext x
    constructor
    · intro hx
      exact (hU hx ⟨x, rfl⟩).elim
    · intro hx
      exact False.elim hx
  letI : Subsingleton Γ((Scheme.Modules.pushforward I.subschemeι).obj
      (SheafOfModules.unit I.subscheme.ringCatSheaf), U) := by
    change Subsingleton Γ(SheafOfModules.unit I.subscheme.ringCatSheaf, I.subschemeι ⁻¹ᵁ U)
    exact sections_subsingleton_of_empty
      (SheafOfModules.unit I.subscheme.ringCatSheaf) _ he
  exact kernel_inclusion_app_isIso I.toSubschemeModules U

/-- The canonical original ideal section maps to one under its inclusion. -/
def originalIdealComplementSection (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) : Γ(I.toModules, U) := by
  letI := originalIdealInclusion_isIso_offSupport I U hU
  exact inv (I.toModulesι.app U) (1 : Γ(X, U))

theorem originalIdealComplementSection_inclusion (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) :
    I.toModulesι.app U (originalIdealComplementSection I U hU) = (1 : Γ(X, U)) := by
  letI := originalIdealInclusion_isIso_offSupport I U hU
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (I.toModulesι.app U)) (1 : Γ(X, U))

/-- Its restrictions still have the same canonical inclusion normalization. -/
theorem originalIdealComplementSection_restrict_inclusion (U V : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) (hV : V ≤ U) :
    I.toModulesι.app V (I.toModules.presheaf.map (homOfLE hV).op
      (originalIdealComplementSection I U hU)) = (1 : Γ(X, V)) := by
  have hn := ConcreteCategory.congr_hom
    (I.toModulesι.mapPresheaf.naturality (homOfLE hV).op)
      (originalIdealComplementSection I U hU)
  change I.toModulesι.app V (I.toModules.presheaf.map (homOfLE hV).op
      (originalIdealComplementSection I U hU)) =
    X.presheaf.map (homOfLE hV).op
      (I.toModulesι.app U (originalIdealComplementSection I U hU)) at hn
  rw [hn, originalIdealComplementSection_inclusion, map_one]

/-- This is a genuine frame of the original ideal on the whole complement
open, without a local-frame hypothesis. -/
theorem originalIdealComplementSection_isFrame (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) :
    Scheme.Modules.IsFrameOn (originalIdealComplementSection I U hU) U := by
  intro V hV _
  letI := originalIdealInclusion_isIso_offSupport I V (hV.trans hU)
  have hj := ConcreteCategory.bijective_of_isIso (I.toModulesι.app V)
  have hn := originalIdealComplementSection_restrict_inclusion I U V hU hV
  have hmap (a : Γ(X, V)) :
      I.toModulesι.app V (a • I.toModules.presheaf.map (homOfLE hV).op
        (originalIdealComplementSection I U hU)) = a := by
    rw [Scheme.Modules.Hom.app_smul, hn]
    exact mul_one a
  constructor
  · intro a b hab
    exact (hmap a).symm.trans ((congrArg (I.toModulesι.app V) hab).trans (hmap b))
  · intro x
    refine ⟨I.toModulesι.app V x, hj.1 ?_⟩
    exact hmap (I.toModulesι.app V x)

/-- The actual inclusion section in the dual is exactly the dual of the
canonical complement frame. -/
theorem originalIdealComplementDualSection (U : X.Opens)
    (hU : U ≤ complementOpen I.subschemeι) :
    originalModuleHomSection I.toModulesι U =
      Scheme.Modules.dualFrame (originalIdealComplementSection I U hU)
        (originalIdealComplementSection_isFrame I U hU) := by
  rw [originalMorphismDualSection_eq_smul I.toModulesι
    (originalIdealComplementSection I U hU) (originalIdealComplementSection_isFrame I U hU),
    originalIdealComplementSection_inclusion, one_smul]

end ArithCoh.Archimedean.ThetaFamily
