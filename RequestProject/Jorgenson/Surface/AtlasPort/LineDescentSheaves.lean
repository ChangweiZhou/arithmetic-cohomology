module

public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineDescent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Sheaves of actual smooth line descent data

These are the previously constructed presheaves on the actual complex-point
space. Compatible sections are glued pointwise on every restricted frame chart.
Independence is proved from the literal restrictions on pairwise intersections.
Smoothness is local on a cover member's open chart target; extension by zero is
used only to provide the total-function witness required by the section type.
The frame weights and coordinate derivatives remain the original ones.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

open scoped Topology ContDiff

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- A common coefficient-family type for scalar and continuous-linear-map values. -/
abbrev ComplexFibreOpenLineValueFamily (E : Type*) (Ω : (TopologicalSpace.Opens 𝔐)) :=
  ∀ i : 𝔛.ι,
    {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 Ω i).target} → E

/-- Pairwise agreement of actual chart coefficients, with no chosen extension. -/
def ComplexFibreLineValuesCompatible {E : Type*} {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, ComplexFibreOpenLineValueFamily 𝔛 E (U a)) : Prop :=
  ∀ a b i z
    (ha : z ∈ (complexFibreOpenLineFrameChart 𝔛 (U a) i).target)
    (hb : z ∈ (complexFibreOpenLineFrameChart 𝔛 (U b) i).target),
      sf a i ⟨z, ha⟩ = sf b i ⟨z, hb⟩

/-- Pick a cover member through the physical point underlying a chart coordinate. -/
def complexFibreLineValuesGlue {E : Type*} {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, ComplexFibreOpenLineValueFamily 𝔛 E (U a)) :
    ComplexFibreOpenLineValueFamily 𝔛 E (iSup U) :=
  fun i z =>
    let h := Opens.mem_iSup.mp z.property.2
    sf h.choose i ⟨z.val, z.property.1, h.choose_spec⟩

/-- Compatibility makes the glued value equal to the value in any cover member. -/
theorem complexFibreLineValuesGlue_eq {E : Type*} {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, ComplexFibreOpenLineValueFamily 𝔛 E (U a))
    (hc : ComplexFibreLineValuesCompatible 𝔛 U sf)
    (a : ι) (i : 𝔛.ι)
    (z : {z : ℂ // z ∈
      (complexFibreOpenLineFrameChart 𝔛 (iSup U) i).target})
    (ha : z.val ∈ (complexFibreOpenLineFrameChart 𝔛 (U a) i).target) :
    complexFibreLineValuesGlue 𝔛 U sf i z = sf a i ⟨z.val, ha⟩ := by
  exact hc _ a i z.val _ ha

/-- The glued coefficients have actual smooth total-function witnesses.
The zero outside the whole chart target is immaterial to local smoothness. -/
theorem complexFibreLineValuesGlue_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, ComplexFibreOpenLineValueFamily 𝔛 E (U a))
    (hc : ComplexFibreLineValuesCompatible 𝔛 U sf)
    (hs : ∀ a i, ∃ F : ℂ → E,
      ContDiffOn ℝ ∞ F (complexFibreOpenLineFrameChart 𝔛 (U a) i).target ∧
      ∀ z : {z : ℂ // z ∈
        (complexFibreOpenLineFrameChart 𝔛 (U a) i).target}, F z.val = sf a i z)
    (i : 𝔛.ι) :
    ∃ F : ℂ → E,
      ContDiffOn ℝ ∞ F (complexFibreOpenLineFrameChart 𝔛 (iSup U) i).target ∧
      ∀ z : {z : ℂ // z ∈
        (complexFibreOpenLineFrameChart 𝔛 (iSup U) i).target},
        F z.val = complexFibreLineValuesGlue 𝔛 U sf i z := by
  classical
  let G : ℂ → E := fun z =>
    if hz : z ∈ (complexFibreOpenLineFrameChart 𝔛 (iSup U) i).target
    then complexFibreLineValuesGlue 𝔛 U sf i ⟨z, hz⟩ else 0
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hz.2
    have hza : z ∈ (complexFibreOpenLineFrameChart 𝔛 (U a) i).target :=
      ⟨hz.1, ha⟩
    obtain ⟨F, hF, hFsf⟩ := hs a i
    have hloc := hF.contDiffAt
      ((complexFibreOpenLineFrameChart 𝔛 (U a) i).open_target.mem_nhds hza)
    apply (hloc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards
      [(complexFibreOpenLineFrameChart 𝔛 (U a) i).open_target.mem_nhds hza]
      with y hy
    have hyU := complexFibreOpenLineFrameChart_target_mono 𝔛
      (le_iSup U a) i hy
    change G y = F y
    dsimp only [G]
    rw [dif_pos hyU]
    exact (complexFibreLineValuesGlue_eq 𝔛 U sf hc a i ⟨y, hyU⟩ hy).trans
      (hFsf ⟨y, hy⟩).symm
  · intro z
    exact dif_pos z.property

/-- Any overlap point over a union belongs to the same overlap over a cover member. -/
theorem complexFibreOpenLineTransition_cover {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreOpenLineFrameChart 𝔛 (iSup U) i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 (iSup U) j)).source) :
    ∃ a, z ∈ ((complexFibreOpenLineFrameChart 𝔛 (U a) i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 (U a) j)).source := by
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hz.1.2
  exact ⟨a, ⟨⟨hz.1.1, ha⟩, ⟨hz.2.1, ha⟩⟩⟩

/-- Presheaf compatibility is exactly coefficient agreement on chart intersections. -/
theorem complexFibreLineZero_compatibleValues {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineZeroSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf 𝔛) U sf) :
    ComplexFibreLineValuesCompatible 𝔛 U (fun a => (sf a).val) := by
  intro a b i z ha hb
  exact congrArg (fun s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 (U a ⊓ U b) =>
    s.val i ⟨z, ha.1, ha.2, hb.2⟩) (hc a b)

/-- The corresponding coefficient agreement for actual continuous-linear-map forms. -/
theorem complexFibreLineOne_compatibleValues {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineOneSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf 𝔛) U sf) :
    ComplexFibreLineValuesCompatible 𝔛 U (fun a => (sf a).val) := by
  intro a b i z ha hb
  exact congrArg (fun s : complexFibreOpenSmoothLineOneSubmodule 𝔛 (U a ⊓ U b) =>
    s.val i ⟨z, ha.1, ha.2, hb.2⟩) (hc a b)

/-- Explicit degree-zero gluing with the genuine frame-weighted descent law. -/
def complexFibreLineZeroGlue {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineZeroSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf 𝔛) U sf) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 (iSup U) := by
  let hv := complexFibreLineZero_compatibleValues 𝔛 U sf hc
  refine ⟨complexFibreLineValuesGlue 𝔛 U (fun a => (sf a).val), ?_, ?_⟩
  · exact complexFibreLineValuesGlue_smooth 𝔛 U
      (fun a => (sf a).val) hv (fun a => (sf a).property.1)
  · intro i j z hz
    obtain ⟨a, ha⟩ := complexFibreOpenLineTransition_cover 𝔛 U i j z hz
    rw [complexFibreLineValuesGlue_eq 𝔛 U _ hv a i ⟨z, hz.1⟩ ha.1,
      complexFibreLineValuesGlue_eq 𝔛 U _ hv a j
        ⟨((complexFibreOpenLineFrameChart 𝔛 (iSup U) i).symm.trans
            (complexFibreOpenLineFrameChart 𝔛 (iSup U) j)) z,
          (complexFibreOpenLineFrameChart 𝔛 (iSup U) j).map_source hz.2⟩
        ((complexFibreOpenLineFrameChart 𝔛 (U a) j).map_source ha.2)]
    exact (sf a).property.2 i j z ha

/-- Explicit degree-one gluing, inheriting anti-complexity and weighted pullback. -/
def complexFibreLineOneGlue {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineOneSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf 𝔛) U sf) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 (iSup U) := by
  let hv := complexFibreLineOne_compatibleValues 𝔛 U sf hc
  refine ⟨complexFibreLineValuesGlue 𝔛 U (fun a => (sf a).val), ?_, ?_, ?_⟩
  · exact complexFibreLineValuesGlue_smooth 𝔛 U
      (fun a => (sf a).val) hv (fun a => (sf a).property.1)
  · intro i z b v
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp z.property.2
    rw [complexFibreLineValuesGlue_eq 𝔛 U _ hv a i z ⟨z.property.1, ha⟩]
    exact (sf a).property.2.1 i ⟨z.val, z.property.1, ha⟩ b v
  · intro i j z hz
    obtain ⟨a, ha⟩ := complexFibreOpenLineTransition_cover 𝔛 U i j z hz
    rw [complexFibreLineValuesGlue_eq 𝔛 U _ hv a i ⟨z, hz.1⟩ ha.1,
      complexFibreLineValuesGlue_eq 𝔛 U _ hv a j
        ⟨((complexFibreOpenLineFrameChart 𝔛 (iSup U) i).symm.trans
            (complexFibreOpenLineFrameChart 𝔛 (iSup U) j)) z,
          (complexFibreOpenLineFrameChart 𝔛 (iSup U) j).map_source hz.2⟩
        ((complexFibreOpenLineFrameChart 𝔛 (U a) j).map_source ha.2)]
    exact (sf a).property.2.2 i j z ha

/-- Restricting the explicit scalar gluing recovers every original section. -/
theorem complexFibreLineZeroGlue_restrict {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineZeroSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf 𝔛) U sf) (a : ι) :
    complexFibreOpenLineZeroRestrict 𝔛 (le_iSup U a)
      (complexFibreLineZeroGlue 𝔛 U sf hc) = sf a := by
  apply Subtype.ext
  funext i z
  exact complexFibreLineValuesGlue_eq 𝔛 U (fun a => (sf a).val)
    (complexFibreLineZero_compatibleValues 𝔛 U sf hc) a i _ z.property

/-- Restricting the explicit form gluing recovers every original form. -/
theorem complexFibreLineOneGlue_restrict {ι : Type*}
    (U : ι → (TopologicalSpace.Opens 𝔐))
    (sf : ∀ a, complexFibreOpenSmoothLineOneSubmodule 𝔛 (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf 𝔛) U sf) (a : ι) :
    complexFibreOpenLineOneRestrict 𝔛 (le_iSup U a)
      (complexFibreLineOneGlue 𝔛 U sf hc) = sf a := by
  apply Subtype.ext
  funext i z
  exact complexFibreLineValuesGlue_eq 𝔛 U (fun a => (sf a).val)
    (complexFibreLineOne_compatibleValues 𝔛 U sf hc) a i _ z.property

/-- The actual degree-zero ModuleCat presheaf has unique gluing on every open cover. -/
theorem complexFibreSmoothLineZeroPresheaf_isSheaf :
    (complexFibreSmoothLineZeroPresheaf 𝔛).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  refine ⟨complexFibreLineZeroGlue 𝔛 U sf hc, ?_, ?_⟩
  · exact complexFibreLineZeroGlue_restrict 𝔛 U sf hc
  · intro s hs
    apply Subtype.ext
    funext i z
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp z.property.2
    have hza : z.val ∈ (complexFibreOpenLineFrameChart 𝔛 (U a) i).target :=
      ⟨z.property.1, ha⟩
    have hval := congrArg (fun t : complexFibreOpenSmoothLineZeroSubmodule 𝔛 (U a) =>
      t.val i ⟨z.val, hza⟩) (hs a)
    exact hval.trans (complexFibreLineValuesGlue_eq 𝔛 U (fun a => (sf a).val)
      (complexFibreLineZero_compatibleValues 𝔛 U sf hc) a i z hza).symm

/-- The actual degree-one ModuleCat presheaf has unique gluing on every open cover. -/
theorem complexFibreSmoothLineOnePresheaf_isSheaf :
    (complexFibreSmoothLineOnePresheaf 𝔛).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  refine ⟨complexFibreLineOneGlue 𝔛 U sf hc, ?_, ?_⟩
  · exact complexFibreLineOneGlue_restrict 𝔛 U sf hc
  · intro s hs
    apply Subtype.ext
    funext i z
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp z.property.2
    have hza : z.val ∈ (complexFibreOpenLineFrameChart 𝔛 (U a) i).target :=
      ⟨z.property.1, ha⟩
    have hval := congrArg (fun t : complexFibreOpenSmoothLineOneSubmodule 𝔛 (U a) =>
      t.val i ⟨z.val, hza⟩) (hs a)
    exact hval.trans (complexFibreLineValuesGlue_eq 𝔛 U (fun a => (sf a).val)
      (complexFibreLineOne_compatibleValues 𝔛 U sf hc) a i z hza).symm

/-- The genuine sheaf of smooth degree-zero line sections on the complex fibre. -/
def complexFibreSmoothLineZeroSheaf :
    TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (𝔐)) :=
  ⟨complexFibreSmoothLineZeroPresheaf 𝔛,
    complexFibreSmoothLineZeroPresheaf_isSheaf 𝔛⟩

/-- The genuine sheaf of smooth anti-complex line-valued one-forms. -/
def complexFibreSmoothLineOneSheaf :
    TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (𝔐)) :=
  ⟨complexFibreSmoothLineOnePresheaf 𝔛,
    complexFibreSmoothLineOnePresheaf_isSheaf 𝔛⟩

/-- Global sections are explicitly the previously checked global scalar descent space. -/
def complexFibreSmoothLineZeroSheaf_topEquiv :
    ((complexFibreSmoothLineZeroSheaf 𝔛).val.obj (op ⊤)) ≃ₗ[ℂ]
      complexFibreSmoothLineZeroSubmodule 𝔛 :=
  complexFibreOpenLineZeroTopEquiv 𝔛

/-- Global sections are explicitly the previously checked global form descent space. -/
def complexFibreSmoothLineOneSheaf_topEquiv :
    ((complexFibreSmoothLineOneSheaf 𝔛).val.obj (op ⊤)) ≃ₗ[ℂ]
      complexFibreSmoothLineOneSubmodule 𝔛 :=
  complexFibreOpenLineOneTopEquiv 𝔛

end ArithCoh.Archimedean.AtlasPort