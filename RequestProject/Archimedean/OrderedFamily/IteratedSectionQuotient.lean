import RequestProject.Archimedean.OrderedFamily.PushforwardInsertionFiltration
import RequestProject.Archimedean.OrderedFamily.LocalRankExtension
import RequestProject.DRR.Divisor.TwistLocalFramesCore
import RequestProject.Archimedean.SmoothSectionIdealFrames
import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison

/-!
# Rank of the original quotient of arbitrarily many section insertions

The family, section maps, coefficient line, iterated adjunction kernels and
composite inclusion are literal scheme/module objects. The rank induction
uses their proved pushforward cokernel filtration. Sections may coincide.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean.OrderedFamily

variable {X B : Scheme.{0}} (π : X ⟶ B)

/-- Genuine sections of the given family, retaining the structural identity. -/
abbrev FamilySection := {s : B ⟶ X // s ≫ π = 𝟙 B}

instance familySection_closed [IsSeparated π] (s : FamilySection π) :
    IsClosedImmersion s.val := by
  haveI : IsClosedImmersion (s.val ≫ π) := by rw [s.property]; infer_instance
  exact IsClosedImmersion.of_comp s.val π

/-- The actual kernel line after the ordered list of section insertions. -/
def iteratedKernel (E : X.Modules) : List (FamilySection π) → X.Modules
  | [] => E
  | s :: ss => twistDown s.val (iteratedKernel E ss)

/-- The literal composite of the original kernel inclusions. -/
def iteratedInclusion (E : X.Modules) :
    (ss : List (FamilySection π)) → iteratedKernel π E ss ⟶ E
  | [] => 𝟙 E
  | s :: ss => (insertionSequence s.val (iteratedKernel π E ss)).f ≫
      iteratedInclusion E ss

@[simp] theorem iteratedInclusion_nil (E : X.Modules) :
    iteratedInclusion π E [] = 𝟙 E := rfl

@[simp] theorem iteratedInclusion_cons (E : X.Modules)
    (s : FamilySection π) (ss : List (FamilySection π)) :
    iteratedInclusion π E (s :: ss) =
      (insertionSequence s.val (iteratedKernel π E ss)).f ≫ iteratedInclusion π E ss := rfl

instance iteratedInclusion_mono (E : X.Modules) (ss : List (FamilySection π)) :
    Mono (iteratedInclusion π E ss) := by
  induction ss with
  | nil => change Mono (𝟙 E); infer_instance
  | cons s ss ih =>
      haveI := ih
      change Mono ((insertionSequence s.val (iteratedKernel π E ss)).f ≫
        iteratedInclusion π E ss)
      infer_instance

/-- The actual supported family quotient on the parameter scheme. -/
def iteratedSupportedQuotient (E : X.Modules) (ss : List (FamilySection π)) : B.Modules :=
  (Scheme.Modules.pushforward π).obj (cokernel (iteratedInclusion π E ss))

variable [IsSeparated π] [SmoothOfRelativeDimension 1 π]

/-- The smooth relative curve supplies every required kernel line frame;
no Cartier or local-freeness datum for the section ideal is assumed. -/
theorem iteratedKernel_locallyRankOne (E : X.Modules) (hE : LocallyRankOne E)
    (ss : List (FamilySection π)) : LocallyRankOne (iteratedKernel π E ss) := by
  induction ss with
  | nil => exact hE
  | cons s ss ih =>
      apply locallyRankOne_twistDown s.val (iteratedKernel π E ss) _ ih
      exact locallyRankOne_of_iso (originalClosedImmersion_idealModulesIso s.val)
        (invertibleIdeal_toModules_locallyRankOne s.val.ker
          (smoothCurveSection_idealIsInvertible π s.val s.property))

def zeroRankFrame {Q : B.Modules} (hQ : IsZero Q) :
    ModuleRankFrameOn Q ⊤ 0 where
  e W _ := by
    have hz : ∀ t : Γ(Q, W), t = 0 := by
      intro t
      exact congrArg (fun f : Q ⟶ Q => f.app W t) (hQ.eq_of_src (𝟙 Q) 0)
    letI : Subsingleton Γ(Q, W) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact LinearEquiv.ofSubsingleton _ _
  res W W' hW h s j := Fin.elim0 j

variable
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{0})]

/-- The pushforward of the original r-fold insertion quotient is locally free
of rank r everywhere, including every coincident-section locus. -/
theorem iteratedSupportedQuotient_locallyRank
    (E : X.Modules) (hE : LocallyRankOne E) (ss : List (FamilySection π)) :
    ∀ x : B, ∃ U : B.Opens, x ∈ U ∧
      Nonempty (ModuleRankFrameOn (iteratedSupportedQuotient π E ss) U ss.length) := by
  induction ss with
  | nil =>
      have hz : IsZero (cokernel (𝟙 E)) := isZero_cokernel_of_epi (𝟙 E)
      have hQ : IsZero (iteratedSupportedQuotient π E []) :=
        (Scheme.Modules.pushforward π).map_isZero hz
      intro x
      exact ⟨⊤, trivial, ⟨zeroRankFrame hQ⟩⟩
  | cons s ss ih =>
      have hN := iteratedKernel_locallyRankOne π E hE ss
      let S := pushforwardInsertionFiltration π s.val (iteratedInclusion π E ss)
      have hS : S.ShortExact :=
        pushforwardInsertionFiltration_shortExact π s.val s.property hN
          (iteratedInclusion π E ss)
      have hL : LocallyRankOne S.X₁ :=
        pushforwardInsertionFiltration_left_locallyRankOne π s.val s.property hN
          (iteratedInclusion π E ss)
      exact locallyRankFrame_middle_of_shortExact hS hL ih

end ArithCoh.Archimedean.OrderedFamily
