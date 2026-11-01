module

public import RequestProject.TwistGeneration.FinitePresentationConstruction
public import RequestProject.TwistGeneration.ProjectiveKernelsCore
public import RequestProject.TwistGeneration.KernelSplicingConstructionCore

/-!
# Constructed finite partial resolutions by canonical projective twists

Each new stage presents the actual leftmost kernel of the preceding stage.
The output is Mathlib's actual `ComposableArrows`, and its exactness is proved
separately by splicing the constructed epimorphisms. No resolution, generating
twist, or exactness assertion is accepted as input.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits ZeroObject AlgebraicGeometry Opposite
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

/-- Construction bookkeeping: the actual diagram, its monic first arrow, and
finite presentation of its actual leftmost object. Exactness is not a field. -/
structure FiniteTwistResolutionStage (d : ℕ) where
  arrows : ComposableArrows (space R N).Modules (d + 3)
  monicFirst : Mono (arrows.map' 0 1)
  leftFinitePresentation : arrows.left.IsFinitePresentation

variable [IsNoetherianRing R] (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Build each finite stage by presenting the actual preceding kernel. -/
def finiteTwistResolutionStage : (d : ℕ) → FiniteTwistResolutionStage R N d
  | 0 => by
      let p := finiteTwistPresentation R N F
      refine ⟨ComposableArrows.mk₃ (kernel.ι p.map) p.map (0 : F ⟶ 0), ?_, ?_⟩
      · exact inferInstanceAs (Mono (kernel.ι p.map))
      · exact twistSum_kernel_isFinitePresentation R N
          (fun _ : Fin p.rank => -(p.degree : ℤ)) p.map
  | d + 1 => by
      let S := finiteTwistResolutionStage d
      haveI := S.monicFirst
      haveI := S.leftFinitePresentation
      let p := finiteTwistPresentation R N S.arrows.left
      refine ⟨replaceLeftByKernel S.arrows p.map, ?_, ?_⟩
      · exact inferInstanceAs (Mono (kernel.ι p.map))
      · exact twistSum_kernel_isFinitePresentation R N
          (fun _ : Fin p.rank => -(p.degree : ℤ)) p.map

/-- The actual finite partial complex
`K_(d+1) ⟶ E_d ⟶ ... ⟶ E_0 ⟶ F ⟶ 0`. -/
def finiteTwistResolution (d : ℕ) : ComposableArrows (space R N).Modules (d + 3) :=
  (finiteTwistResolutionStage R N F d).arrows

instance finiteTwistResolution_monicFirst (d : ℕ) :
    Mono ((finiteTwistResolution R N F d).map' 0 1) :=
  (finiteTwistResolutionStage R N F d).monicFirst

/-- The exact successive kernels, beginning with the original sheaf. -/
def resolutionKernel : ℕ → (space R N).Modules
  | 0 => F
  | j + 1 => (finiteTwistResolution R N F j).left

instance resolutionKernel_isFinitePresentation (j : ℕ) :
    (resolutionKernel R N F j).IsFinitePresentation := by
  cases j with
  | zero => exact inferInstanceAs F.IsFinitePresentation
  | succ j => exact (finiteTwistResolutionStage R N F j).leftFinitePresentation

/-- Every row is the actual finite-twist presentation constructed for its kernel. -/
def resolutionPresentation (j : ℕ) : FiniteTwistPresentation R N (resolutionKernel R N F j) :=
  finiteTwistPresentation R N (resolutionKernel R N F j)

/-- The actual finite sum of negative canonical twists at stage `j`. -/
def resolutionTerm (j : ℕ) : (space R N).Modules :=
  twistSum R N (fun _ : Fin (resolutionPresentation R N F j).rank =>
    -((resolutionPresentation R N F j).degree : ℤ))

instance resolutionTerm_isFinitePresentation (j : ℕ) :
    (resolutionTerm R N F j).IsFinitePresentation := by
  dsimp [resolutionTerm]
  infer_instance

/-- The actual surjection onto the stage kernel. -/
def resolutionπ (j : ℕ) : resolutionTerm R N F j ⟶ resolutionKernel R N F j :=
  (resolutionPresentation R N F j).map

instance resolutionπ_epi (j : ℕ) : Epi (resolutionπ R N F j) :=
  (resolutionPresentation R N F j).epi

@[simp] theorem resolutionKernel_zero : resolutionKernel R N F 0 = F := rfl

/-- The next stage kernel is exactly the actual categorical kernel of this presentation. -/
theorem resolutionKernel_succ (j : ℕ) :
    resolutionKernel R N F (j + 1) = kernel (resolutionπ R N F j) := by
  cases j <;> rfl

end ArithCoh.TwistGeneration
