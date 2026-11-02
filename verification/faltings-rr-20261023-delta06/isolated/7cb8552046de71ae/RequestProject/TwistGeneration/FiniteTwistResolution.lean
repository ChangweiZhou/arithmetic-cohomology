module

public import RequestProject.TwistGeneration.FinitePresentationConstruction
public import RequestProject.TwistGeneration.ProjectiveKernels
public import RequestProject.TwistGeneration.KernelSplicing
public import RequestProject.TwistGeneration.KernelSequences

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

/-- The construction starts with the actual kernel short exact sequence followed by zero. -/
theorem finiteTwistResolution_zero :
    finiteTwistResolution R N F 0 =
      ComposableArrows.mk₃ (kernel.ι (resolutionπ R N F 0))
        (resolutionπ R N F 0) (0 : F ⟶ 0) := rfl

/-- The inductive splice uses the newly constructed presentation of the preceding kernel. -/
theorem finiteTwistResolution_succ (d : ℕ) :
    finiteTwistResolution R N F (d + 1) =
      replaceLeftByKernel (finiteTwistResolution R N F d) (resolutionπ R N F (d + 1)) := rfl

/-- TP6 exactness of the actual finite complex, proved from its constructed short exact rows. -/
theorem finiteTwistResolution_exact (d : ℕ) :
    (finiteTwistResolution R N F d).Exact := by
  induction d with
  | zero =>
      rw [finiteTwistResolution_zero]
      apply ComposableArrows.exact_of_δ₀
      · exact (ShortComplex.kernelSequence_exact (resolutionπ R N F 0)).exact_toComposableArrows
      · let S := ShortComplex.mk (resolutionπ R N F 0) (0 : F ⟶ 0) (by simp)
        exact ((S.exact_iff_epi rfl).mpr inferInstance).exact_toComposableArrows
  | succ d hd =>
      rw [finiteTwistResolution_succ]
      exact replaceLeftByKernel_exact (finiteTwistResolution R N F d)
        (resolutionπ R N F (d + 1)) hd

/-- The left endpoint is precisely the last constructed finitely presented kernel. -/
@[simp] theorem finiteTwistResolution_obj_kernel (d : ℕ) :
    (finiteTwistResolution R N F d).obj' 0 = resolutionKernel R N F (d + 1) := rfl

/-- The first twist-sum term is exactly the chosen canonical finite sum. -/
@[simp] theorem finiteTwistResolution_obj_firstTerm (d : ℕ) :
    (finiteTwistResolution R N F d).obj' 1 = resolutionTerm R N F d := by
  cases d <;> rfl

/-- Every old non-kernel term persists unchanged under the next splice. -/
theorem finiteTwistResolution_succ_obj (d i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ d + 3) :
    (finiteTwistResolution R N F (d + 1)).obj' (i + 1) =
      (finiteTwistResolution R N F d).obj' i := by
  cases i with
  | zero => omega
  | succ i => rfl

/-- Exact identification of every term with its constructed finite sum of negative twists. -/
theorem finiteTwistResolution_obj_term (d j : ℕ) (hj : j ≤ d) :
    (finiteTwistResolution R N F d).obj' (d + 1 - j) = resolutionTerm R N F j := by
  induction d with
  | zero =>
      have : j = 0 := by omega
      subst j
      exact finiteTwistResolution_obj_firstTerm R N F 0
  | succ d hd =>
      by_cases he : j = d + 1
      · subst j
        simpa using finiteTwistResolution_obj_firstTerm R N F (d + 1)
      · have hj' : j ≤ d := by omega
        have heq : d + 1 + 1 - j = (d + 1 - j) + 1 := by omega
        simpa only [← heq] using
          (finiteTwistResolution_succ_obj R N F d (d + 1 - j) (by omega) (by omega)).trans
            (hd hj')

/-- The original sheaf is the penultimate object of every constructed resolution. -/
@[simp] theorem finiteTwistResolution_obj_target (d : ℕ) :
    (finiteTwistResolution R N F d).obj' (d + 2) = F := by
  induction d with
  | zero => rfl
  | succ d hd =>
      rw [finiteTwistResolution_succ_obj R N F d (d + 2) (by omega) (by omega)]
      exact hd

/-- Every finite partial complex ends in the actual zero object. -/
@[simp] theorem finiteTwistResolution_obj_zero (d : ℕ) :
    (finiteTwistResolution R N F d).obj' (d + 3) = 0 := by
  induction d with
  | zero => rfl
  | succ d hd =>
      rw [finiteTwistResolution_succ_obj R N F d (d + 3) (by omega) (by omega)]
      exact hd

/-- The individual rows are Mathlib's actual kernel short complexes. -/
def resolutionShortExactRow (j : ℕ) : ShortComplex (space R N).Modules :=
  ShortComplex.kernelSequence (resolutionπ R N F j)

/-- Each constructed row is genuinely short exact. -/
theorem resolutionShortExactRow_shortExact (j : ℕ) :
    (resolutionShortExactRow R N F j).ShortExact := kernelSequence_shortExact _

@[simp] theorem resolutionShortExactRow_kernel (j : ℕ) :
    (resolutionShortExactRow R N F j).X₁ = resolutionKernel R N F (j + 1) :=
  (resolutionKernel_succ R N F j).symm

@[simp] theorem resolutionShortExactRow_term (j : ℕ) :
    (resolutionShortExactRow R N F j).X₂ = resolutionTerm R N F j := rfl

@[simp] theorem resolutionShortExactRow_target (j : ℕ) :
    (resolutionShortExactRow R N F j).X₃ = resolutionKernel R N F j := rfl

/-- Every row uses Mathlib's actual derived-functor long exact sequence. -/
def resolutionCohomologySequence (j q : ℕ) (U : (space R N).Opens) :
    ComposableArrows AddCommGrpCat 5 :=
  kernelCohomologySequence (resolutionπ R N F j) q U

theorem resolutionCohomologySequence_exact (j q : ℕ) (U : (space R N).Opens) :
    (resolutionCohomologySequence R N F j q U).Exact :=
  kernelCohomologySequence_exact (resolutionπ R N F j) q U

end ArithCoh.TwistGeneration
