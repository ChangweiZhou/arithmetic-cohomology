module

public import RequestProject.TwistGeneration.Regressions

/-! A concrete nontrivial S3B partial resolution.

The first presentation is an explicit two-copy specialization of the proved S3B
presentation format. Its kernel is proved nonzero. The following presentation is
then produced by S3B's actual construction for that kernel. No assertion is made
about the opaque choice in the default first presentation.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits ZeroObject AlgebraicGeometry
open ArithCoh.Projective ArithCoh.TwistGeneration
  ArithCoh.TwistGeneration.Regressions

namespace ArithCoh.ProjectiveFiniteness.Regression
variable (R : Type) [CommRing R] (N m : ℕ)

/-- Two genuine copies of the same negative canonical twist. -/
abbrev twoCopies : (space R N).Modules :=
  twistSum R N (fun _ : Fin 2 => -(m : ℤ))

/-- The first projection in the actual finite coproduct category. -/
def firstProjection : twoCopies R N m ⟶ PNTwist R N (-(m : ℤ)) :=
  twistSumDesc R N (fun _ : Fin 2 => -(m : ℤ))
    (fun a => if a = 0 then 𝟙 _ else 0)

/-- The second projection detects the actual nonzero kernel summand. -/
def secondProjection : twoCopies R N m ⟶ PNTwist R N (-(m : ℤ)) :=
  twistSumDesc R N (fun _ : Fin 2 => -(m : ℤ))
    (fun a => if a = 1 then 𝟙 _ else 0)

def firstInclusion : PNTwist R N (-(m : ℤ)) ⟶ twoCopies R N m :=
  twistSumι R N (fun _ : Fin 2 => -(m : ℤ)) 0

def secondInclusion : PNTwist R N (-(m : ℤ)) ⟶ twoCopies R N m :=
  twistSumι R N (fun _ : Fin 2 => -(m : ℤ)) 1

@[reassoc (attr := simp)] theorem firstInclusion_projection :
    firstInclusion R N m ≫ firstProjection R N m = 𝟙 _ := by
  simp [firstInclusion, firstProjection]

@[reassoc (attr := simp)] theorem secondInclusion_firstProjection :
    secondInclusion R N m ≫ firstProjection R N m = 0 := by
  simp [secondInclusion, firstProjection]

@[reassoc (attr := simp)] theorem secondInclusion_projection :
    secondInclusion R N m ≫ secondProjection R N m = 𝟙 _ := by
  simp [secondInclusion, secondProjection]

instance firstProjection_epi : Epi (firstProjection R N m) :=
  (show SplitEpi (firstProjection R N m) from
    { section_ := firstInclusion R N m
      id := firstInclusion_projection R N m }).epi

/-- An explicit S3B presentation, with no assumed epimorphism. -/
def twoCopyPresentation : FiniteTwistPresentation R N (PNTwist R N (-(m : ℤ))) where
  degree := m
  rank := 2
  map := firstProjection R N m
  epi := inferInstance

/-- The second inclusion factors through the genuine categorical first kernel. -/
def firstKernelWitness : PNTwist R N (-(m : ℤ)) ⟶
    kernel (twoCopyPresentation R N m).map :=
  kernel.lift (firstProjection R N m) (secondInclusion R N m)
    (secondInclusion_firstProjection R N m)

/-- The first kernel is a conclusion of the explicit construction, not a hypothesis. -/
theorem firstKernel_not_isZero [Nontrivial R] :
    ¬ IsZero (kernel (twoCopyPresentation R 1 m).map) := by
  intro h
  have hw : firstKernelWitness R 1 m = 0 := h.eq_zero_of_tgt _
  have hi : secondInclusion R 1 m = 0 := by
    rw [← kernel.lift_ι (firstProjection R 1 m) (secondInclusion R 1 m)
      (secondInclusion_firstProjection R 1 m)]
    change firstKernelWitness R 1 m ≫ _ = 0
    rw [hw, zero_comp]
  apply canonicalP1Twist_id_ne_zero R (-(m : ℤ))
  calc
    𝟙 _ = secondInclusion R 1 m ≫ secondProjection R 1 m :=
      (secondInclusion_projection R 1 m).symm
    _ = 0 := by rw [hi, zero_comp]

/-- The first row, including its actual nonzero kernel. -/
def initialPartialComplex : ComposableArrows (space R N).Modules 3 :=
  ComposableArrows.mk₃ (kernel.ι (twoCopyPresentation R N m).map)
    (twoCopyPresentation R N m).map (0 : PNTwist R N (-(m : ℤ)) ⟶ 0)

instance initialPartialComplex_monicFirst :
    Mono ((initialPartialComplex R N m).map' 0 1) :=
  inferInstanceAs (Mono (kernel.ι (twoCopyPresentation R N m).map))

theorem initialPartialComplex_exact : (initialPartialComplex R N m).Exact := by
  apply ComposableArrows.exact_of_δ₀
  · exact (ShortComplex.kernelSequence_exact (twoCopyPresentation R N m).map).exact_toComposableArrows
  · let S := ShortComplex.mk (twoCopyPresentation R N m).map
      (0 : PNTwist R N (-(m : ℤ)) ⟶ 0) (by simp)
    exact ((S.exact_iff_epi rfl).mpr inferInstance).exact_toComposableArrows

variable [IsNoetherianRing R]

instance firstKernel_isFinitePresentation :
    (kernel (twoCopyPresentation R N m).map).IsFinitePresentation :=
  twistSum_kernel_isFinitePresentation R N (fun _ : Fin 2 => -(m : ℤ))
    (twoCopyPresentation R N m).map

/-- S3B constructs the next finite-twist epimorphism onto this actual first kernel. -/
def nextPresentation : FiniteTwistPresentation R N
    (kernel (twoCopyPresentation R N m).map) :=
  finiteTwistPresentation R N (kernel (twoCopyPresentation R N m).map)

/-- The next genuine partial resolution uses S3B's existing kernel splicing. -/
def constructedPartialComplex : ComposableArrows (space R N).Modules 4 :=
  replaceLeftByKernel (initialPartialComplex R N m) (nextPresentation R N m).map

theorem constructedPartialComplex_exact : (constructedPartialComplex R N m).Exact :=
  replaceLeftByKernel_exact (initialPartialComplex R N m) (nextPresentation R N m).map
    (initialPartialComplex_exact R N m)

/-- Concrete regression over the integers on the actual projective line, for O(-1). -/
theorem integer_two_copy_resolution_nonzero_first_kernel :
    ¬ IsZero (kernel (twoCopyPresentation ℤ 1 1).map) ∧
      (initialPartialComplex ℤ 1 1).Exact ∧
      (constructedPartialComplex ℤ 1 1).Exact :=
  ⟨firstKernel_not_isZero ℤ 1, initialPartialComplex_exact ℤ 1 1,
    constructedPartialComplex_exact ℤ 1 1⟩

end ArithCoh.ProjectiveFiniteness.Regression
