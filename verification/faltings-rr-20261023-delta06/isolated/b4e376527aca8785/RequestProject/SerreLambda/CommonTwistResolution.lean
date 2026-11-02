module

public import RequestProject.SerreLambda.CommonTwistPullback
public import RequestProject.PNSerreDuality.S3BTwoTermCech

/-! A common strict finite-twist comparison for one original source map.
At each stage, two actual pullbacks impose compatibility with the two
original S3B augmentations. A genuine finite-twist presentation supplies the
new term. The finite trace window uses only stages through ambient N+2.
No projectivity of twist sheaves or arbitrary comparison square is assumed. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]

local instance commonTwistResolution_locallyNoetherian : IsLocallyNoetherian (space R N) :=
  ArithCoh.ClosedImmersion.projectiveSpace_isLocallyNoetherian R N

/-- The current actual common kernel and its two maps to the original S3B
kernels. Exactness is supplied by the next constructed epimorphism. -/
structure CommonTwistStage (n : ℕ) where
  source : (space R N).Modules
  finitePresentation : source.IsFinitePresentation
  left : source ⟶ resolutionKernel R N F n
  right : source ⟶ resolutionKernel R N G n

attribute [instance] CommonTwistStage.finitePresentation

namespace CommonTwistStage
variable {R N F G} {n : ℕ} (S : CommonTwistStage R N F G n)

/-- First impose the original left augmentation square. -/
def leftPullback := pullback S.left (resolutionπ R N F n)

instance leftPullback_isFinitePresentation : S.leftPullback.IsFinitePresentation :=
  commonTwistPullback_isFinitePresentation S.source (resolutionTerm R N F n)
    S.left (resolutionπ R N F n)

/-- Then impose the original right augmentation square on that same object. -/
def rightPullback := pullback
  (pullback.fst S.left (resolutionπ R N F n) ≫ S.right) (resolutionπ R N G n)

instance rightPullback_isFinitePresentation : S.rightPullback.IsFinitePresentation :=
  commonTwistPullback_isFinitePresentation S.leftPullback (resolutionTerm R N G n)
    (pullback.fst S.left (resolutionπ R N F n) ≫ S.right) (resolutionπ R N G n)

/-- A new genuine finite-twist presentation of the compatible pullback. -/
def presentation : FiniteTwistPresentation R N S.rightPullback :=
  finiteTwistPresentation R N S.rightPullback

def term : (space R N).Modules :=
  twistSum R N (fun _ : Fin S.presentation.rank => -(S.presentation.degree : ℤ))

instance term_isFinitePresentation : S.term.IsFinitePresentation := by
  dsimp [term]
  infer_instance

/-- The actual epimorphism onto the common kernel. -/
def π : S.term ⟶ S.source :=
  S.presentation.map ≫ pullback.fst _ _ ≫ pullback.fst S.left (resolutionπ R N F n)

instance π_epi : Epi S.π := by
  haveI : Epi S.presentation.map := S.presentation.epi
  dsimp [π]
  infer_instance

def leftTermMap : S.term ⟶ resolutionTerm R N F n :=
  S.presentation.map ≫ pullback.fst _ _ ≫ pullback.snd S.left (resolutionπ R N F n)

def rightTermMap : S.term ⟶ resolutionTerm R N G n :=
  S.presentation.map ≫ pullback.snd _ _

/-- Left compatibility is forced by the first actual pullback. -/
theorem leftTermMap_π : S.leftTermMap ≫ resolutionπ R N F n = S.π ≫ S.left := by
  simp only [leftTermMap, π, Category.assoc]
  rw [← pullback.condition]

/-- Right compatibility is forced by the second actual pullback. -/
theorem rightTermMap_π : S.rightTermMap ≫ resolutionπ R N G n = S.π ≫ S.right := by
  simp only [rightTermMap, π, Category.assoc]
  rw [← pullback.condition]

/-- The next common kernel is the literal kernel of the constructed epi.
Its two source maps are genuine kernel lifts of the just-proved squares. -/
def next : CommonTwistStage R N F G (n + 1) where
  source := kernel S.π
  finitePresentation := kernel_isFinitePresentation S.π
  left := kernel.lift (resolutionπ R N F n) (kernel.ι S.π ≫ S.leftTermMap)
      (by rw [Category.assoc, S.leftTermMap_π, ← Category.assoc, kernel.condition,
        CategoryTheory.Limits.zero_comp]) ≫ eqToHom (resolutionKernel_succ R N F n).symm
  right := kernel.lift (resolutionπ R N G n) (kernel.ι S.π ≫ S.rightTermMap)
      (by rw [Category.assoc, S.rightTermMap_π, ← Category.assoc, kernel.condition,
        CategoryTheory.Limits.zero_comp]) ≫ eqToHom (resolutionKernel_succ R N G n).symm

/-- Both next-stage maps retain the original kernel inclusions exactly. -/
theorem next_left_ι : S.next.left ≫ eqToHom (resolutionKernel_succ R N F n) ≫
    kernel.ι (resolutionπ R N F n) = kernel.ι S.π ≫ S.leftTermMap := by
  simp only [next, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    kernel.lift_ι]

theorem next_right_ι : S.next.right ≫ eqToHom (resolutionKernel_succ R N G n) ≫
    kernel.ι (resolutionπ R N G n) = kernel.ι S.π ≫ S.rightTermMap := by
  simp only [next, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    kernel.lift_ι]

end CommonTwistStage

variable (f : F ⟶ G)

/-- The common construction starts with the original source and original
source morphism. Each finite depth is obtained by the concrete next stage. -/
def commonTwistStage : (n : ℕ) → CommonTwistStage R N F G n
  | 0 => ⟨F, inferInstance, 𝟙 F, f⟩
  | n + 1 => (commonTwistStage n).next

def commonTwistTerm (n : ℕ) := (commonTwistStage R N F G f n).term

def commonTwistDifferential (n : ℕ) :
    commonTwistTerm R N F G f (n + 1) ⟶ commonTwistTerm R N F G f n :=
  (commonTwistStage R N F G f (n + 1)).π ≫
    kernel.ι (commonTwistStage R N F G f n).π

/-- Every stage is the original categorical kernel short exact sequence of
the newly constructed epimorphism. This is the finite-resolution exactness
certificate, including its actual common kernel. -/
def commonTwistShortExactRow (n : ℕ) : ShortComplex (space R N).Modules :=
  ShortComplex.kernelSequence (commonTwistStage R N F G f n).π

theorem commonTwistShortExactRow_shortExact (n : ℕ) :
    (commonTwistShortExactRow R N F G f n).ShortExact :=
  kernelSequence_shortExact _

/-- The common augmentation is onto the original source sheaf. -/
def commonTwistAugmentation : commonTwistTerm R N F G f 0 ⟶ F :=
  (commonTwistStage R N F G f 0).π

theorem commonTwist_left_augmentation :
    (commonTwistStage R N F G f 0).leftTermMap ≫ resolutionπ R N F 0 =
      commonTwistAugmentation R N F G f := by
  simpa only [commonTwistStage, Category.comp_id] using
    (commonTwistStage R N F G f 0).leftTermMap_π

theorem commonTwist_right_augmentation :
    (commonTwistStage R N F G f 0).rightTermMap ≫ resolutionπ R N G 0 =
      commonTwistAugmentation R N F G f ≫ f :=
  (commonTwistStage R N F G f 0).rightTermMap_π

/-- The common differential is the actual next presentation followed by
the actual kernel inclusion, so consecutive differentials vanish. -/
theorem commonTwistDifferential_comp (n : ℕ) :
    commonTwistDifferential R N F G f (n + 1) ≫
      commonTwistDifferential R N F G f n = 0 := by
  simp only [commonTwistDifferential, Category.assoc, kernel.condition_assoc,
    CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- The left comparison is a strict map of the original sheaf complexes. -/
theorem commonTwist_left_chain (n : ℕ) :
    commonTwistDifferential R N F G f n ≫
        (commonTwistStage R N F G f n).leftTermMap =
      (commonTwistStage R N F G f (n + 1)).leftTermMap ≫
        s3bTwistDifferential R N F n := by
  let S := commonTwistStage R N F G f n
  change (S.next.π ≫ kernel.ι S.π) ≫ S.leftTermMap =
    S.next.leftTermMap ≫ s3bTwistDifferential R N F n
  rw [Category.assoc, ← S.next_left_ι]
  change S.next.π ≫ S.next.left ≫ eqToHom (resolutionKernel_succ R N F n) ≫
      kernel.ι (resolutionπ R N F n) = _
  rw [← Category.assoc S.next.π S.next.left, ← S.next.leftTermMap_π]
  simp only [s3bTwistDifferential, Category.assoc]

/-- The right comparison is strict for the second original differential. -/
theorem commonTwist_right_chain (n : ℕ) :
    commonTwistDifferential R N F G f n ≫
        (commonTwistStage R N F G f n).rightTermMap =
      (commonTwistStage R N F G f (n + 1)).rightTermMap ≫
        s3bTwistDifferential R N G n := by
  let S := commonTwistStage R N F G f n
  change (S.next.π ≫ kernel.ι S.π) ≫ S.rightTermMap =
    S.next.rightTermMap ≫ s3bTwistDifferential R N G n
  rw [Category.assoc, ← S.next_right_ι]
  change S.next.π ≫ S.next.right ≫ eqToHom (resolutionKernel_succ R N G n) ≫
      kernel.ι (resolutionπ R N G n) = _
  rw [← Category.assoc S.next.π S.next.right, ← S.next.rightTermMap_π]
  simp only [s3bTwistDifferential, Category.assoc]

/-- Only this finite family is needed by the proposed trace-window bridge.
It includes the actual incoming and outgoing boundary stages through N+2;
the precise total-window support comparisons remain separate theorems. -/
def commonTwistTraceWindow : ∀ n : Fin (N + 3), CommonTwistStage R N F G n.val :=
  fun n => commonTwistStage R N F G f n.val

end ArithCoh.SerreLambda
