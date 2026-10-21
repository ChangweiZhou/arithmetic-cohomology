module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.FiniteFrameSectionIdealCore
public import RequestProject.TwistGeneration.IntegralLineSectionRegularCore
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore


/-! The actual native zero immersion of a nonzero line section has regular
local equations. Compactness derives the finite affine atlas from genuine
local rank-one frames. Unit equations are allowed; finiteness is not asserted. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} [IsIntegral X] [X.IsSeparated] (L : X.Modules)

/-- Every point has the literal coordinate equation of the same zero immersion. -/
theorem finiteFrameSectionZeroImmersion_regularLocalEquations
    (hL : LocallyRankOne L) (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)
    (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ r ∈ nonZeroDivisors Γ(X, U),
        (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  intro x
  have hx : x ∈ (⨆ i, 𝔘.U i) := by
    rw [𝔘.covers]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  letI : Nonempty (𝔘.U i) := ⟨⟨x, hi⟩⟩
  refine ⟨⟨𝔘.U i, 𝔘.isAffine i⟩, hi,
    (A i).e (𝔘.U i) le_rfl (moduleRes L le_top s), ?_, ?_⟩
  · exact line_globalSection_coordinate_mem_nonZeroDivisors L hL s hs (𝔘.U i) (A i)
  · exact finiteFrameSectionZeroImmersion_ideal L 𝔘 A s i

/-- The finite atlas is obtained from compactness and the actual line frames. -/
theorem lineSection_exists_regular_nativeZeroScheme [CompactSpace X]
    (hL : LocallyRankOne L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘),
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
        ∃ r ∈ nonZeroDivisors Γ(X, U),
          (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  obtain ⟨𝔘, ⟨A⟩⟩ := ArithCoh.ClosedImmersion.exists_finiteAffineAtlas L
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL)
  exact ⟨𝔘, A, finiteFrameSectionZeroImmersion_regularLocalEquations L hL 𝔘 A s hs⟩

end ArithCoh.TwistGeneration
