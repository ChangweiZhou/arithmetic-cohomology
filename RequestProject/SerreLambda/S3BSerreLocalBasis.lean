module

public import RequestProject.SerreLambda.S3BSerreLocalMap

/-! The original target frames refine to a genuine affine basis of the whole
ambient scheme. The closed-image complement accounts for every missing point. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

/-- Every admissible affine open is off the image or has the original simultaneous frames. -/
def s3bSerreAdmissibleAffine (V : (space (𝓞 K) C.dimension).Opens) : Prop :=
  IsAffineOpen V ∧ (∃ a : Fin (C.dimension + 1), V ≤ stdOpen (𝓞 K) C.dimension a) ∧
    (C.embedding ⁻¹ᵁ V = ⊥ ∨ Nonempty (SerreAffineFrameData C L hL V))

/-- These are a basis of the entire ambient projective scheme, not merely of its closed image. -/
theorem s3bSerreAdmissibleAffine_isBasis :
    Opens.IsBasis {V : (space (𝓞 K) C.dimension).Opens | s3bSerreAdmissibleAffine C L hL V} := by
  classical
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  by_cases himg : x ∈ Set.range C.embedding
  · obtain ⟨y, rfl⟩ := himg
    have hyA : y ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
      rw [C.regularImmersion.cover]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hyA
    have hxstd : C.embedding y ∈ ⨆ a, stdOpen (𝓞 K) C.dimension a := by
      rw [standardOpen_covers]
      trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxstd
    let T := lineInverseCover L hL y
    have hyT : y ∈ T := (hL y).choose_spec.1
    obtain ⟨B, hB, hBT⟩ :=
      C.embedding.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp T.isOpen
    let O : (space (𝓞 K) C.dimension).Opens := ⟨B, hB⟩
    have hOT : C.embedding ⁻¹ᵁ O = T := by
      apply SetLike.coe_injective
      exact hBT
    have hyO : C.embedding y ∈ O := by
      change y ∈ C.embedding ⁻¹ᵁ O
      rw [hOT]
      exact hyT
    let W' : (space (𝓞 K) C.dimension).Opens :=
      (W ⊓ stdOpen (𝓞 K) C.dimension a) ⊓ (C.regularImmersion.U j ⊓ O)
    have hiy : C.embedding y ∈ W' := ⟨⟨hx, ha⟩, hj, hyO⟩
    obtain ⟨V, hV, hyV, hVW⟩ :=
      (Opens.isBasis_iff_nbhd.mp (space (𝓞 K) C.dimension).isBasis_affineOpens) hiy
    have hVT : C.embedding ⁻¹ᵁ V ≤ T := by
      rw [← hOT]
      exact C.embedding.preimage_mono (hVW.trans (inf_le_right.trans inf_le_right))
    exact ⟨V, ⟨hV, ⟨a, hVW.trans (inf_le_left.trans inf_le_right)⟩, Or.inr ⟨{
      index := (j, a, y)
      affine := hV
      equations := hVW.trans (inf_le_right.trans inf_le_left)
      omega := hVW.trans (inf_le_left.trans inf_le_right)
      line := hVT }⟩⟩, hyV, hVW.trans (inf_le_left.trans inf_le_left)⟩
  · let O : (space (𝓞 K) C.dimension).Opens :=
      ⟨(Set.range C.embedding)ᶜ, C.embedding.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxstd : x ∈ ⨆ a, stdOpen (𝓞 K) C.dimension a := by
      rw [standardOpen_covers]
      trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxstd
    have hx' : x ∈ (W ⊓ stdOpen (𝓞 K) C.dimension a) ⊓ O := ⟨⟨hx, ha⟩, himg⟩
    obtain ⟨V, hV, hxV, hVW⟩ :=
      (Opens.isBasis_iff_nbhd.mp (space (𝓞 K) C.dimension).isBasis_affineOpens) hx'
    have hempty : C.embedding ⁻¹ᵁ V = ⊥ := by
      apply bot_unique
      intro y hy
      exact False.elim ((hVW.trans inf_le_right hy) ⟨y, rfl⟩)
    exact ⟨V, ⟨hV, ⟨a, hVW.trans (inf_le_left.trans inf_le_right)⟩, Or.inl hempty⟩,
      hxV, hVW.trans (inf_le_left.trans inf_le_left)⟩

end ArithCoh.SerreLambda
