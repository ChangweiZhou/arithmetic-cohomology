module

public import RequestProject.SerreLambda.S3BLocalExtConcentration
public import RequestProject.SerreLambda.S3BOffImageVanishing

/-! The actual ambient affine basis on which the S3B dual row is understood.
Image points use the original regular atlas and genuine line frames. Points
off the closed image use the open complement and the checked zero-source law. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
  (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
  {c : ℕ} (A : RegularImmersionAtlas i c)

/-- An actual affine open carries either empty inverse image or simultaneous
original equation, line and standard-twist coordinates. -/
def s3bDualAdmissibleAffine (V : (space R N).Opens) : Prop :=
  IsAffineOpen V ∧ ∃ a : Fin (N + 1), V ≤ stdOpen R N a ∧
    (i ⁻¹ᵁ V = ⊥ ∨ ∃ (j : A.ι) (T : X.Opens),
      V ≤ A.U j ∧ i ⁻¹ᵁ V ≤ T ∧
      Nonempty (L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf))

/-- The regular atlas need only cover the source: the actual closed-image
complement supplies the missing ambient opens. Together these simultaneous
affine charts form a basis of the entire ambient projective scheme. -/
theorem s3bDualAdmissibleAffine_isBasis (hL : LocallyRankOne L) :
    Opens.IsBasis {V : (space R N).Opens | s3bDualAdmissibleAffine i L A V} := by
  classical
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  have hxstd : x ∈ ⨆ a, stdOpen R N a := by rw [standardOpen_covers]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxstd
  by_cases himg : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := himg
    have hyA : y ∈ ⨆ j, i ⁻¹ᵁ A.U j := by rw [A.cover]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hyA
    obtain ⟨T, hyT, ht⟩ := hL y
    obtain ⟨B, hB, hBT⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp T.isOpen
    let O : (space R N).Opens := ⟨B, hB⟩
    have hOT : i ⁻¹ᵁ O = T := by
      apply SetLike.coe_injective
      exact hBT
    have hyO : i y ∈ O := by
      change y ∈ i ⁻¹ᵁ O
      rw [hOT]
      exact hyT
    let W' : (space R N).Opens := (W ⊓ stdOpen R N a) ⊓ (A.U j ⊓ O)
    have hiy : i y ∈ W' := ⟨⟨hx, ha⟩, hj, hyO⟩
    obtain ⟨V, hV, hyV, hVW⟩ :=
      (Opens.isBasis_iff_nbhd.mp (space R N).isBasis_affineOpens) hiy
    refine ⟨V, ⟨hV, a, hVW.trans (inf_le_left.trans inf_le_right),
      Or.inr ⟨j, T, hVW.trans (inf_le_right.trans inf_le_left), ?_, ht⟩⟩,
      hyV, hVW.trans (inf_le_left.trans inf_le_left)⟩
    rw [← hOT]
    exact i.preimage_mono (hVW.trans (inf_le_right.trans inf_le_right))
  · let O : (space R N).Opens :=
      ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let W' : (space R N).Opens := (W ⊓ stdOpen R N a) ⊓ O
    have hx' : x ∈ W' := ⟨⟨hx, ha⟩, himg⟩
    obtain ⟨V, hV, hxV, hVW⟩ :=
      (Opens.isBasis_iff_nbhd.mp (space R N).isBasis_affineOpens) hx'
    have hempty : i ⁻¹ᵁ V = ⊥ := by
      apply bot_unique
      intro y hy
      exact False.elim ((hVW.trans inf_le_right hy) ⟨y, rfl⟩)
    exact ⟨V, ⟨hV, a, hVW.trans (inf_le_left.trans inf_le_right), Or.inl hempty⟩,
      hxV, hVW.trans (inf_le_left.trans inf_le_left)⟩

end ArithCoh.SerreLambda
