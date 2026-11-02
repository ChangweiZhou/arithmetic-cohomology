module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.AffineRegularQuotientLengthCore
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper


/-! Finiteness of the native closed subscheme of a regular ideal on a proper
Noetherian curve. The local rings are the actual native quotient rings. The
empty subscheme and unit-equation cases require no exceptions or new premises. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} [IsLocallyNoetherian X]

/-- Regular affine equations make the actual native ideal subscheme locally Artinian. -/
theorem regularIdealSubscheme_isLocallyArtinian
    (hX : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ r ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {r}) :
    IsLocallyArtinian I.subscheme := by
  choose U hU r hr heq using hI
  let V : I.subscheme → I.subscheme.Opens :=
    fun z => I.subschemeι ⁻¹ᵁ (U (I.subschemeι z)).1
  have hV : TopologicalSpace.IsOpenCover V := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro z _
    exact Opens.mem_iSup.mpr ⟨z, hU (I.subschemeι z)⟩
  apply (isLocallyArtinian_iff_of_isOpenCover hV
    (fun z => (U (I.subschemeι z)).2.preimage I.subschemeι)).mpr
  intro z
  letI : IsArtinianRing (Γ(X, U (I.subschemeι z)) ⧸ I.ideal (U (I.subschemeι z))) := by
    rw [heq]
    exact affine_regular_quotient_isArtinianRing hX _ _ (hr (I.subschemeι z))
  exact (I.subschemeObjIso (U (I.subschemeι z))).symm.commRingCatIsoToRingEquiv.isArtinianRing

/-- Compactness makes that same native subscheme Artinian, including when it is empty. -/
theorem regularIdealSubscheme_isArtinian [CompactSpace X]
    (hX : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ r ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {r}) :
    IsArtinianScheme I.subscheme := by
  letI := regularIdealSubscheme_isLocallyArtinian hX I hI
  letI := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  exact ⟨⟩

/-- The actual proper composite from the zero scheme to an affine base is finite. -/
theorem regularIdealSubscheme_toAffine_isFinite [CompactSpace X]
    {Y : Scheme.{0}} [IsAffine Y] (p : X ⟶ Y) [IsProper p]
    (hX : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ r ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {r}) :
    IsFinite (I.subschemeι ≫ p) := by
  letI := regularIdealSubscheme_isArtinian hX I hI
  letI : IsAffine I.subscheme := inferInstance
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

end ArithCoh.TwistGeneration
