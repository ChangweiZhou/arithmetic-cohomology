module

public import RequestProject.SerreLambda.S3BSerreLocalBasis

/-! A genuine ambient affine basis carrying both original line frames for
one source morphism. The equation and omega frame can be shared literally;
the closed-image complement remains included. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L L' : C.X.Modules)
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L')

/-- Original admissible frames survive actual affine refinement. -/
theorem s3bSerreAdmissibleAffine_mono
    {V W : (space (𝓞 K) C.dimension).Opens} (h : W ≤ V) (hW : IsAffineOpen W)
    (hV : s3bSerreAdmissibleAffine C L hL V) : s3bSerreAdmissibleAffine C L hL W := by
  obtain ⟨hv, ⟨a, ha⟩, hframe⟩ := hV
  rcases hframe with hempty | hframe
  · refine ⟨hW, ⟨a, h.trans ha⟩, Or.inl ?_⟩
    apply bot_unique
    simpa only [hempty] using C.embedding.preimage_mono h
  · obtain ⟨d⟩ := hframe
    exact ⟨hW, ⟨a, h.trans ha⟩, Or.inr ⟨d.restrict h hW⟩⟩

/-- Simultaneous original line frames form a basis of the entire ambient
scheme; no point on or off the closed image is omitted. -/
theorem serreSourcePairAffine_isBasis :
    Opens.IsBasis {V : (space (𝓞 K) C.dimension).Opens |
      s3bSerreAdmissibleAffine C L hL V ∧ s3bSerreAdmissibleAffine C L' hL' V} := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨U, hU, hxU, hUW⟩ :=
    (Opens.isBasis_iff_nbhd.mp (s3bSerreAdmissibleAffine_isBasis C L hL)) hx
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (Opens.isBasis_iff_nbhd.mp (s3bSerreAdmissibleAffine_isBasis C L' hL')) hxU
  exact ⟨V, ⟨s3bSerreAdmissibleAffine_mono C L hL hVU hV.1 hU, hV⟩,
    hxV, hVU.trans hUW⟩

/-- On the nonempty-image part of that basis, the two original line frames
may be expressed with exactly the same original equation and omega frames. -/
theorem serreSourcePairAffine_frames
    {V : (space (𝓞 K) C.dimension).Opens}
    (hV : s3bSerreAdmissibleAffine C L hL V)
    (hV' : s3bSerreAdmissibleAffine C L' hL' V)
    (hne : C.embedding ⁻¹ᵁ V ≠ ⊥) :
    ∃ (d : SerreAffineFrameData C L hL V) (d' : SerreAffineFrameData C L' hL' V),
      d.index.1 = d'.index.1 ∧ d.index.2.1 = d'.index.2.1 := by
  obtain ⟨d⟩ := hV.2.2.resolve_left hne
  obtain ⟨e⟩ := hV'.2.2.resolve_left hne
  let d' : SerreAffineFrameData C L' hL' V := {
    index := (d.index.1, d.index.2.1, e.index.2.2)
    affine := d.affine
    equations := d.equations
    omega := d.omega
    line := e.line }
  exact ⟨d, d', rfl, rfl⟩

end ArithCoh.SerreLambda
