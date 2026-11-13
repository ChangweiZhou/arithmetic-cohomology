module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentProjectiveLineFP
public import RequestProject.TwistGeneration.NonzeroPreimageTwistedSectionsCore


/-! Actual nonzero sections for the original component line and structure sheaf
at one common sufficiently positive projective twist. No constants-field
normalization, finite-field point avoidance or cohomology vanishing is used. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The literal original component contains the original height-one point. -/
theorem originalVerticalComponent_nonempty
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    Nonempty (originalVerticalComponentScheme C x v hx) := by
  have h : x.1 ∈ Set.range (originalVerticalComponentImmersion C x v hx) := by
    rw [originalVerticalComponentImmersion_range]
    exact subset_closure (Set.mem_singleton x.1)
  obtain ⟨z, -⟩ := h
  exact ⟨z⟩

/-- Every sufficiently positive literal projective twist has a nonzero actual
component section. The needed pushforward quasicoherence follows from the
proved finite-presentation endpoint, not from an added hypothesis. -/
theorem originalVerticalComponent_eventually_nonzero_twisted_section
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ s : Γ(preimageProjectiveTwistedModule (𝓞 K) C.dimension
        (originalVerticalComponent_projectiveEmbedding C x v hx) L m, ⊤), s ≠ 0 := by
  letI := originalVerticalComponent_nonempty C x v hx
  letI := originalVerticalComponent_isSeparated C x v hx
  letI := originalVerticalComponent_projectiveEmbedding_isClosed C x v hx
  letI := originalVerticalComponent_anyLine_pushforward_isFinitePresentation C x v hx L hL
  exact exists_eventually_nonzero_preimage_twisted_section (𝓞 K) C.dimension
    (originalVerticalComponent_projectiveEmbedding C x v hx) L hL

/-- The actual structure sheaf has its tautological rank-one frame. -/
theorem originalUnit_locallyRankOne (X : Scheme.{0}) :
    LocallyRankOne (SheafOfModules.unit X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : X.Opens).ι

/-- Both original lines have nonzero sections at every common sufficiently
positive twist. Taking a maximum works over the intrinsic finite field too. -/
theorem originalVerticalComponent_common_nonzero_twisted_sections
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let X := originalVerticalComponentScheme C x v hx
    let b := originalVerticalComponent_projectiveEmbedding C x v hx
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∃ s : Γ(preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m, ⊤), s ≠ 0) ∧
      (∃ t : Γ(preimageProjectiveTwistedModule (𝓞 K) C.dimension b
        (SheafOfModules.unit X.ringCatSheaf) m, ⊤), t ≠ 0) := by
  dsimp only
  obtain ⟨mL, hmL⟩ := originalVerticalComponent_eventually_nonzero_twisted_section C x v hx L hL
  obtain ⟨mO, hmO⟩ := originalVerticalComponent_eventually_nonzero_twisted_section C x v hx
    (SheafOfModules.unit _) (originalUnit_locallyRankOne _)
  refine ⟨max mL mO, fun m hm => ?_⟩
  exact ⟨hmL m ((le_max_left _ _).trans hm), hmO m ((le_max_right _ _).trans hm)⟩

end ArithCoh.Faltings.Calculus
