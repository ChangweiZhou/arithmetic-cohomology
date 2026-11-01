module

public import RequestProject.TwistGeneration.RegularSectionZeroSchemeCore
public import RequestProject.TwistGeneration.ModuleChartTensorCore
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentIntegral

/-! Regular local equations for the actual zero schemes of nonzero positive
sections on the original integral component. The finite atlas, integrality,
and positive-twist line property are derived, with the intrinsic field intact.
No finite-over-field or Riemann--Roch conclusion is claimed. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The exact positive component twist is a line through its proved tensor map. -/
theorem originalVerticalComponent_twistedLine_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (m : ℕ) :
    LocallyRankOne (preimageProjectiveTwistedModule (𝓞 K) C.dimension
      (originalVerticalComponent_projectiveEmbedding C x v hx) L m) := by
  let b := originalVerticalComponent_projectiveEmbedding C x v hx
  have hcover : (⨆ j, b ⁻¹ᵁ standardOpen (𝓞 K) C.dimension j) = ⊤ := by
    apply top_unique
    intro z _
    have hz : b z ∈ (⨆ j, standardOpen (𝓞 K) C.dimension j) := by
      rw [standardOpen_covers]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  exact moduleChartModule_locallyRankOne
    ((coordinatePowerCocycle (𝓞 K) C.dimension (m : ℤ)).comap b) L hcover hL

/-- A nonzero section of any actual component line gives its own native regular zero immersion. -/
theorem originalVerticalComponent_section_exists_regularZeroScheme
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ (𝔘 : FiniteAffineCover (originalVerticalComponentScheme C x v hx))
      (A : LineBundleAtlas L 𝔘),
      ∀ y : originalVerticalComponentScheme C x v hx,
        ∃ U : (originalVerticalComponentScheme C x v hx).affineOpens, y ∈ U.1 ∧
          ∃ r ∈ nonZeroDivisors Γ(originalVerticalComponentScheme C x v hx, U),
            (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  letI := originalVerticalComponent_isIntegral C x v hx
  letI := originalVerticalComponent_isSeparated C x v hx
  letI := originalVerticalComponent_compactSpace C x v hx
  exact lineSection_exists_regular_nativeZeroScheme L hL s hs

/-- Every sufficiently positive component twist has an actual nonzero section
and its constructed regular zero immersion, without a supplied finite atlas. -/
theorem originalVerticalComponent_eventually_regularSectionZeroSchemes
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let X := originalVerticalComponentScheme C x v hx
    let b := originalVerticalComponent_projectiveEmbedding C x v hx
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      let Lm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m
      ∃ (s : Γ(Lm, ⊤)), s ≠ 0 ∧
        ∃ (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas Lm 𝔘),
          ∀ y : X, ∃ U : X.affineOpens, y ∈ U.1 ∧
            ∃ r ∈ nonZeroDivisors Γ(X, U),
              (finiteFrameSectionZeroImmersion Lm 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  dsimp only
  obtain ⟨m₀, hm⟩ := originalVerticalComponent_eventually_nonzero_twisted_section C x v hx L hL
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨s, hs⟩ := hm m h
  exact ⟨s, hs, originalVerticalComponent_section_exists_regularZeroScheme C x v hx
    _ (originalVerticalComponent_twistedLine_locallyRankOne C x v hx L hL m) s hs⟩

end ArithCoh.Faltings.Calculus
