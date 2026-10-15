module

public import RequestProject.TwistGeneration.RegularIdealSubschemeFiniteCore
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentSectionZeroSchemes
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentDimension

/-! The native zero schemes of nonzero line sections on the original component
are finite over its actual residue field. No enlargement or identification of
the constants field is made, and no degree or cohomological formula is asserted. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- Every actual nonzero component line section has a regular zero immersion
whose composite to the original residue-field spectrum is finite. -/
theorem originalVerticalComponent_section_exists_finiteRegularZeroScheme
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ (𝔘 : FiniteAffineCover (originalVerticalComponentScheme C x v hx))
      (A : LineBundleAtlas L 𝔘),
      IsFinite (finiteFrameSectionZeroImmersion L 𝔘 A s ≫
        originalVerticalComponentToResidueField C x v hx) ∧
      ∀ y : originalVerticalComponentScheme C x v hx,
        ∃ U : (originalVerticalComponentScheme C x v hx).affineOpens, y ∈ U.1 ∧
          ∃ r ∈ nonZeroDivisors Γ(originalVerticalComponentScheme C x v hx, U),
            (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  letI := originalVerticalComponent_isLocallyNoetherian C x v hx
  letI := originalVerticalComponent_compactSpace C x v hx
  letI := originalVerticalComponentToResidueField_isProper C x v hx
  obtain ⟨𝔘, A, hreg⟩ :=
    originalVerticalComponent_section_exists_regularZeroScheme C x v hx L hL s hs
  refine ⟨𝔘, A, ?_, hreg⟩
  change IsFinite ((finiteFrameSectionIdeal L 𝔘 A s).subschemeι ≫
    originalVerticalComponentToResidueField C x v hx)
  apply regularIdealSubscheme_toAffine_isFinite
    (originalVerticalComponentToResidueField C x v hx)
    (originalVerticalComponent_topologicalKrullDim_le_one C x v hx)
    (finiteFrameSectionIdeal L 𝔘 A s)
  intro y
  obtain ⟨U, hy, r, hr, heq⟩ := hreg y
  exact ⟨U, hy, r, hr, by simpa only [finiteFrameSectionZeroImmersion,
    Scheme.IdealSheafData.ker_subschemeι] using heq⟩

/-- At every sufficiently positive twist there is an actual nonzero section
with its native finite regular zero scheme over the original residue field. -/
theorem originalVerticalComponent_eventually_finiteRegularZeroSchemes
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
          IsFinite (finiteFrameSectionZeroImmersion Lm 𝔘 A s ≫
            originalVerticalComponentToResidueField C x v hx) ∧
          ∀ y : X, ∃ U : X.affineOpens, y ∈ U.1 ∧
            ∃ r ∈ nonZeroDivisors Γ(X, U),
              (finiteFrameSectionZeroImmersion Lm 𝔘 A s).ker.ideal U = Ideal.span {r} := by
  dsimp only
  obtain ⟨m₀, hm⟩ := originalVerticalComponent_eventually_nonzero_twisted_section C x v hx L hL
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨s, hs⟩ := hm m h
  exact ⟨s, hs, originalVerticalComponent_section_exists_finiteRegularZeroScheme C x v hx
    _ (originalVerticalComponent_twistedLine_locallyRankOne C x v hx L hL m) s hs⟩

end ArithCoh.Faltings.Calculus
