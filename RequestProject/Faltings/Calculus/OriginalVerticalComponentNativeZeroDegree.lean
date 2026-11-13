module

public import RequestProject.Faltings.Calculus.FiniteSchemeLineSectionsDegreeCore
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentFiniteZeroSchemes
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! Degree independence on the actual native finite zero scheme of a nonzero
original component line section. The scalar action is the literal composite to
the original residue field; no constants-field normalization is introduced. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- On the actual constructed finite zero scheme, every restricted component
line has the same residue-field section dimension as the coordinate algebra. -/
theorem originalVerticalComponent_section_exists_degreeIndependentNativeZeroScheme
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
      ∀ (M : (originalVerticalComponentScheme C x v hx).Modules), LocallyRankOne M →
        let Z := finiteFrameSectionZeroScheme L 𝔘 A s
        let a := finiteFrameSectionZeroImmersion L 𝔘 A s
        let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
        let g := a ≫ originalVerticalComponentToResidueField C x v hx
        let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
        letI : Module k Γ((Scheme.Modules.pullback a).obj M, ⊤) := Module.compHom _ rho
        Module.finrank k Γ((Scheme.Modules.pullback a).obj M, ⊤) =
          Module.finrank k Γ(Z, ⊤) := by
  obtain ⟨𝔘, A, hfin, _⟩ :=
    originalVerticalComponent_section_exists_finiteRegularZeroScheme C x v hx L hL s hs
  refine ⟨𝔘, A, hfin, ?_⟩
  intro M hM
  dsimp only
  letI : Finite ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)) :=
    originalFinitePrime_schemeResidueFinite v
  letI : IsFinite (finiteFrameSectionZeroImmersion L 𝔘 A s ≫
      originalVerticalComponentToResidueField C x v hx) := hfin
  exact finiteScheme_lineSections_finrank_eq
    (k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v))
    (finiteFrameSectionZeroImmersion L 𝔘 A s ≫
      originalVerticalComponentToResidueField C x v hx)
    ((Scheme.Modules.pullback (finiteFrameSectionZeroImmersion L 𝔘 A s)).obj M)
    (pullback_locallyRankOne (finiteFrameSectionZeroImmersion L 𝔘 A s) M hM)

end ArithCoh.Faltings.Calculus
