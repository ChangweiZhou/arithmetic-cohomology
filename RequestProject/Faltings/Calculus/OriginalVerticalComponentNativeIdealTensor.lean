module

public import RequestProject.TwistGeneration.NativeZeroIdealTensorCore
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentFiniteZeroSchemes

/-! The finite regular zero scheme of an original component line section has
its actual ideal identified with the inverse line, with the literal inclusion
and tensor-inclusion square retained. Integrality and the finite atlas are
obtained from the original component, and the intrinsic residue field is unchanged. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- An actual nonzero component line section gives a finite regular native zero
scheme whose original ideal and tensor inclusion have the section normalization. -/
theorem originalVerticalComponent_section_exists_normalizedNativeIdeal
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
      LocallyRankOne (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) ∧
      (∀ y : originalVerticalComponentScheme C x v hx,
        ∃ U : (originalVerticalComponentScheme C x v hx).affineOpens, y ∈ U.1 ∧
          ∃ r ∈ nonZeroDivisors Γ(originalVerticalComponentScheme C x v hx, U),
            (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal U = Ideal.span {r}) ∧
      ∃ eInv : chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) ≅
          immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s),
        eInv.hom ≫ immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s) =
          inverseLineSectionToUnit L 𝔘.U A s 𝔘.covers ∧
        ∃ eTensor : sheafTensor L
            (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≅
            SheafOfModules.unit (originalVerticalComponentScheme C x v hx).ringCatSheaf,
          sheafTensorMap (𝟙 L)
              (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≫
            (sheafTensorRightUnitIso L).hom = eTensor.hom ≫ sectionUnitMap L s := by
  letI := originalVerticalComponent_isIntegral C x v hx
  letI := originalVerticalComponent_isSeparated C x v hx
  obtain ⟨𝔘, A, hfinite, hreg⟩ :=
    originalVerticalComponent_section_exists_finiteRegularZeroScheme C x v hx L hL s hs
  exact ⟨𝔘, A, hfinite, nativeZeroIdeal_locallyRankOne L 𝔘 A s hL hs, hreg,
    inverseLineNativeZeroIdealIso L 𝔘 A s hL hs,
    inverseLineNativeZeroIdealIso_inclusion L 𝔘 A s hL hs,
    lineNativeZeroIdealTensorIso L 𝔘 A s hL hs,
    lineNativeZeroIdealTensorIso_inclusion L 𝔘 A s hL hs⟩

end ArithCoh.Faltings.Calculus
