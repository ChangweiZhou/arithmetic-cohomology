module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeCartier
public import Mathlib.RingTheory.Localization.Module

/-! Native local rank one of the original component immersion ideal sheaf.
Off support, the actual affine kernel is the unit ideal. Its singleton basis
is transported through the checked section-kernel comparison and localized
at one, then passed to the checked actual-basic-open frame construction.
The support and complement cover gives local rank one of immersionIdealSheaf,
without a legacy ideal-module API. Verification status is recorded separately. -/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Module
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The actual immersion ideal sheaf has a genuine unit frame around every
point outside the original component, derived from its literal unit ideal. -/
theorem originalVerticalComponent_away_hasNativeSheafLineFrame
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (y : C.X) (hy : y ∉ closure ({x.1} : Set C.X)) :
    let i := originalVerticalComponentImmersion C x v hx
    ∃ (W : C.X.Opens), y ∈ W ∧
      Nonempty ((immersionIdealSheaf i).restrict W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  obtain ⟨U, hU, hyU, hTop⟩ :=
    originalVerticalComponent_away_exists_affineUnitIdeal C x v hx y hy
  let R := Γ(C.X,U)
  have hkernel : RingHom.ker (i.app U).hom = ⊤ := by
    simpa only [Scheme.Hom.ker_apply] using hTop
  let bKernel : Basis Unit R (RingHom.ker (i.app U).hom) := by
    rw [hkernel]
    exact (Basis.singleton Unit R).map
      (Submodule.topEquiv : (⊤ : Submodule R R) ≃ₗ[R] R).symm
  let bSections : Basis Unit R Γ(immersionIdealSheaf i,U) :=
    bKernel.map (immersionIdealSectionsIso i U).toLinearEquiv.symm
  let bLocalized : Basis Unit (Localization (.powers (1 : R)))
      (LocalizedModule (.powers (1 : R)) Γ(immersionIdealSheaf i,U)) :=
    bSections.ofIsLocalizedModule (Localization (.powers (1 : R)))
      (.powers (1 : R))
      (LocalizedModule.mkLinearMap (.powers (1 : R)) Γ(immersionIdealSheaf i,U))
  refine ⟨C.X.basicOpen (1 : R), ?_, ?_⟩
  · simpa only [Scheme.basicOpen_one] using hyU
  · exact ⟨originalVerticalComponent_originalBasicOpenIdealLineFrame
      C x v hx U hU 1 bLocalized⟩

/-- The literal original immersion ideal sheaf is locally rank one at every
surface point, combining its checked component frames with native unit frames. -/
theorem originalRegularModel_componentImmersionIdeal_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    LocallyRankOne (immersionIdealSheaf (originalVerticalComponentImmersion C x v hx)) := by
  intro y
  by_cases hy : y ∈ closure ({x.1} : Set C.X)
  · have hyRange : y ∈ Set.range (originalVerticalComponentImmersion C x v hx) := by
      rw [originalVerticalComponentImmersion_range C x v hx]
      exact hy
    obtain ⟨z, hz⟩ := hyRange
    subst y
    obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
      (show originalVerticalComponentImmersion C x v hx z ∈ (⊤ : C.X.Opens) from trivial)
    exact originalRegularModel_componentIdeal_existsActualOpenLineFrame
      C hregular hdim x v hx U hU z hzU
  · exact originalVerticalComponent_away_hasNativeSheafLineFrame C x v hx y hy

end ArithCoh.Faltings.Calculus
