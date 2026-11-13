import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.TwistGeneration.KernelLinearSequencesCore

/-! Private direct vertical RR application, SOURCE ONLY / UNCOMPILED.
ROW-FIRST CHECK ONLY. The original literal vertical restriction row supplies all five maps.
No finite-set or residue-field finiteness declaration is imported or used.
Both supported H0 and H1 are retained. No Haar/chi identity, determinant
norm, rational-isomorphism scalar, or exactness premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus ArithCoh.DRR ArithCoh.TwistGeneration
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual kernel of the original component restriction, cancelled by
its own checked original ideal. No native-image immersion is substituted. -/
noncomputable def directVerticalOriginalKernelIso :
    ArithCoh.DRR.Divisor.twistDown
      (originalVerticalComponentImmersion C x v hx)
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) ≅ N :=
  (ArithCoh.DRR.Divisor.twistDownIdealTensorIso
    (originalVerticalComponentImmersion C x v hx)
    (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN)
    (originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN)).symm ≪≫
    originalRegularModel_verticalPositiveTwist_cancel C hregular hdim x v hx N hN

/-- Literal original row N -> N(V) -> i_*i^*N(V), not a supplied row. -/
noncomputable def directVerticalOriginalRow : ShortComplex C.X.Modules := by
  let S := ArithCoh.DRR.Divisor.insertionSequence
    (originalVerticalComponentImmersion C x v hx)
    (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN)
  exact ShortComplex.mk
    ((directVerticalOriginalKernelIso C hregular hdim x v hx N hN).inv ≫ S.f)
    S.g (by rw [Category.assoc, S.zero, comp_zero])

noncomputable def directVerticalOriginalRowIso :
    ArithCoh.DRR.Divisor.insertionSequence
      (originalVerticalComponentImmersion C x v hx)
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) ≅
    directVerticalOriginalRow C hregular hdim x v hx N hN := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
  let e := directVerticalOriginalKernelIso C hregular hdim x v hx N hN
  refine ShortComplex.isoMk e (Iso.refl M)
    (Iso.refl (ArithCoh.DRR.Divisor.restrictQuot i M)) ?_ ?_
  · change e.hom ≫ (e.inv ≫ (ArithCoh.DRR.Divisor.insertionSequence i M).f) =
      (ArithCoh.DRR.Divisor.insertionSequence i M).f ≫ 𝟙 M
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    exact (Category.comp_id ((ArithCoh.DRR.Divisor.insertionSequence i M).f)).symm
  · change (𝟙 M) ≫ (ArithCoh.DRR.Divisor.insertionSequence i M).g =
      (ArithCoh.DRR.Divisor.insertionSequence i M).g ≫
        𝟙 (ArithCoh.DRR.Divisor.restrictQuot i M)
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The quotient arrow is literally the original restriction unit. -/
theorem directVerticalOriginalRow_g :
    (directVerticalOriginalRow C hregular hdim x v hx N hN).g =
      (Scheme.Modules.pullbackPushforwardAdjunction
        (originalVerticalComponentImmersion C x v hx)).unit.app
          (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) := rfl

/-- Exactness comes from the actual original closed immersion and kernel,
with neither an exactness premise nor any quotient H1-vanishing premise. -/
theorem directVerticalOriginalRow_shortExact :
    (directVerticalOriginalRow C hregular hdim x v hx N hN).ShortExact := by
  let i := originalVerticalComponentImmersion C x v hx
  let M := originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hM : LocallyRankOne M :=
    originalRegularModel_verticalPositiveTwist_locallyRankOne C hregular hdim x v hx N hN
  have hEpi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) :=
    ArithCoh.DRR.Divisor.closedImmersion_unit_epi i M hM
  have hS : (ArithCoh.DRR.Divisor.insertionSequence i M).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.kernelSequence_exact
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M))
      (inferInstance) hEpi
  exact ShortComplex.shortExact_of_iso
    (directVerticalOriginalRowIso C hregular hdim x v hx N hN) hS

private abbrev verticalRow := directVerticalOriginalRow
  C hregular hdim x v hx N hN
private abbrev verticalAbRow :=
  (verticalRow C hregular hdim x v hx N hN).map (moduleSheafToAb C.X)
private theorem verticalAbRow_exact :
    (verticalAbRow C hregular hdim x v hx N hN).ShortExact :=
  (directVerticalOriginalRow_shortExact
    C hregular hdim x v hx N hN).map_of_exact (moduleSheafToAb C.X)

private abbrev verticalA (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₁ q
private abbrev verticalB (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₂ q
private abbrev verticalQ (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₃ q
private abbrev verticalActA := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₁
private abbrev verticalActB := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₂
private abbrev verticalActQ := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₃

private theorem vertical_f_comm (r : 𝓞 K) :
    (verticalActA C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).f =
      (verticalAbRow C hregular hdim x v hx N hN).f ≫
        (verticalActB C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).f r
private theorem vertical_g_comm (r : 𝓞 K) :
    (verticalActB C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).g =
      (verticalAbRow C hregular hdim x v hx N hN).g ≫
        (verticalActQ C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).g r

private def verticalF (q : ℕ) :
    verticalA C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalB C hregular hdim x v hx N hN q :=
  H'mapR (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).f
    (vertical_f_comm C hregular hdim x v hx N hN) q ⊤
private def verticalG (q : ℕ) :
    verticalB C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalQ C hregular hdim x v hx N hN q :=
  H'mapR (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).g
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤
private def verticalDelta :
    verticalQ C hregular hdim x v hx N hN 0 →ₗ[𝓞 K]
      verticalA C hregular hdim x v hx N hN 1 :=
  extConnR (verticalAbRow_exact C hregular hdim x v hx N hN)
    (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤

local notation "A" q => verticalA C hregular hdim x v hx N hN q
local notation "B" q => verticalB C hregular hdim x v hx N hN q
local notation "Q" q => verticalQ C hregular hdim x v hx N hN q
local notation "f" q => verticalF C hregular hdim x v hx N hN q
local notation "g" q => verticalG C hregular hdim x v hx N hN q
local notation "δ" => verticalDelta C hregular hdim x v hx N hN

private theorem vertical_f0_injective : Function.Injective (f 0) :=
  H'mapR_f_zero_injective (verticalAbRow_exact C hregular hdim x v hx N hN)
    _ _ (vertical_f_comm C hregular hdim x v hx N hN) ⊤

private theorem vertical_fg_exact (q : ℕ) : Function.Exact (f q) (g q) :=
  LinearMap.exact_iff.mpr (range_H'mapR_f_eq_ker_H'mapR_g
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤).symm
private theorem vertical_gδ_exact : Function.Exact (g 0) δ :=
  LinearMap.exact_iff.mpr (range_H'mapR_g_eq_ker_extConnR
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤).symm
private theorem vertical_δf_exact : Function.Exact δ (f 1) :=
  LinearMap.exact_iff.mpr (range_extConnR_eq_ker_H'mapR_f
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) ⊤ 0).symm

/-- All actual maps through QH1; the terminal surjectivity proof is kept
separately with its actual ArithmeticAmplitude import, not assumed here. -/
private theorem literalVerticalFiveMapFirstApplication :
    Function.Injective (f 0) ∧
    Function.Exact (f 0) (g 0) ∧
    Function.Exact (g 0) δ ∧
    Function.Exact δ (f 1) ∧
    Function.Exact (f 1) (g 1) :=
  ⟨vertical_f0_injective C hregular hdim x v hx N hN,
    vertical_fg_exact C hregular hdim x v hx N hN 0,
    vertical_gδ_exact C hregular hdim x v hx N hN,
    vertical_δf_exact C hregular hdim x v hx N hN,
    vertical_fg_exact C hregular hdim x v hx N hN 1⟩

end ArithCoh.Faltings.RiemannRochConstruction
