import FaltingsNoetherTheorem6Lambda          -- `faltingsCanonicalLambdaOmega(2)`, `lambdaLattice`
import FaltingsRRActualH0TorsionDirect        -- `originalArithmeticH0_isTorsionFree_direct`
import FaltingsRiemannRochBaseChange          -- `arithmeticPointH0/H1`
import FaltingsRRActualGlobalIso              -- `omegaAdjKaehlerIso`
import RequestProject.Deligne.FRR.LambdaH1Omega
import RequestProject.Deligne.FRR.LambdaH1OmegaSq
import RequestProject.Deligne.FRR.LambdaLine

/-! UNCOMPILED consumer adapter (FRR branch `claude/gifted-allen-66nogn`), § Lambda, rows N11 / X02
(`hlam1`, `hlam2` interpretation: `λ(RΓ(ω̂)) = λ(p_*ω)`, `λ(RΓ(2ω̂)) = λ(p_*ω^{⊗2})`).
Producer: `codex/mumford-branch`, RequestProject/Deligne/FRR/Lambda*.lean (compiled; receipt
verification/universal_weierstrass/RECEIPT_2026-10-31_LAM_lambda_detH0.txt).

Every core is stated in exactly the shape of FRR's
`ArithCoh.Faltings.Lambda.RGamma.lambdaLattice` (`rr/FaltingsLambdaRGammaLine.lean`):
`frrLambdaFrac` is `ActualRR.fractionalCoordinates` (the same term), and `hqDetIdeal C L hL q` is
`(IntegralDeterminantData.ofBasis (𝓞 K) K (HR … q) (originalHRBasis C L hL q)).lattice`. The proofs
below `unfold` FRR's definitions and apply the cores; nothing is assumed beyond
* item 1: the named classical input `ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C` and its own
  premise `hCF` (`H¹(X, 𝒪)` torsion-free, cohomological flatness; see docs/FALTINGS_FRR_ROWS.md § Lambda);
* item 2: the two named classical inputs `FrrLambdaTopBaseChange`, `FrrLambdaFibreH1Vanishing` at
  `F = O(ω̂ + ω̂)` (RelativeDualityTrace does NOT imply `H¹(X, ω^{⊗2}) = 0`: see LambdaH1OmegaSq.lean).

Frames (explicit, FRR's): a place `w`, `σ = w.embedding`, `e = omegaAdjKaehlerIso X.C σ X.smooth`,
`b0 = arithmeticPointH0`, `b1 = arithmeticPointH1`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Lambda.RGamma
open ArithCoh.Faltings.Noether ArithCoh.Deligne.FRR
open scoped nonZeroDivisors

local macro "chiCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K) (w : InfinitePlace K)

local notation "Ω̂" => RR.divisorSheaf X.C₀ X.regular X.dim (faltingsCanonicalOmegaHat X)
local notation "Ω̂2" => RR.divisorSheaf X.C₀ X.regular X.dim
  (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)

theorem RR.unitSheaf_locallyRankOne : LocallyRankOne (SheafOfModules.unit X.C.X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.C.X.Opens).ι⟩⟩

/-- `H¹(X, O(ω̂)) ≅ 𝓞_K` by the trace (`faltingsCanonicalEOmegaHat X : O(ω̂) ≅ omegaAdj X.C`). -/
def RR.lambdaH1OmegaHatEquiv (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    HR (baseHom X.C.f) Ω̂ 1 ≃ₗ[𝓞 K] 𝓞 K :=
  frrLambdaH1Equiv X.C w.embedding X.geomIrred X.smooth (ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso X.C w.embedding X.smooth)
    (arithmeticPointH0 X.C₀ w.embedding _ (RR.unitSheaf_locallyRankOne X))
    (arithmeticPointH1 X.C₀ w.embedding _ (omegaAdj_locallyRankOne X.C)) hRD hCF
    (faltingsCanonicalEOmegaHat X)

/-- `u = det_{b₁}(1 ⊗ g)`, `g ∈ H¹(X, O(ω̂))` the class of trace `1`, `b₁` FRR's generic basis. -/
def RR.lambdaOmegaGenCoord (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) : K :=
  frrLambdaGenCoord (RR.lambdaH1OmegaHatEquiv X w hRD hCF)
    ((chiCoord% originalHRBasis) X.C₀ Ω̂ (RR.divisorSheaf_locallyRankOne _ _ _ _) 1)

theorem RR.lambdaOmegaGenCoord_ne_zero (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    RR.lambdaOmegaGenCoord X w hRD hCF ≠ 0 :=
  frrLambda_genCoord_ne_zero _ _

/-- **Item 1, lattice**: the lattice of `λ₁ = λ(RΓ(X, ω̂))` is `𝔡(H⁰(X, O(ω̂)))·(u)⁻¹`. -/
theorem RR.faltingsCanonicalLambdaOmega_lattice
    (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    (faltingsCanonicalLambdaOmega X).lattice =
      (ActualRR.fractionalCoordinates (hqDetIdeal X.C₀ Ω̂ (RR.divisorSheaf_locallyRankOne _ _ _ _) 0) :
          FractionalIdeal (𝓞 K)⁰ K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (RR.lambdaOmegaGenCoord X w hRD hCF)⁻¹ := by
  have hL := RR.divisorSheaf_locallyRankOne X.C₀ X.regular X.dim (faltingsCanonicalOmegaHat X)
  haveI := (chiCoord% originalHRFinite) X.C₀ Ω̂ hL 0
  haveI := (chiCoord% originalHRFinite) X.C₀ Ω̂ hL 1
  haveI := originalArithmeticH0_isTorsionFree_direct X.C₀ Ω̂ hL
  haveI := hqTorsion_finite X.C₀ Ω̂ hL 0
  haveI := hqTorsion_finite X.C₀ Ω̂ hL 1
  change lambdaLattice X.C₀ Ω̂ hL = _
  unfold lambdaLattice hqDetIdeal torsionFractional
  exact frrLambda_omega_lattice X.C w.embedding X.geomIrred X.smooth _ _ _ _ _
    (faltingsCanonicalEOmegaHat X) _ _ _ _ (torsionIdeal_absNorm _) (torsionIdeal_absNorm _)

/-- **`λ(p_*ω)` = `det H⁰(X, O(ω̂))`**, metrized through `H¹(X, ω) ≅ 𝓞_K`: lattice `𝔡(H⁰)` in the
coordinate `det b₀ ⊗ g^∨`, log-metric `log ν_w(vol) − log |u|_w`. No free field. -/
def RR.faltingsCanonicalDetH0OmegaLine
    (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    ArithCoh.Parshin.MetrizedFractionalLine K :=
  frrLambdaRescaledLine
    (ActualRR.fractionalCoordinates (hqDetIdeal X.C₀ Ω̂ (RR.divisorSheaf_locallyRankOne _ _ _ _) 0))
    (Units.ne_zero _) (faltingsCanonicalLambdaOmega X).logMetric (RR.lambdaOmegaGenCoord X w hRD hCF)

/-- **Item 1**: `λ(RΓ(X, ω̂)) = λ(p_*ω)` as metrized lines (reframed by `u`), and the degrees agree. -/
theorem RR.faltingsCanonicalLambdaOmega_eq_detH0
    (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    faltingsCanonicalLambdaOmega X =
      (RR.faltingsCanonicalDetH0OmegaLine X w hRD hCF).reframe _
        (RR.lambdaOmegaGenCoord_ne_zero X w hRD hCF) :=
  frrLambda_line_eq_reframe _ _ _ _ (RR.faltingsCanonicalLambdaOmega_lattice X w hRD hCF)

theorem RR.faltingsCanonicalLambdaOmega_degree_detH0
    (hRD : ArithCoh.Deligne.A06.T3.RelativeDualityTrace X.C)
    (hCF : Module.IsTorsionFree (𝓞 K)
      (HR (baseHom X.C.f) (SheafOfModules.unit X.C.X.ringCatSheaf) 1)) :
    (faltingsCanonicalLambdaOmega X).degree = (RR.faltingsCanonicalDetH0OmegaLine X w hRD hCF).degree :=
  frrLambda_degree_eq_rescaled _ _ _ (RR.lambdaOmegaGenCoord_ne_zero X w hRD hCF)
    (RR.faltingsCanonicalLambdaOmega_lattice X w hRD hCF)

/-! ### Item 2: `H¹(X, ω^{⊗2}) = 0`, `λ(RΓ(2ω̂)) = det H⁰(ω^{⊗2})` -/

/-- Item 2's two named classical inputs at FRR's `O(ω̂ + ω̂)`. -/
def RR.FaltingsOmegaSqVanishingInputs : Prop :=
  FrrLambdaTopBaseChange X.C₀ Ω̂2 ∧ FrrLambdaFibreH1Vanishing X.C₀ Ω̂2

theorem RR.faltingsCanonicalOmegaSq_h1_subsingleton (H : RR.FaltingsOmegaSqVanishingInputs X) :
    Subsingleton (HR (baseHom X.C.f) Ω̂2 1) :=
  frrLambda_h1_subsingleton_of_rankOne X.C₀ _ (RR.divisorSheaf_locallyRankOne _ _ _ _) H.1 H.2

/-- **Item 2**: the lattice of `λ₂ = λ(RΓ(X, 2ω̂))` is `𝔡(H⁰(X, O(2ω̂)))`; with the same metric the
line is literally `det H⁰` (no reframe). -/
theorem RR.faltingsCanonicalLambdaOmega2_lattice (H : RR.FaltingsOmegaSqVanishingInputs X) :
    (faltingsCanonicalLambdaOmega2 X).lattice =
      (ActualRR.fractionalCoordinates
        (hqDetIdeal X.C₀ Ω̂2 (RR.divisorSheaf_locallyRankOne _ _ _ _) 0) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hL := RR.divisorSheaf_locallyRankOne X.C₀ X.regular X.dim
    (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)
  haveI := (chiCoord% originalHRFinite) X.C₀ Ω̂2 hL 0
  haveI := (chiCoord% originalHRFinite) X.C₀ Ω̂2 hL 1
  haveI := originalArithmeticH0_isTorsionFree_direct X.C₀ Ω̂2 hL
  haveI := hqTorsion_finite X.C₀ Ω̂2 hL 0
  haveI := hqTorsion_finite X.C₀ Ω̂2 hL 1
  change lambdaLattice X.C₀ Ω̂2 hL = _
  unfold lambdaLattice hqDetIdeal torsionFractional
  exact frrLambda_omegaSq_lattice X.C₀ _ hL H.1 H.2 _ _ _ _ (torsionIdeal_absNorm _)
    (torsionIdeal_absNorm _)

end ArithCoh.Faltings

#print axioms ArithCoh.Faltings.RR.faltingsCanonicalLambdaOmega_lattice
#print axioms ArithCoh.Faltings.RR.faltingsCanonicalLambdaOmega_eq_detH0
#print axioms ArithCoh.Faltings.RR.faltingsCanonicalLambdaOmega_degree_detH0
#print axioms ArithCoh.Faltings.RR.faltingsCanonicalOmegaSq_h1_subsingleton
#print axioms ArithCoh.Faltings.RR.faltingsCanonicalLambdaOmega2_lattice
