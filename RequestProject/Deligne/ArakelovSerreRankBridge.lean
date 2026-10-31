import RequestProject.Deligne.P1CoverSerreRank
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.BaseLinear.SchemeActionCore

/-!
# A06 bridge: FRR's `ArakelovAlgebraicSerreDualityRank` from a two-chart Serre model of `X_σ`

FRR's target (`rr/FaltingsArakelovAdmissibleOmegaGaga.lean`, origin/claude/gifted-allen-66nogn):
`finrank_ℂ HR(X_σ, 𝒪, 1) = finrank_ℂ HR(X_σ, omegaAdj C, 0)`.

Proved here, **conditionally** on a model of the actual cohomology of `X_σ`:
* `arakelovAlgebraicSerreDualityRank_of_serreModel`: from `ComplexFibreSerreModel C σ`, i.e.
  two-chart Serre duality data `D : SerreData ℂ` with `ℂ`-linear isomorphisms
  `HR(𝒪, 1) ≃ coker C(L)` and `HR(ω, 0) ≃ ker C(L')`;
* `arakelovAlgebraicSerreDualityRank_of_p1CoverModel`: from `ComplexFibreP1CoverModel C σ`, a
  `P1Cover ℂ` with trace-dual `ω` (`OmegaData`) whose Čech groups of `L_1`, `L_w` are `ℂ`-linearly
  `HR(𝒪, 1)`, `HR(ω, 0)`. The duality itself is `p1Cover_finrank_h1_unit_eq_h0_omega`.

**Open (not proved here).** Constructing either model for the actual `X_σ`:
(a) a two-affine cover of `X_σ` trivializing `𝒪` and `omegaAdj C`, with the ℂ-linear
two-open comparison `HR = Čech` (the additive one is `H1_union_equiv`, `H0_union_equiv`);
(b) Čech-level duality for those charts with `ω = omegaAdj C`, e.g. a finite map `X_σ → ℙ¹`
and the identification `omegaAdj C|_{X_σ} ≅ Hom(π_*𝒪, ω_{ℙ¹})` (`OmegaData`).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean

namespace ArithCoh.Deligne.A06

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- **A two-chart Serre model of `X_σ`** (input, not constructed): Serre duality data over `ℂ`
whose `L`-side computes `H¹(X_σ, 𝒪)` and whose `L'`-side computes `H⁰(X_σ, ω)`. -/
structure ComplexFibreSerreModel where
  D : SerreData ℂ
  e1 : HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1 ≃ₗ[ℂ]
    (D.M01 ⧸ LinearMap.range (cech2 D.r0 D.r1))
  e0 : HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0 ≃ₗ[ℂ]
    LinearMap.ker (cech2 D.s0 D.s1)

/-- FRR's statement, from a two-chart Serre model (`SerreData.finrank_h0_dual_eq_h1`). -/
theorem arakelovAlgebraicSerreDualityRank_of_serreModel (M : ComplexFibreSerreModel C σ) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  M.e1.finrank_eq.trans (M.D.finrank_h0_dual_eq_h1.symm.trans M.e0.finrank_eq.symm)

/-- **A `P1Cover` model of `X_σ`** (input, not constructed): a cover of `ℙ¹_ℂ` with trace-dual
`ω = L_w`, whose Čech `H¹(L_1)` and `H⁰(L_w)` are `HR(𝒪, 1)` and `HR(omegaAdj C, 0)`. -/
structure ComplexFibreP1CoverModel where
  P : ArithCoh.Deligne.P1Cover ℂ
  Ω : ArithCoh.Deligne.RR.P1C.OmegaData P
  e1 : HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1 ≃ₗ[ℂ]
    (P.A01 ⧸ LinearMap.range (cech2 (P.L 1).r0 (P.L 1).r1))
  e0 : HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0 ≃ₗ[ℂ]
    LinearMap.ker (cech2 (P.L Ω.w).r0 (P.L Ω.w).r1)

/-- FRR's statement, from a `P1Cover` model (`p1Cover_finrank_h1_unit_eq_h0_omega`). -/
theorem arakelovAlgebraicSerreDualityRank_of_p1CoverModel (M : ComplexFibreP1CoverModel C σ) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  M.e1.finrank_eq.trans
    ((ArithCoh.Deligne.RR.P1C.p1Cover_finrank_h1_unit_eq_h0_omega M.Ω).trans M.e0.finrank_eq.symm)

end ArithCoh.Deligne.A06
