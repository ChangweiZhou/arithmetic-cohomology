import RequestProject.Deligne.ComplexFibreOmegaChart
import RequestProject.Deligne.P1CoverSerreRank

/-!
# A06 M4: FRR's statement from a ring chart and `π_* ω ≅ (π_* 𝒪)^∨ ⊗ ω_{ℙ¹}` in coordinates

M3's dualizing input `ComplexFibreOmegaChart` asks for local frames of `omegaAdj C` on both
charts `U`, `V`. For charts cut out by forms of the ambient `ℙᴺ`, this fails in general, because
`K_X` need not be linearly equivalent to a divisor supported on a hyperplane section.
This module removes that requirement.

`ComplexFibreDualChart C σ Ch` asks only for `ℂ`-linear identifications of the sections of
`omegaAdj C` over `U`, `V`, `U ⊓ V` with the **dual side** of D4d-1's Serre data `sD Ch.cover 1`
on `ℙ¹`. That dual side is `(π_* 𝒪)^∨ ⊗ ω_{ℙ¹}` in the chart bases: `Fin d → ℂ[x]`,
`Fin d → ℂ[y]`, `Fin d → ℂ[x^±]` with restrictions `iA` and `rB (dualM g')`. The identifications
must be compatible with restriction (`ChartSections`). This is the chart-wise fundamental local
isomorphism `π_* omegaAdj ≅ Hom(π_* 𝒪, ω_{ℙ¹})`, with no triviality of `ω` on the charts.

**Proved.** `ComplexFibreDualChart.toSerreModel`: the `𝒪` side is constructed (`complexUnitFrame`,
`frameSections`, `hr1Equiv`, `sD_cech_iso`) and the `ω` side is `hr0Equiv`. Then
`arakelovAlgebraicSerreDualityRank_of_dualChart` gives FRR's exact statement through
`SerreData.finrank_h0_dual_eq_h1` (`p1Bundle_isSerreDuality`).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Deligne.RR.P1C

namespace ArithCoh.Deligne.A06

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]

/-- **The dualizing input against `(π_* 𝒪)^∨ ⊗ ω_{ℙ¹}`** (input, not constructed): sections of
`omegaAdj C` over `U`, `V`, `U ⊓ V` identified with the dual side of `sD Ch.cover 1`. -/
structure ComplexFibreDualChart where
  Sω : ChartSections (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) Ch.U Ch.V
    (sD Ch.cover 1).s0 (sD Ch.cover 1).s1

variable {C σ Ch}

/-- `𝒪`'s chart sections on a ring chart: the unit frames, transition `1`. -/
def SchemeP1Chart.unitSections :
    ChartSections (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) Ch.U Ch.V
      (Ch.cover.L 1).r0 (Ch.cover.L 1).r1 :=
  Ch.frameSections _ (complexUnitFrame C σ Ch.U) (complexUnitFrame C σ Ch.V) 1
    (fun _ => (one_mul _).symm) _ _ (fun _ => rfl) (fun _ => rfl)

/-- `H¹(X_σ, 𝒪)` is the Čech `H¹` of `π_* 𝒪` on `ℙ¹` (`sD Ch.cover 1`). -/
def SchemeP1Chart.hr1UnitEquiv :
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1 ≃ₗ[ℂ]
      ((sD Ch.cover 1).M01 ⧸ LinearMap.range (cech2 (sD Ch.cover 1).r0 (sD Ch.cover 1).r1)) :=
  (hr1Equiv Ch.sup (affine_vanishing_H1 Ch.affU (complexUnitFrame C σ Ch.U))
    (affine_vanishing_H1 Ch.affV (complexUnitFrame C σ Ch.V)) Ch.unitSections).trans
    (sD_cech_iso Ch.cover 1).cohH1Equiv.symm

/-- The ring chart and the dual-side input give the two-chart Serre model of `X_σ`. -/
def ComplexFibreDualChart.toSerreModel (W : ComplexFibreDualChart C σ Ch) :
    ComplexFibreSerreModel C σ where
  D := sD Ch.cover 1
  e1 := Ch.hr1UnitEquiv
  e0 := hr0Equiv Ch.sup W.Sω

/-- **FRR's statement from a ring chart of `X_σ` and `π_* ω ≅ (π_* 𝒪)^∨ ⊗ ω_{ℙ¹}`.** -/
theorem arakelovAlgebraicSerreDualityRank_of_dualChart (W : ComplexFibreDualChart C σ Ch) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_serreModel C σ W.toSerreModel

end ArithCoh.Deligne.A06
