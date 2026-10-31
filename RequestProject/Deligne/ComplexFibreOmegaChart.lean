import RequestProject.Deligne.SchemeP1Chart
import RequestProject.Deligne.ComplexFibreChartModel

/-!
# A06 M3: FRR's statement from a ring chart of `X_σ` and the dualizing input

For a `SchemeP1Chart` of the complex fibre `X_σ` with finite torsion-free chart rings over
`ℂ[x]`, `ℂ[y]`, the `P1Cover` (`SchemeP1Chart.cover`) and the `𝒪` chart sections
(`frameSections` with `complexUnitFrame`) are **constructed**. The remaining input
`ComplexFibreOmegaChart C σ Ch` is the dualizing datum: `OmegaData` on that cover and local frames
of `omegaAdj C` on `U`, `V` with transition the `OmegaData` unit `w`
(i.e. `omegaAdj C|_{X_σ} ≅ Hom(π_*𝒪, ω_{ℙ¹})` chart-wise).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean

namespace ArithCoh.Deligne.A06


variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]

/-- **The dualizing input on a ring chart** (not constructed): a trace-dual `OmegaData` on the
`P1Cover` of the charts, and local frames of `omegaAdj C` on `U`, `V` whose transition on the
overlap is the `OmegaData` unit `w`. -/
structure ComplexFibreOmegaChart where
  Ω : ArithCoh.Deligne.RR.P1C.OmegaData Ch.cover
  tU : ModuleTrivialOn (complexLine C₀ σ (omegaAdj C)) Ch.U
  tV : ModuleTrivialOn (complexLine C₀ σ (omegaAdj C)) Ch.V
  hw : ∀ s : Γ(complexLine C₀ σ (omegaAdj C), Ch.U ⊓ Ch.V),
    (show Ch.A01 from tU.e _ inf_le_left s) =
      (show Ch.A01 from (Ω.w : Ch.cover.A01)) * (show Ch.A01 from tV.e _ inf_le_right s)

variable {C σ Ch}

/-- The ring chart and the dualizing input give the section-level chart model. -/
def ComplexFibreOmegaChart.toChartModel (W : ComplexFibreOmegaChart C σ Ch) :
    ComplexFibreChartModel C σ where
  P := Ch.cover
  Ω := W.Ω
  U := Ch.U
  V := Ch.V
  hUV := Ch.sup
  affU := Ch.affU
  affV := Ch.affV
  SO := Ch.frameSections _ (complexUnitFrame C σ Ch.U) (complexUnitFrame C σ Ch.V) 1
    (fun _ => (one_mul _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  Sω := Ch.frameSections _ W.tU W.tV _ W.hw _ _ (fun _ => rfl) (fun _ => rfl)

/-- **FRR's statement from a ring chart of `X_σ` and the dualizing input.** -/
theorem arakelovAlgebraicSerreDualityRank_of_omegaChart (W : ComplexFibreOmegaChart C σ Ch) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_chartModel C σ W.toChartModel

end ArithCoh.Deligne.A06
