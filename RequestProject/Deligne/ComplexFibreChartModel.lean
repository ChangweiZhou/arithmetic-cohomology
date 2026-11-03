import RequestProject.Deligne.ArakelovSerreRankBridge
import RequestProject.Deligne.TwoChartHR
import RequestProject.RelativeCanonical.PullbackUnit
import RequestProject.RelativeCanonical.ArithmeticIdealCoherence

/-!
# A06 M2: FRR's `ArakelovAlgebraicSerreDualityRank` from section-level chart data on `X_σ`

`ComplexFibreChartModel C σ` asks only for **section-level** data on the actual complex fibre
`X_σ`: two affine opens `U ⊔ V = ⊤`, a `P1Cover ℂ` with trace-dual `ω` (`OmegaData`), and `ℂ`-linear identifications of the sections of `𝒪`
(resp. `omegaAdj C`) over `U`, `V`, `U ⊓ V` with the chart modules of `L_1` (resp. `L_w`),
compatible with restriction (`ChartSections`).

The local frames of `𝒪` on `X_σ` are **proved** (`complexUnitFrame`, along `pullbackUnitIso`), and
the comparison `HR = Čech` is **proved** (`hr1Equiv`, `hr0Equiv`, from Mathlib's Mayer–Vietoris,
affine vanishing and the `R`-linear upgrade), so the model yields `ComplexFibreP1CoverModel C σ`
(`ComplexFibreChartModel.toP1CoverModel`) and FRR's statement
(`arakelovAlgebraicSerreDualityRank_of_chartModel`).

**Open (scaffolding).** Constructing a `ComplexFibreChartModel C σ` for the actual `X_σ`
(a finite projection `X_σ → ℙ¹`, its two chart preimages, the section rings, and
`omegaAdj C|_{X_σ} ≅ Hom(π_*𝒪, ω_{ℙ¹})`).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean

namespace ArithCoh.Deligne.A06

section Frames
variable {X : Scheme.{0}}

/-- Sections of an isomorphism of `𝒪_X`-modules. -/
def secEquiv {L L' : X.Modules} (i : L ≅ L') (W : X.Opens) : Γ(L, W) ≃ₗ[Γ(X, W)] Γ(L', W) where
  toFun s := (i.hom.val.app (op W)).hom s
  invFun s := (i.inv.val.app (op W)).hom s
  map_add' := map_add _
  map_smul' r s := (i.hom.val.app (op W)).hom.map_smul r s
  left_inv s := by
    change ((i.hom ≫ i.inv).val.app (op W)).hom s = s
    rw [i.hom_inv_id]; rfl
  right_inv s := by
    change ((i.inv ≫ i.hom).val.app (op W)).hom s = s
    rw [i.inv_hom_id]; rfl

/-- Transport a local frame along an isomorphism of `𝒪_X`-modules. -/
def moduleTrivialOn_ofIso {L L' : X.Modules} (i : L ≅ L') {U : X.Opens}
    (t : ModuleTrivialOn L' U) : ModuleTrivialOn L U where
  e W hW := (secEquiv i W).trans (t.e W hW)
  res W W' hW h s := by
    have hn := congrArg (fun f => f s)
      (congrArg ConcreteCategory.hom (i.hom.val.naturality (homOfLE h).op))
    simp only [LinearEquiv.trans_apply]
    rw [← t.res W W' hW h]
    congr 1

end Frames

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- `𝒪` pulled back to `X_σ` is trivial on every open (via `pullbackUnitIso`). -/
def complexUnitFrame (U : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf)) U :=
  moduleTrivialOn_ofIso (pullbackUnitIso (complexFibreι C.toProjectiveFlatRelativeCurve σ))
    (structureModuleFrame _ U)

/-- **Section-level chart model of `X_σ`** (input, not constructed). -/
structure ComplexFibreChartModel where
  P : ArithCoh.Deligne.P1Cover ℂ
  Ω : ArithCoh.Deligne.RR.P1C.OmegaData P
  U : (complexFibre C₀ σ).Opens
  V : (complexFibre C₀ σ).Opens
  hUV : U ⊔ V = ⊤
  affU : IsAffineOpen U
  affV : IsAffineOpen V
  SO : ChartSections (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) U V
    (P.L 1).r0 (P.L 1).r1
  Sω : ChartSections (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) U V
    (P.L Ω.w).r0 (P.L Ω.w).r1

namespace ComplexFibreChartModel

variable {C σ}

/-- The chart model gives the `P1Cover` model: `HR = Čech` is proved by `hr1Equiv`/`hr0Equiv`. -/
def toP1CoverModel (M : ComplexFibreChartModel C σ) : ComplexFibreP1CoverModel C σ where
  P := M.P
  Ω := M.Ω
  e1 := hr1Equiv M.hUV (affine_vanishing_H1 M.affU (complexUnitFrame C σ M.U))
    (affine_vanishing_H1 M.affV (complexUnitFrame C σ M.V)) M.SO
  e0 := hr0Equiv M.hUV M.Sω

end ComplexFibreChartModel

/-- FRR's statement, from a section-level chart model of `X_σ`. -/
theorem arakelovAlgebraicSerreDualityRank_of_chartModel (M : ComplexFibreChartModel C σ) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_p1CoverModel C σ M.toP1CoverModel

end ArithCoh.Deligne.A06
