import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import FaltingsOriginalUnitConstants
import FaltingsOriginalGenericGenus03

/-! SOURCE ONLY / UNCOMPILED. Exact seed readback from the existing original
point basis and accepted geometric constants/genus owners. No new base change
or assumed h0 value. The geometric constants owner requires smoothness and
geometric irreducibility explicitly. If the final statement only supplies
geometric connectedness, its existing smooth-curve adapter must still be
attached; this file does not silently strengthen that input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Classical
local macro "nativeSeedDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private theorem nativeSeedUnit_locallyRankOne :
    LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : C.X.Opens).ι⟩⟩

private theorem originalNativeUnit_rank_point (q : Fin 2) :
    originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) q =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C σ))
        (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) q) := by
  have h := Module.finrank_eq_card_basis
    ((nativeSeedDensity% originalHRPointBasis) C
      (SheafOfModules.unit C.X.ringCatSheaf) (nativeSeedUnit_locallyRankOne C) σ q)
  simpa only [Fintype.card_fin] using h.symm

include σ in
theorem originalNativeUnitH0_rank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 = 1 := by
  have hr := originalNativeUnit_rank_point C σ (0 : Fin 2)
  simp only [Fin.val_zero] at hr
  exact hr.trans (originalArithmeticUnitComplexH0_finrank C σ hSmooth hGI)

include σ in
theorem originalNativeUnitH1_rank :
    originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 1 =
      Module.finrank K (HR (baseHom (genericFibreMap C))
        (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) := by
  have hr := originalNativeUnit_rank_point C σ (1 : Fin 2)
  simp only [Fin.val_one] at hr
  exact hr.trans (originalArithmeticUnitComplexH1_finrank C σ)

include σ in
theorem originalNativeUnitEulerRank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    ((originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 : ℝ) -
      originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 1) =
      1 - (Module.finrank K (HR (baseHom (genericFibreMap C))
        (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) : ℝ) := by
  rw [originalNativeUnitH0_rank C σ hSmooth hGI, originalNativeUnitH1_rank C σ]
  simp only [Nat.cast_one]

#print axioms originalNativeUnitH0_rank
#print axioms originalNativeUnitH1_rank
#print axioms originalNativeUnitEulerRank
end ArithCoh.Faltings.RiemannRochConstruction
