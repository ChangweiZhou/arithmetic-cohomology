import FaltingsRRCanonicalOriginalCechApplication

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness

local macro "arithmeticCanonicalScalarLifts" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalScalarLifts)

local macro "arithmeticCanonicalDualLifts" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualLifts)

local macro "arithmeticCanonicalScalarLifts_over" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalScalarLifts_over)

local macro "arithmeticCanonicalDualLifts_over" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualLifts_over)

local macro "arithmeticCanonicalDualConnectingActualLifts" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualConnectingActualLifts)

local macro "arithmeticCanonicalProduct_q_H0Sections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRCanonicalOriginalCechApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalProduct_q_H0Sections)

namespace ArithCoh.Faltings.RiemannRochConstruction
/- SOURCE-ONLY continuation of the imported canonical application. Uses the
already fixed q/b/c and the literal H0 product. No S6 trace assertion. -/

theorem arithmeticCanonicalProduct_connecting_H0
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅)) :
    let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
    let Q := ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)
    let hS := (canonicalDualInsertionRow_shortExact C₀ i hI hO).map_of_exact
      (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X)
    let b := arithmeticCanonicalScalarLifts C₀ i hI a
    let v := arithmeticCanonicalDualLifts C₀ i hI hO w
    let hb := arithmeticCanonicalScalarLifts_over C₀ i hI a
    let hv := arithmeticCanonicalDualLifts_over C₀ i hI hO w
    ArithCoh.CechRes.cechClassHom O
      (arithmeticStandardOpens_cov C₀.toProjectiveFlatRelativeCurve) 0
      (canonicalProduct_c C₀ i hI hO O a w b v hb hv)
      (canonicalProduct_c_closed C₀ i hI hO O a w b v hb hv) =
      ((ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)).symm
        (canonicalSupportedProduct C₀ i hI (O.O ∅) a w)).comp
          hS.extClass (zero_add 1) := by
  let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
  let Q := ArithCoh.DRR.Divisor.restrictQuot i
    (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)
  let hS := (canonicalDualInsertionRow_shortExact C₀ i hI hO).map_of_exact
    (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X)
  have hres := arithmeticCanonicalDualConnectingActualLifts C₀ i hI hO a w
  dsimp only
  delta ArithCoh.CechRes.cechClassHom
  rw [hres,
    ← CategoryTheory.Abelian.Ext.comp_assoc_of_second_deg_zero,
    CategoryTheory.Abelian.Ext.mk₀_comp_mk₀]
  have hq : CategoryTheory.Abelian.Ext.mk₀
      ((ArithCoh.CechRes.k0Iso O).hom ≫ canonicalProduct_q C₀ i hI O a w) =
      (ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)).symm
        (canonicalSupportedProduct C₀ i hI (O.O ∅) a w) := by
    apply (ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)).injective
    exact (arithmeticCanonicalProduct_q_H0Sections C₀ i hI a w).trans
      ((ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)).apply_symm_apply _).symm
  exact congrArg (fun z => z.comp hS.extClass (zero_add 1)) hq

#print axioms arithmeticCanonicalProduct_connecting_H0
#check arithmeticCanonicalProduct_connecting_H0
end ArithCoh.Faltings.RiemannRochConstruction
