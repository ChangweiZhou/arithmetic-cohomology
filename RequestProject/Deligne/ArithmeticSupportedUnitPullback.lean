import RequestProject.Deligne.ArithmeticPairingCarriers
import RequestProject.Deligne.IntegralExteriorNorm

/-! The original supported unit-H0 carrier is not silently identified with
H0(unitE). This is the canonical pullbackUnitIso on the literal original
sections, transported through the accepted original H0 equivalences. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig

/-- SAME canonical pullback-unit map on literal original sections. -/
def arithmeticSupportedUnitSections :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf), ⊤) ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤) :=
  (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤)
    Γ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf), ⊤)).trans
    ((appLinearEquiv (pullbackUnitIso E.ι) ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤)).symm)

/-- Original pullback(unitC) H0→actual unitE H0, through the SAME canonical
sheaf map; neither carrier nor native reference bases are identified by fiat. -/
def arithmeticSupportedUnitH0 :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0 ≃ₗ[𝓞 K]
    HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0 :=
  (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf))).trans
    (((arithmeticSupportedUnitSections C E).restrictScalars (𝓞 K)).trans
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        (SheafOfModules.unit E.D.ringCatSheaf)).symm)

/-- Exact original H0/section square for the actual unit carrier change. -/
theorem arithmeticSupportedUnitH0_sections
    (x : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0) :
    H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
      (SheafOfModules.unit E.D.ringCatSheaf) (arithmeticSupportedUnitH0 C E x) =
    arithmeticSupportedUnitSections C E
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) x) := by
  change (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    (SheafOfModules.unit E.D.ringCatSheaf))
    ((H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
      (SheafOfModules.unit E.D.ringCatSheaf)).symm _) = _
  exact (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    (SheafOfModules.unit E.D.ringCatSheaf)).apply_symm_apply _

end ArithCoh.Deligne
