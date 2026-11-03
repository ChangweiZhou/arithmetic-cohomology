import RequestProject.Deligne.ArithmeticCartierNormBaseChange

/-! Deligne6.1/7.4 immediate norm-unit attachment: literal supported
H0(pullback(unitC)) → actual Γ(E,O),not a carrier/basis identification.
Reuse the checked e979 supported-unit arrow and Faltings59717/e83 narrow
unit-H0 sections body;no prime/integral-support hypothesis or broad facade.
The global norm descent uses Γ(E,O);this is its required pairing unit slot. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Mumford.OriginalS6Divisor ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)
private local instance : Algebra (𝓞 K) Γ(E.D,⊤) := originalCartierAlgebra C E
attribute [local instance] RestrictScalars.moduleOrig

private def normUnitSections :=
  (rsLinearEquiv (𝓞 K) Γ(E.D,⊤)
    Γ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf),⊤)).trans
    ((appLinearEquiv (pullbackUnitIso E.ι) ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf,⊤)).symm)

/-- Genuine original supported-unit H0 to SAME finite algebra,through the
canonical pullbackUnitIso and actual unit frame;no scalar/basis premise. -/
def arithmeticCartierNormUnitH0ToAlgebra :=
  (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf))).trans
    (((normUnitSections C E).trans
      ((rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf,⊤)).trans
        ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl))).restrictScalars (𝓞 K))

/-- SAME original generic unit map,not a substitute H0(unitE) carrier. -/
def arithmeticCartierNormUnitGeneric :=
  baseChangeEquiv (K := K) (arithmeticCartierNormUnitH0ToAlgebra C E)

/-- Exact canonical image of EVERY native supported-unit tensor. -/
theorem arithmeticCartierNormUnitGeneric_tmul (a : K)
    (w : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0) :
    arithmeticCartierNormUnitGeneric C E (a ⊗ₜ[𝓞 K] w) =
      a ⊗ₜ[𝓞 K] arithmeticCartierNormUnitH0ToAlgebra C E w := by
  simp only [arithmeticCartierNormUnitGeneric,baseChangeEquiv,
    TensorProduct.AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply]

/-- WHOLE actual integral lattice is transported with coefficient one. -/
theorem arithmeticCartierNormUnitGeneric_canLattice :
    (canLattice (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0)).map
      ((arithmeticCartierNormUnitGeneric C E).toLinearMap.restrictScalars (𝓞 K)) =
    canLattice (𝓞 K) K Γ(E.D,⊤) :=
  canLattice_map_baseChangeEquiv (arithmeticCartierNormUnitH0ToAlgebra C E)

/-- Native supported-unit determinant ideal is the SAME algebra determinant
in its transported original reference basis;no basis equality assumed. -/
theorem arithmeticCartierNormUnitGeneric_fixedReference_detIdeal
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (arithmeticCartierGenericAlgebra C E)) :
    detIdeal (b.map (arithmeticCartierNormUnitGeneric C E).symm)
      (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0)) =
      detIdeal b (canLattice (𝓞 K) K Γ(E.D,⊤)) := by
  have hb : (b.map (arithmeticCartierNormUnitGeneric C E).symm).map
      (arithmeticCartierNormUnitGeneric C E) = b := by
    apply DFunLike.ext
    intro i
    simp only [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  have h := ArithCoh.SerreLambda.detIdeal_map_basis
    (b.map (arithmeticCartierNormUnitGeneric C E).symm)
    (arithmeticCartierNormUnitGeneric C E)
    (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0))
  rw [hb,arithmeticCartierNormUnitGeneric_canLattice] at h
  exact h.symm
end ArithCoh.Deligne
