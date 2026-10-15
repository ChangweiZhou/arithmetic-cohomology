module

public import RequestProject.Mumford.OriginalHeightOneNativeGenericTensorCore
public import RequestProject.Mumford.OriginalOmegaLocalizedMultiplicationCore

/-! Actual B/P/T generic coefficient maps to the original arithmetic section
and H0 modules. Verification status is recorded by source-bound receipts.
This conditional source candidate asserts no fixed Q1/Q2 reference comparison. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalNativeH0GenericPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalNativeH0GenericCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

local instance originalNativeH0GenericSourceAlgebra : Algebra Rv Fv :=
  originalNativeFieldSourceAlgebra v
local instance originalNativeH0GenericTargetAlgebra : Algebra Rv K :=
  originalHeightOneNumberFieldAlgebra v
local instance originalNativeH0GenericTargetTower : IsScalarTower (𝓞 K) Rv K :=
  originalHeightOneNumberFieldAlgebra_tower v

/-- B_v is the literal scalar extension of the original Cartier section algebra. -/
noncomputable def originalBLocalGenericToOriginalSections :
    (Fv ⊗[Rv] originalBAtPrime C E a v) ≃ₗ[Rv] (K ⊗[𝓞 K] Γ(E.D, ⊤)) :=
  originalHeightOneNativeGenericTensor v Γ(E.D, ⊤)

/-- The source is F_v tensor_Rv P_v and the target is the literal original
omega-restriction HR in degree zero. Infer the carrier from the actual maps. -/
noncomputable def originalOmegaLocalGenericToOriginalH0 :=
  ((LinearEquiv.baseChange Rv Fv _ _
      (originalOmegaH0ToLocalAlgebraSections C E a v).symm).restrictScalars Rv).trans
    (originalHeightOneNativeGenericTensor v
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0))

/-- The corresponding actual T_v comparison uses the accepted squared-H0
map, with the same native field and target coefficient actions. -/
noncomputable def originalOmegaSquaredLocalGenericToOriginalH0 :=
  ((LinearEquiv.baseChange Rv Fv _ _
      (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm).restrictScalars Rv).trans
    (originalHeightOneNativeGenericTensor v
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0))

/-- Exact coefficient formula on the original Cartier algebra generators. -/
theorem originalBLocalGenericToOriginalSections_tmul
    (x : Fv) (r : Rv) (b : Γ(E.D, ⊤)) :
    originalBLocalGenericToOriginalSections C E a v (x ⊗ₜ[Rv] (r ⊗ₜ[𝓞 K] b)) =
      (originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x)
        ⊗ₜ[𝓞 K] b :=
  originalHeightOneNativeGenericTensor_tmul v Γ(E.D, ⊤) x r b

/-- The actual original H0 section is carried through its accepted integral
geometric comparison; the resulting coefficient is exactly the native one. -/
theorem originalOmegaLocalGenericToOriginalH0_tmul
    (x : Fv) (r : Rv)
    (s : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :
    originalOmegaLocalGenericToOriginalH0 C E a v
        (x ⊗ₜ[Rv] originalOmegaH0ToLocalAlgebraSections C E a v (r ⊗ₜ[𝓞 K] s)) =
      (originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x)
        ⊗ₜ[𝓞 K] s := by
  simpa only [originalOmegaLocalGenericToOriginalH0, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply] using
    (originalHeightOneNativeGenericTensor_tmul v _ x r s)

/-- The same exact coefficient formula for the literal squared-H0 section. -/
theorem originalOmegaSquaredLocalGenericToOriginalH0_tmul
    (x : Fv) (r : Rv)
    (s : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :
    originalOmegaSquaredLocalGenericToOriginalH0 C E a v
        (x ⊗ₜ[Rv] originalOmegaSquaredH0ToLocalAlgebraSections C E a v
          (r ⊗ₜ[𝓞 K] s)) =
      (originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x)
        ⊗ₜ[𝓞 K] s := by
  simpa only [originalOmegaSquaredLocalGenericToOriginalH0, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply] using
    (originalHeightOneNativeGenericTensor_tmul v _ x r s)

@[simp] theorem originalBLocalGenericToOriginalSections_one (b : Γ(E.D, ⊤)) :
    originalBLocalGenericToOriginalSections C E a v
        ((1 : Fv) ⊗ₜ[Rv] ((1 : Rv) ⊗ₜ[𝓞 K] b)) =
      (1 : K) ⊗ₜ[𝓞 K] b := by
  simpa only [map_one, mul_one] using
    (originalBLocalGenericToOriginalSections_tmul C E a v 1 1 b)

@[simp] theorem originalOmegaLocalGenericToOriginalH0_one
    (s : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :
    originalOmegaLocalGenericToOriginalH0 C E a v
        ((1 : Fv) ⊗ₜ[Rv] originalOmegaH0ToLocalAlgebraSections C E a v
          ((1 : Rv) ⊗ₜ[𝓞 K] s)) =
      (1 : K) ⊗ₜ[𝓞 K] s := by
  simpa only [map_one, mul_one] using
    (originalOmegaLocalGenericToOriginalH0_tmul C E a v 1 1 s)

@[simp] theorem originalOmegaSquaredLocalGenericToOriginalH0_one
    (s : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :
    originalOmegaSquaredLocalGenericToOriginalH0 C E a v
        ((1 : Fv) ⊗ₜ[Rv] originalOmegaSquaredH0ToLocalAlgebraSections C E a v
          ((1 : Rv) ⊗ₜ[𝓞 K] s)) =
      (1 : K) ⊗ₜ[𝓞 K] s := by
  simpa only [map_one, mul_one] using
    (originalOmegaSquaredLocalGenericToOriginalH0_tmul C E a v 1 1 s)

end ArithCoh.Mumford.OriginalS6Divisor
