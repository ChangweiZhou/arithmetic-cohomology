import FaltingsRRHorizontalNormTensorIndex
import FaltingsRRHorizontalSectionDeterminant

/-! SOURCE ONLY / UNCOMPILED. The SAME ideal representation used by the
existing norm-class proof, now applied to actual canonical restriction-H0
maps. These are two injections with the same actual finite cokernel. Their
canonical generic determinant scalars are retained for the point companion. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Geom
open scoped Classical TensorProduct BigOperators
attribute [local instance] RestrictScalars.moduleOrig
local macro "tensorFinite%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionCokernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "tensorFiniteAt%" n:ident args:term:max* : term => do
  let i := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionCokernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
  `(@$i $args*)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only change of the original source/target coordinates in a cokernel.
The induced quotient map is literally the target equivalence followed by mkQ. -/
def actualRRConjugateCokernelEquiv
    {R M N M' N' : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N') (f : M' →ₗ[R] N') :
    (N ⧸ LinearMap.range (eN.symm.toLinearMap ∘ₗ f ∘ₗ eM.toLinearMap)) ≃ₗ[R]
      N' ⧸ LinearMap.range f := by
  let g := (LinearMap.range f).mkQ ∘ₗ eN.toLinearMap
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp eN.surjective
  have hk : LinearMap.range (eN.symm.toLinearMap ∘ₗ f ∘ₗ eM.toLinearMap) =
      LinearMap.ker g := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mpr ⟨eM y, rfl⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply] at hx
      have hx' : eN x ∈ LinearMap.range f :=
        (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mp hx
      obtain ⟨y, hy⟩ := hx'
      refine ⟨eM.symm y, ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]
  exact (Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg)

section ActualMaps
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
local instance : IsAffine E.D := isAffine_of_isAffineHom (E.ι ≫ C.f)
local instance : CompactSpace C.X := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
local notation "a" => actualRRNormTensorFrames C L M hL hM
local instance : Fintype (a).ι := (a).fintype
local notation "BD" => ↑(E.D.presheaf.obj (Opposite.op ⊤))
local notation "V" => fun i : (a).ι => E.ι ⁻¹ᵁ (a).U i
local notation "kL" => pullbackCocycle E.ι (lineFrameCocycle (a).U (a).A)
local notation "kM" => pullbackCocycle E.ι (lineFrameCocycle (a).U (a).B)
local notation "kLM" => pullbackCocycle E.ι
  (productChartCocycle (lineFrameCocycle (a).U (a).A) (lineFrameCocycle (a).U (a).B))
local notation "P" => RestrictScalars (𝓞 K) BD Γ(chartModule V kL, ⊤)
local notation "Q" => RestrictScalars (𝓞 K) BD Γ(chartModule V kM, ⊤)
local notation "PQ" => RestrictScalars (𝓞 K) BD Γ(chartModule V kLM, ⊤)
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "H[" N "]" => HR φ ((Scheme.Modules.pullback E.ι).obj N) 0
local notation "HU" => HR φ (SheafOfModules.unit E.D.ringCatSheaf) 0
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM

private theorem actualRRNormTensorCover' : (⨆ i, V i) = ⊤ :=
  preimage_iSup_eq_top E.ι (a).cover
private theorem actualRRNormTensorCompact' (i : (a).ι) : IsCompact (V i).1 :=
  (((a).affine i).preimage E.ι).isCompact
local instance : Module.Invertible BD P := rs_chartSec_invertible (𝓞 K)
  (actualRRNormTensorCover' C E L M hL hM) (actualRRNormTensorCompact' C E L M hL hM) kL
local instance : Module.Invertible BD Q := rs_chartSec_invertible (𝓞 K)
  (actualRRNormTensorCover' C E L M hL hM) (actualRRNormTensorCompact' C E L M hL hM) kM
local instance : Module.Finite (𝓞 K) BD := curve_sections_finite C E (fun _ => rfl)

/-- Original H0-to-chart sections, with its actual arithmetic scalar action. -/
def actualRRNormTensorLeftH0Equiv : H[L] ≃ₗ[𝓞 K] P :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso φ
    (actualRRNormTensorLeftChart C E L M hL hM) 0).trans
      (H0LinearEquiv φ (fun _ => rfl) _)
def actualRRNormTensorRightH0Equiv : H[M] ≃ₗ[𝓞 K] Q :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso φ
    (actualRRNormTensorRightChart C E L M hL hM) 0).trans
      (H0LinearEquiv φ (fun _ => rfl) _)
def actualRRNormTensorProductH0Equiv : H[LM] ≃ₗ[𝓞 K] PQ :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso φ
    (actualRRNormTensorProductChart C E L M hL hM) 0).trans
      (H0LinearEquiv φ (fun _ => rfl) _)
def actualRRNormTensorUnitH0Equiv : HU ≃ₗ[𝓞 K] BD :=
  (H0LinearEquiv φ (fun _ => rfl) _).trans (unitSecEquiv E)

/-- Fix ONE existing ideal representation. The two following maps share it. -/
def actualRRNormTensorIdealData : Σ J : Ideal BD, Q ≃ₗ[BD] J :=
  Classical.choice (show Nonempty (Σ J : Ideal BD, Q ≃ₗ[BD] J) from by
    obtain ⟨J, r, hr, hrJ, ⟨e⟩⟩ := exists_ideal_of_invertible (R := 𝓞 K) (B := BD) Q
    exact ⟨⟨J, e⟩⟩)
local notation "I" => (actualRRNormTensorIdealData C E L M hL hM).1
local notation "eQ" => (actualRRNormTensorIdealData C E L M hL hM).2
local instance : Module.Invertible BD I := Module.Invertible.congr eQ
local instance : Finite (BD ⧸ I) := tensorFiniteAt% originalInvertibleIdeal_finiteQuotient K _ _ BD _ _ _ I _
local instance : IsArtinianRing (BD ⧸ I) := inferInstance

/-- The literal Q-to-unit functional on original restriction H0. -/
def actualRRNormTensorRightMap : H[M] →ₗ[𝓞 K] HU :=
  (actualRRNormTensorUnitH0Equiv C E).symm.toLinearMap ∘ₗ
    ((I).subtype.restrictScalars (𝓞 K)) ∘ₗ
      ((actualRRNormTensorRightH0Equiv C E L M hL hM).trans
        ((eQ).restrictScalars (𝓞 K))).toLinearMap

/-- Tensor the SAME ideal functional with P, and use the SAME chartMulEquiv
that is inside NormLineTensor. Both end carriers are original restriction H0. -/
def actualRRNormTensorProductMap : H[LM] →ₗ[𝓞 K] H[L] :=
  ((actualRRNormTensorLeftH0Equiv C E L M hL hM).trans
    ((TensorProduct.rid BD P).restrictScalars (𝓞 K)).symm).symm.toLinearMap ∘ₗ
    (((I).subtype.lTensor P).restrictScalars (𝓞 K)) ∘ₗ
    (((actualRRNormTensorProductH0Equiv C E L M hL hM).trans
      ((actualRRNormTensorChartMultiplication C E L M hL hM).restrictScalars (𝓞 K)).symm).trans
        (((eQ).lTensor P).restrictScalars (𝓞 K))).toLinearMap

theorem actualRRNormTensorRightMap_injective :
    Function.Injective (actualRRNormTensorRightMap C E L M hL hM) :=
  (actualRRNormTensorUnitH0Equiv C E).symm.injective.comp
    (Subtype.val_injective.comp
      ((actualRRNormTensorRightH0Equiv C E L M hL hM).trans
        ((eQ).restrictScalars (𝓞 K))).injective)
theorem actualRRNormTensorProductMap_injective :
    Function.Injective (actualRRNormTensorProductMap C E L M hL hM) :=
  ((actualRRNormTensorLeftH0Equiv C E L M hL hM).trans
    ((TensorProduct.rid BD P).restrictScalars (𝓞 K)).symm).symm.injective.comp
      ((actualRRNormTensorIdeal_injective P I).comp
        (((actualRRNormTensorProductH0Equiv C E L M hL hM).trans
          ((actualRRNormTensorChartMultiplication C E L M hL hM).restrictScalars (𝓞 K)).symm).trans
            (((eQ).lTensor P).restrictScalars (𝓞 K))).injective)

def actualRRNormTensorRightCokernelEquiv :
    (HU ⧸ LinearMap.range (actualRRNormTensorRightMap C E L M hL hM)) ≃ₗ[𝓞 K] BD ⧸ I := by
  let e := actualRRConjugateCokernelEquiv
    ((actualRRNormTensorRightH0Equiv C E L M hL hM).trans ((eQ).restrictScalars (𝓞 K)))
    (actualRRNormTensorUnitH0Equiv C E) ((I).subtype.restrictScalars (𝓞 K))
  exact e.trans ((Submodule.quotEquivOfEq _ _ (by ext x; simp)).trans
    (Submodule.Quotient.restrictScalarsEquiv (𝓞 K) I))

def actualRRNormTensorProductCokernelEquiv :
    (H[L] ⧸ LinearMap.range (actualRRNormTensorProductMap C E L M hL hM)) ≃ₗ[𝓞 K] BD ⧸ I := by
  let e := actualRRConjugateCokernelEquiv
    (((actualRRNormTensorProductH0Equiv C E L M hL hM).trans
      ((actualRRNormTensorChartMultiplication C E L M hL hM).restrictScalars (𝓞 K)).symm).trans
        (((eQ).lTensor P).restrictScalars (𝓞 K)))
    ((actualRRNormTensorLeftH0Equiv C E L M hL hM).trans
      ((TensorProduct.rid BD P).restrictScalars (𝓞 K)).symm)
    (((I).subtype.lTensor P).restrictScalars (𝓞 K))
  exact e.trans ((Submodule.Quotient.restrictScalarsEquiv (𝓞 K)
      (LinearMap.range ((I).subtype.lTensor P))).trans
        ((actualRRNormTensorIdealCokernelEquiv P I).restrictScalars (𝓞 K)))

theorem actualRRNormTensorCokernel_card :
    Nat.card (H[L] ⧸ LinearMap.range (actualRRNormTensorProductMap C E L M hL hM)) =
      Nat.card (HU ⧸ LinearMap.range (actualRRNormTensorRightMap C E L M hL hM)) :=
  Nat.card_congr ((actualRRNormTensorProductCokernelEquiv C E L M hL hM).trans
    (actualRRNormTensorRightCokernelEquiv C E L M hL hM).symm).toEquiv

theorem actualRRNormTensorRightCokernel_finite :
    Finite (HU ⧸ LinearMap.range (actualRRNormTensorRightMap C E L M hL hM)) :=
  Finite.of_equiv _ (actualRRNormTensorRightCokernelEquiv C E L M hL hM).symm.toEquiv

theorem actualRRNormTensorProductCokernel_finite :
    Finite (H[L] ⧸ LinearMap.range (actualRRNormTensorProductMap C E L M hL hM)) :=
  Finite.of_equiv _ (actualRRNormTensorProductCokernelEquiv C E L M hL hM).symm.toEquiv

end ActualMaps
end ArithCoh.Faltings.RiemannRochConstruction
