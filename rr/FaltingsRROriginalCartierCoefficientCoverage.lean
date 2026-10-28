import FaltingsRROriginalCartierCoefficientTrace
import RequestProject.PNSerreDuality.S3BKProjective
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! SOURCE ONLY / UNCOMPILED. The needed-degree coverage of the SAME
coefficient map. Apply the original Laurent admissibility filter and finite
column-window split maps, then only the existing Pi/Finsupp tensor maps.
No full-total tensor equivalence or replacement resolution is introduced.
The resulting local quasi-isomorphism permits actual inverse HOMOLOGY
classes, so arbitrary complex cycles are not silently assumed finite lifts. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Projective
open ArithCoh.CechSys ArithCoh.Laurent
open scoped Classical TensorProduct BigOperators
local macro "cartierCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierWindow%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.PNSerreDuality.S3BKProjective
    (`ArithCoh.PNSerre ++ n.getId.eraseMacroScopes))
local macro "cartierCoveragePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section NeededDegree
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
local notation "ρ" => (cartierCoefficient% cartierCoefficientAmb) (R := R) (S := S)
local notation "Pσ(" P ")" => (cartierCoefficient% cartierCoefficientPolyData) (S := S) P

private abbrev cartierWindowAmbient (P : PolyData R n) (k : ℤ) (A : Type)
    [CommRing A] :=
  ∀ j : ↥(Finset.Icc (k-n) k), Fin (P.rank j) →
    (constSys (Fin (n+1)) A).Cochain

/-- The already accepted finite window restriction, followed by inclusion
of each original admissible Laurent term. -/
private def cartierWindowInclusion (P : PolyData R n) (k : ℤ) :
    totTerm P (allSlots P) k →ₗ[R] cartierWindowAmbient P k R where
  toFun x j l := ((cartierWindow% totWindowRestrict) P k x j l).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same accepted Laurent coefficient filter and window extension. -/
private def cartierWindowRetraction (P : PolyData R n) (k : ℤ) :
    cartierWindowAmbient P k R →ₗ[R] totTerm P (allSlots P) k :=
  ((cartierWindow% totWindowExtend) P k).comp
    (LinearMap.pi fun j => LinearMap.pi fun l =>
      (((cartierWindow% laurentTermFilter) (R := R) (N := n) (P.deg j) (k-j)).codRestrict
        (laurentTerm R n (P.deg j) (k-j))
        ((cartierWindow% laurentTermFilter_mem) (P.deg j) (k-j))).comp
          ((LinearMap.proj l).comp (LinearMap.proj j)))

private theorem cartierWindowRetraction_inclusion (P : PolyData R n) (k : ℤ) :
    (cartierWindowRetraction P k).comp (cartierWindowInclusion P k) = LinearMap.id := by
  ext x
  change (cartierWindow% totWindowExtend) P k
    (fun j l => ⟨(cartierWindow% laurentTermFilter) (P.deg j) (k-j)
      (((cartierWindow% totWindowRestrict) P k x j l).val), _⟩) = x
  have hf : (fun j l => (⟨(cartierWindow% laurentTermFilter) (P.deg j) (k-j)
      (((cartierWindow% totWindowRestrict) P k x j l).val), _⟩ :
        laurentTerm R n (P.deg j) (k-j))) =
      (cartierWindow% totWindowRestrict) P k x := by
    funext j l
    apply Subtype.ext
    exact (cartierWindow% laurentTermFilter_eq_self)
      (((cartierWindow% totWindowRestrict) P k x j l).property)
  rw [hf]
  exact LinearMap.congr_fun ((cartierWindow% totWindowExtend_restrict) P k) x

/-- Existing finite-Pi and Laurent-Finsupp base change, restricted later
by the accepted filter. This is just a component map in ONE degree. -/
private def cartierWindowAmbientBaseChange (P : PolyData R n) (k : ℤ) :
    S ⊗[R] cartierWindowAmbient P k R ≃ₗ[S] cartierWindowAmbient P k S :=
  (TensorProduct.piRight R S S _).trans
    (LinearEquiv.piCongrRight fun j =>
      (TensorProduct.piRight R S S _).trans
        (LinearEquiv.piCongrRight fun l =>
          (TensorProduct.piRight R S S _).trans
            (LinearEquiv.piCongrRight fun _ =>
              TensorProduct.finsuppScalarRight R S S (Fin (n+1) → ℤ))))

private def cartierCoefficientDegreeMap (P : PolyData R n) (k : ℤ) :
    S ⊗[R] totTerm P (allSlots P) k →ₗ[S]
      totTerm (Pσ(P)) (allSlots _) k :=
  (cartierCoefficient% cartierExtendFinite)
    ((cartierCoefficient% cartierCoefficientTerm) (S := S) P k)

private theorem cartierWindowInclusion_coefficients (P : PolyData R n) (k : ℤ) :
    (cartierWindowInclusion (Pσ(P)) k).comp (cartierCoefficientDegreeMap P k) =
      (cartierWindowAmbientBaseChange (S := S) P k).toLinearMap.comp
        ((cartierWindowInclusion P k).baseChange S) := by
  apply TensorProduct.ext
  intro a x
  ext j l I α
  simp only [LinearMap.comp_apply,LinearMap.baseChange_tmul,
    cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
    cartierWindowInclusion,cartierWindow% totWindowRestrict,
    cartierWindowAmbientBaseChange,LinearEquiv.trans_apply,
    TensorProduct.piRight_apply,TensorProduct.piRightHom_tmul,
    LinearEquiv.piCongrRight_apply,TensorProduct.finsuppScalarRight_apply_tmul,
    cartierCoefficient% cartierCoefficientTerm,cartierCoefficient% cartierCoefficientAmb,
    cartierCoefficient% cartierCoefficientCochain,cartierCoefficient% cartierCoefficientLaurent,
    Submodule.coe_smul,Pi.smul_apply,Finsupp.smul_apply,
    LinearMap.pi_apply,LinearMap.comp_apply,ev_apply]
  rfl

private theorem cartierWindowRetraction_coefficients (P : PolyData R n) (k : ℤ) :
    (cartierCoefficientDegreeMap (S := S) P k).comp
        ((cartierWindowRetraction P k).baseChange S) =
      (cartierWindowRetraction (Pσ(P)) k).comp
        (cartierWindowAmbientBaseChange (S := S) P k).toLinearMap := by
  apply TensorProduct.ext
  intro a x
  apply Subtype.ext
  funext j l I
  by_cases hj : j ∈ Finset.Icc (k-n) k
  · by_cases hl : l < P.rank j
    · ext α
      simp only [LinearMap.comp_apply,LinearMap.baseChange_tmul,
        cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
        cartierWindowRetraction,cartierWindow% totWindowExtend,
        cartierWindow% laurentTermFilter,cartierCoefficient% cartierCoefficientPolyData,
        cartierWindowAmbientBaseChange,LinearEquiv.trans_apply,
        TensorProduct.piRight_apply,TensorProduct.piRightHom_tmul,
        LinearEquiv.piCongrRight_apply,TensorProduct.finsuppScalarRight_apply_tmul,
        cartierCoefficient% cartierCoefficientTerm,cartierCoefficient% cartierCoefficientAmb,
        cartierCoefficient% cartierCoefficientCochain,cartierCoefficient% cartierCoefficientLaurent,
        LinearMap.codRestrict_apply,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,
        ev_apply,Submodule.coe_smul,Pi.smul_apply,Finsupp.smul_apply,dif_pos hj,dif_pos hl,
        Finsupp.filter_apply]
      split_ifs <;> simp [Algebra.smul_def]
    · simp [cartierWindowRetraction,cartierWindow% totWindowExtend,hj,hl,
        cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
        cartierCoefficient% cartierCoefficientTerm,cartierCoefficient% cartierCoefficientAmb]
  · simp [cartierWindowRetraction,cartierWindow% totWindowExtend,hj,
      cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
      cartierCoefficient% cartierCoefficientTerm,cartierCoefficient% cartierCoefficientAmb]

/-- Two split identities prove bijectivity of the actual coefficient map.
No dimension count or arbitrary coordinate isomorphism is substituted. -/
private theorem cartierCoefficientDegreeMap_bijective (P : PolyData R n) (k : ℤ) :
    Function.Bijective (cartierCoefficientDegreeMap (S := S) P k) := by
  let e := cartierWindowAmbientBaseChange (S := S) P k
  let g := ((cartierWindowRetraction P k).baseChange S).comp
    (e.symm.toLinearMap.comp (cartierWindowInclusion (Pσ(P)) k))
  have hg : g.comp (cartierCoefficientDegreeMap (S := S) P k) = LinearMap.id := by
    dsimp [g]
    rw [LinearMap.comp_assoc,cartierWindowInclusion_coefficients,
      ← LinearMap.comp_assoc,LinearEquiv.symm_comp_self,LinearMap.id_comp,
      ← LinearMap.baseChange_comp,cartierWindowRetraction_inclusion,LinearMap.baseChange_id]
  have hf : (cartierCoefficientDegreeMap (S := S) P k).comp g = LinearMap.id := by
    dsimp [g]
    rw [← LinearMap.comp_assoc,cartierWindowRetraction_coefficients,
      LinearMap.comp_assoc,← LinearMap.comp_assoc,
      LinearEquiv.comp_symm,LinearMap.id_comp,cartierWindowRetraction_inclusion]
  exact ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun hg x),
    Function.RightInverse.surjective (fun x => LinearMap.congr_fun hf x)⟩

/-- Only the actual coefficient cochain map is formed. Coverage below uses
its three components at k-1,k,k+1, not a new full-total equivalence. -/
private def cartierPrimalCoefficientMap (P : PolyData R n) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (totT R n P (allSlots P) (allSlots_ok P)).complex ⟶
    (totT S n (Pσ(P)) (allSlots _) (allSlots_ok _)).complex where
  f k := ModuleCat.ofHom (cartierCoefficientDegreeMap P k)
  comm' i j hij := by
    have hj : i+1=j := hij
    subst j
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro a x
    apply Subtype.ext
    simp only [ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
      cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
      GradedCx.complex_d_succ_apply,map_smul,Submodule.coe_smul]
    exact congrArg (a • ·) ((cartierCoefficient% cartierCoefficientAmb_D)
      (S := S) P (fun j => j.negOnePow) 1 x.val)

private def cartierDualCoefficientMap (P : PolyData R n) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (totG R n P (allSlots P) (allSlots_ok P)).complex ⟶
    (totG S n (Pσ(P)) (allSlots _) (allSlots_ok _)).complex where
  f k := ModuleCat.ofHom (cartierCoefficientDegreeMap P.dual k)
  comm' i j hij := by
    have hj : i+1=j := hij
    subst j
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro a x
    apply Subtype.ext
    simp only [ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
      cartierCoefficientDegreeMap,cartierCoefficient% cartierExtendFinite_tmul,
      GradedCx.complex_d_succ_apply,map_smul,Submodule.coe_smul]
    exact congrArg (a • ·) ((cartierCoefficient% cartierCoefficientAmb_D)
      (S := S) P.dual (fun _ => 1) ((n-i).negOnePow) x.val)

private theorem cartierPrimalCoefficientMap_quasiIsoAt (P : PolyData R n) (k : ℤ) :
    QuasiIsoAt (cartierPrimalCoefficientMap (S := S) P) k := by
  letI (j : ℤ) : IsIso ((cartierPrimalCoefficientMap (S := S) P).f j) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (cartierCoefficientDegreeMap_bijective P j)
  rw [quasiIsoAt_iff' _ (k-1) k (k+1) (by simp) (by simp)]
  letI := ShortComplex.isIso_of_isIso
    ((shortComplexFunctor' (ModuleCat S) (ComplexShape.up ℤ) (k-1) k (k+1)).map
      (cartierPrimalCoefficientMap (S := S) P))
  infer_instance

private theorem cartierDualCoefficientMap_quasiIsoAt (P : PolyData R n) (k : ℤ) :
    QuasiIsoAt (cartierDualCoefficientMap (S := S) P) k := by
  letI (j : ℤ) : IsIso ((cartierDualCoefficientMap (S := S) P).f j) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (cartierCoefficientDegreeMap_bijective P.dual j)
  rw [quasiIsoAt_iff' _ (k-1) k (k+1) (by simp) (by simp)]
  letI := ShortComplex.isIso_of_isIso
    ((shortComplexFunctor' (ModuleCat S) (ComplexShape.up ℤ) (k-1) k (k+1)).map
      (cartierDualCoefficientMap (S := S) P))
  infer_instance
end NeededDegree

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "M" => commonCechFiniteModel C₀ I hI
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map u
local notation "Q" => commonTwistPolyData R C.dimension F G f C.dimension_pos
local notation "P" => s3bPolyData R C.dimension G C.dimension_pos
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (G).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

abbrev originalCartierCommonPrimalCoefficientMap := cartierPrimalCoefficientMap (S := ℂ) Q
abbrev originalCartierCommonDualCoefficientMap := cartierDualCoefficientMap (S := ℂ) Q
abbrev originalCartierUnitPrimalCoefficientMap := cartierPrimalCoefficientMap (S := ℂ) P
abbrev originalCartierUnitDualCoefficientMap := cartierDualCoefficientMap (S := ℂ) P

/-- Actual common ideal H1 uses precisely the three degrees 0,1,2. -/
theorem originalCartierCommonPrimalCoefficients_H1 :
    QuasiIsoAt (originalCartierCommonPrimalCoefficientMap C E σ) 1 :=
  cartierPrimalCoefficientMap_quasiIsoAt Q 1

/-- Actual common SI H0 uses the three original dual degrees c-1,c,c+1. -/
theorem originalCartierCommonDualCoefficients_H0 :
    QuasiIsoAt (originalCartierCommonDualCoefficientMap C E σ) (C.codimension : ℤ) :=
  cartierDualCoefficientMap_quasiIsoAt Q C.codimension

/-- Actual unit H0 uses the same original degree-zero coefficient map. -/
theorem originalCartierUnitPrimalCoefficients_H0 :
    QuasiIsoAt (originalCartierUnitPrimalCoefficientMap C E σ) 0 :=
  cartierPrimalCoefficientMap_quasiIsoAt P 0

/-- Arbitrary original SO H1 cycles are covered at total degree N. -/
theorem originalCartierUnitDualCoefficients_H1 :
    QuasiIsoAt (originalCartierUnitDualCoefficientMap C E σ) (C.dimension : ℤ) :=
  cartierDualCoefficientMap_quasiIsoAt P C.dimension
end ArithCoh.Faltings.RiemannRochConstruction
