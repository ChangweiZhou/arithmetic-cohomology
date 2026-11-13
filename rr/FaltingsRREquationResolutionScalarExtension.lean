import FaltingsRREquationResolutionExtCoordinate
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Quotient

/-! SOURCE ONLY / UNCOMPILED. The literal scalar extension of the retained
recursive equation resolution. This is degreewise tensor distribution over
its original pairs, not a chosen projective resolution or comparison lift.
The recursive minus sign and the recursive top generator are unchanged. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
universe u
variable {A B : Type u} [CommRing A] [CommRing B] (ρ : A →+* B)
local instance : Algebra A B := ρ.toAlgebra

/-- Apply exactly the original coefficient map to the recursive terms. -/
def equationTermScalarMap : ∀ n q,
    EquationTerm A n q →ₛₗ[ρ] EquationTerm B n q
  | 0, 0 => ρ.toSemilinearMap
  | 0, _+1 => 0
  | n+1, 0 => equationTermScalarMap n 0
  | n+1, q+1 =>
    { toFun := fun x => (equationTermScalarMap n (q+1) x.1,
        equationTermScalarMap n q x.2)
      map_add' := by intro x y; apply Prod.ext <;> simp
      map_smul' := by intro a x; apply Prod.ext <;> simp [map_smulₛₗ] }

/-- Canonical tensor right unitor and product distribution, in the SAME
recursive order as EquationTerm. The zero tail is not discarded. -/
def equationTermScalarEquiv : ∀ n q,
    B ⊗[A] EquationTerm A n q ≃ₗ[B] EquationTerm B n q
  | 0, 0 => AlgebraTensorModule.rid A B B
  | 0, _+1 => LinearEquiv.ofSubsingleton _ _
  | n+1, 0 => equationTermScalarEquiv n 0
  | n+1, q+1 =>
      (TensorProduct.prodRight A B B (EquationTerm A n (q+1)) (EquationTerm A n q)).trans
        ((equationTermScalarEquiv n (q+1)).prodCongr (equationTermScalarEquiv n q))

@[simp] theorem equationTermScalarEquiv_tmul (n q : ℕ) (b : B)
    (x : EquationTerm A n q) :
    equationTermScalarEquiv ρ n q (b ⊗ₜ[A] x) =
      b • equationTermScalarMap ρ n q x := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [equationTermScalarEquiv,equationTermScalarMap,
        Algebra.smul_def,smul_eq_mul,mul_comm]
    | succ q => exact Subsingleton.elim _ _
  | succ n ih =>
    cases q with
    | zero => exact ih 0 x
    | succ q =>
      rcases x with ⟨x,y⟩
      change (equationTermScalarEquiv ρ n (q+1) (b ⊗ₜ[A] x),
        equationTermScalarEquiv ρ n q (b ⊗ₜ[A] y)) = _
      rw [ih,ih]
      rfl

/-- No sign occurs under coefficient extension: both lower summands still
carry precisely the retained minus sign. -/
theorem equationTermScalarMap_d {n : ℕ} (F : Fin n → A) (q : ℕ)
    (x : EquationTerm A n (q+1)) :
    equationTermScalarMap ρ n q (equationDifferential F q x) =
      equationDifferential (fun i => ρ (F i)) q
        (equationTermScalarMap ρ n (q+1) x) := by
  induction n generalizing q with
  | zero => simp [equationDifferential]
  | succ n ih =>
    rcases x with ⟨x,y⟩
    cases q with
    | zero =>
      change equationTermScalarMap ρ n 0
        (equationDifferential (fun i => F i.castSucc) 0 x + F (Fin.last n) • y) =
        equationDifferential (fun i => ρ (F i.castSucc)) 0
          (equationTermScalarMap ρ n 1 x) +
        ρ (F (Fin.last n)) • equationTermScalarMap ρ n 0 y
      rw [map_add,map_smulₛₗ,ih]
    | succ q =>
      apply Prod.ext
      · change equationTermScalarMap ρ n (q+1)
          (equationDifferential (fun i => F i.castSucc) (q+1) x +
            F (Fin.last n) • y) = _
        rw [map_add,map_smulₛₗ,ih]
        rfl
      · change equationTermScalarMap ρ n q
          (-equationDifferential (fun i => F i.castSucc) q y) = _
        rw [map_neg,ih]
        rfl

@[simp] theorem equationTermScalarMap_zeroCoordinate (n : ℕ)
    (x : EquationTerm A n 0) :
    equationZeroEquiv B n (equationTermScalarMap ρ n 0 x) =
      ρ (equationZeroEquiv A n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x

@[simp] theorem equationTermScalarMap_topCoordinate (n : ℕ)
    (x : EquationTerm A n n) :
    equationTopEquiv B n (equationTermScalarMap ρ n n x) =
      ρ (equationTopEquiv A n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.2

@[simp] theorem equationTermScalarEquiv_topGenerator (n : ℕ) :
    equationTermScalarEquiv ρ n n ((1 : B) ⊗ₜ[A] equationTopGenerator A n) =
      equationTopGenerator B n := by
  apply (equationTopEquiv B n).injective
  rw [equationTermScalarEquiv_tmul,one_smul,
    equationTermScalarMap_topCoordinate,equationTopEquiv_generator,
    map_one,equationTopEquiv_generator]

/-- Degreewise canonical tensor equivalences commute with the exact retained
chain differential, not merely with its homology. -/
def equationChainScalarIso {n : ℕ} (F : Fin n → A) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (equationChainComplex F) ≅ equationChainComplex (fun i => ρ (F i)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (equationTermScalarEquiv ρ n q).toModuleIso) (by
      intro i q hiq
      have hi : i = q+1 := hiq.symm
      subst i
      rw [equationChainComplex_d,Functor.mapHomologicalComplex_obj_d,
        equationChainComplex_d]
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      change equationDifferential (fun i => ρ (F i)) q
          (equationTermScalarEquiv ρ n (q+1) ((1:B) ⊗ₜ[A] x)) =
        equationTermScalarEquiv ρ n q ((1:B) ⊗ₜ[A] equationDifferential F q x)
      simp only [equationTermScalarEquiv_tmul,one_smul,equationTermScalarMap_d])

/-- Canonical quotient tensor isomorphism for the SAME equation ideal. -/
def equationQuotientScalarIso {n : ℕ} (F : Fin n → A) :
    (ModuleCat.extendScalars ρ).obj (equationSyzygy F 0) ≅
      equationSyzygy (fun i => ρ (F i)) 0 := by
  have hI : (Ideal.span (Set.range F)).map (algebraMap A B) =
      Ideal.span (Set.range (fun i => ρ (F i))) := by
    rw [Ideal.map_span,← Set.range_comp]
    rfl
  exact ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
    (Ideal.span (Set.range F))).symm.toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ hI)).toModuleIso

@[simp] theorem equationQuotientScalarIso_tmul {n : ℕ} (F : Fin n → A)
    (b : B) (a : A) :
    (equationQuotientScalarIso ρ F).hom
      (b ⊗ₜ[A] (Ideal.Quotient.mk (Ideal.span (Set.range F)) a)) =
      Ideal.Quotient.mk (Ideal.span (Set.range (fun i => ρ (F i)))) (b * ρ a) := by
  simp [equationQuotientScalarIso,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
    Submodule.quotEquivOfEq_mk,Algebra.smul_def,mul_comm]

/-- Exact degree-zero augmentation square on the original tensor map. -/
theorem equationChainScalarIso_augmentation {n : ℕ} (F : Fin n → A) :
    (equationChainScalarIso ρ F).hom.f 0 ≫
        ModuleCat.ofHom (equationAugmentation (fun i => ρ (F i))) =
      (ModuleCat.extendScalars ρ).map (ModuleCat.ofHom (equationAugmentation F)) ≫
        (equationQuotientScalarIso ρ F).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change equationAugmentation (fun i => ρ (F i))
      (equationTermScalarEquiv ρ n 0 ((1:B) ⊗ₜ[A] x)) =
    (equationQuotientScalarIso ρ F).hom ((1:B) ⊗ₜ[A] equationAugmentation F x)
  rw [equationTermScalarEquiv_tmul,one_smul]
  change Ideal.Quotient.mk _
      (equationZeroEquiv B n (equationTermScalarMap ρ n 0 x)) = _
  rw [equationTermScalarMap_zeroCoordinate]
  simpa only [equationAugmentation,LinearMap.comp_apply,Submodule.mkQ_apply,
    one_mul] using
      (equationQuotientScalarIso_tmul ρ F 1 (equationZeroEquiv A n x)).symm

private theorem normalizedTopHom_eq (R : Type u) [CommRing R] (n : ℕ) :
    (equationTopHomEquiv R n).symm 1 = (equationTopEquiv R n).toLinearMap := by
  apply (equationTopHomEquiv R n).injective
  simp [equationTopHomEquiv_apply]

/-- The top functional, with an arbitrary EXISTING coefficient a retained.
In the actual application a is the already computed original Laurent sign. -/
theorem equationChainScalarIso_topHom {n : ℕ} (F : Fin n → A) (a : A) :
    (equationChainScalarIso ρ F).hom.f n ≫
      ModuleCat.ofHom (ρ a • (equationTopHomEquiv B n).symm 1) =
    (ModuleCat.extendScalars ρ).map
        (ModuleCat.ofHom (a • (equationTopHomEquiv A n).symm 1)) ≫
      (AlgebraTensorModule.rid A B B).toModuleIso.hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (ρ a • (equationTopHomEquiv B n).symm 1)
      (equationTermScalarEquiv ρ n n ((1:B) ⊗ₜ[A] x)) =
    AlgebraTensorModule.rid A B B
      ((1:B) ⊗ₜ[A] (a • (equationTopHomEquiv A n).symm 1) x)
  rw [equationTermScalarEquiv_tmul,one_smul,normalizedTopHom_eq,
    normalizedTopHom_eq]
  simp only [LinearMap.smul_apply,LinearEquiv.coe_coe,
    equationTermScalarMap_topCoordinate,AlgebraTensorModule.rid_tmul,
    Algebra.smul_def,smul_eq_mul,map_mul,mul_one]

section Resolution
variable (hρ : ρ.Flat)
local instance : PreservesFiniteLimits (ModuleCat.extendScalars ρ) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
local instance : (ModuleCat.extendScalars ρ).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ModuleCat.extendRestrictScalarsAdj ρ)

/-- The existing functorial scalar extension, with no replacement resolution. -/
def equationScalarExtendedResolution {n : ℕ} (F : Fin n → A)
    (hF : RegularEquationFamily n F) :=
  (ModuleCat.extendScalars ρ).mapProjectiveResolution (equationChainProjectiveResolution F hF)

/-- The canonical degreewise ISO, bundled with its actual quotient augmentation. -/
def equationResolutionScalarHom {n : ℕ} (F : Fin n → A)
    (hF : RegularEquationFamily n F)
    (hFρ : RegularEquationFamily n (fun i => ρ (F i))) :
    ProjectiveResolution.Hom (equationScalarExtendedResolution ρ hρ F hF)
      (equationChainProjectiveResolution (fun i => ρ (F i)) hFρ)
      (equationQuotientScalarIso ρ F).hom where
  hom := (equationChainScalarIso ρ F).hom
  hom_f_zero_comp_π_f_zero := by
    simpa only [equationScalarExtendedResolution,Functor.mapProjectiveResolution_π,
      HomologicalComplex.comp_f,Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleObjXSelf,Functor.map_id,Category.comp_id,
      Category.id_comp,ChainComplex.single₀_map_f_zero,
      equationChainProjectiveResolution,equationChainAugmentation_f_zero] using
      equationChainScalarIso_augmentation ρ F

/-- The original map is an isomorphism in every degree, including its zero tail. -/
instance equationResolutionScalarHom_isIso {n : ℕ} (F : Fin n → A)
    (hF : RegularEquationFamily n F)
    (hFρ : RegularEquationFamily n (fun i => ρ (F i))) :
    IsIso (equationResolutionScalarHom ρ hρ F hF hFρ).hom :=
  inferInstanceAs (IsIso (equationChainScalarIso ρ F).hom)

end Resolution
end ArithCoh.SerreLambda
