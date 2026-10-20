import SourceThetaDataCarrier
import ActualOriginalThetaResiduePaths
import Pi1.Orbifold.EtaleOfAlgebra
import Mathlib.RingTheory.Etale.Field

/-!
# Genuine finite constant covers of the SAME original native orbifold

For every actual finite extension F/K, the cover algebra is LITERALLY
nativeAffine.R tensor_K F. The original orbifold group acts on R and fixes
F. The resulting finite-etale cover is coded by the EXISTING presentation
functor; no replacement torsor/Galois group is introduced. Fibers and their
native constant elements are the actual algebra maps of this same cover.
-/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverFibres
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open scoped TensorProduct
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (F : Type u) [Field F] [Algebra (K h27 D w) F]

/-- Actual base change of the original coordinate ring by a finite constant extension. -/
abbrev ConstantAlgebra := (nativeAffine h27 D w).R ⊗[K h27 D w] F

/-- The ACTUAL native orbifold action, on the R factor only. -/
def constantActionEquiv (a : (nativeAffine h27 D w).A) :
    ConstantAlgebra h27 D w F ≃ₐ[K h27 D w] ConstantAlgebra h27 D w F :=
  Algebra.TensorProduct.congr
    (MulSemiringAction.toAlgEquiv (K h27 D w) (nativeAffine h27 D w).R a)
    (AlgEquiv.refl : F ≃ₐ[K h27 D w] F)

@[simp] theorem constantActionEquiv_tmul (a : (nativeAffine h27 D w).A)
    (r : (nativeAffine h27 D w).R) (b : F) :
    constantActionEquiv h27 D w F a (r ⊗ₜ[K h27 D w] b) = (a • r) ⊗ₜ[K h27 D w] b := rfl

/-- This is a real lift of the original R-action to the true tensor algebra. -/
def constantAction : (nativeAffine h27 D w).A →*
    SemilinearAut (nativeAffine h27 D w).R (nativeAffine h27 D w).A
      (ConstantAlgebra h27 D w F) where
  toFun a := ⟨a,(constantActionEquiv h27 D w F a).toRingEquiv,fun r => by
    change constantActionEquiv h27 D w F a (r ⊗ₜ[K h27 D w] 1) = _
    rw [constantActionEquiv_tmul]
    rfl⟩
  map_one' := SemilinearAut.ext rfl (by
    apply RingEquiv.ext
    intro x
    change constantActionEquiv h27 D w F 1 x = x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul r b => rw [constantActionEquiv_tmul,one_smul]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy)
  map_mul' a b := SemilinearAut.ext rfl (by
    apply RingEquiv.ext
    intro x
    change constantActionEquiv h27 D w F (a*b) x =
      constantActionEquiv h27 D w F a (constantActionEquiv h27 D w F b x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r c => simp only [constantActionEquiv_tmul,mul_smul]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy)

variable [FiniteDimensional (K h27 D w) F]
local instance constants_etale : Algebra.Etale (K h27 D w) F := by
  letI : Algebra.FormallyEtale (K h27 D w) F :=
    Algebra.FormallyEtale.of_isSeparable (K h27 D w) F
  exact { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }

/-- Genuine finite-etale equivariant cover of the original orbifold. -/
def constantCover : ActualOriginalThetaResidueFibres.Covers h27 D w :=
  EquivEtale.ofAlgebra (constantAction h27 D w F) (fun _ => rfl)

/-- Its EXISTING chosen polynomial presentation is an actual R-algebra equivalence. -/
def presentation : (constantCover h27 D w F).B ≃ₐ[(nativeAffine h27 D w).R]
    ConstantAlgebra h27 D w F :=
  EquivEtale.ofAlgebraEquiv (constantAction h27 D w F) (fun _ => rfl)

/-- Actual finite constant b, inside the SAME coded cover, not a stored label. -/
def constantElement (b : F) : (constantCover h27 D w F).B :=
  (presentation h27 D w F).symm (1 ⊗ₜ[K h27 D w] b)

/-- Orbifold action fixes the TRUE constant factor of this cover. -/
theorem constantElement_action (a : (nativeAffine h27 D w).A) (b : F) :
    ((constantCover h27 D w F).act a).σ (constantElement h27 D w F b) =
      constantElement h27 D w F b := by
  apply (presentation h27 D w F).injective
  rw [show presentation h27 D w F
    (((constantCover h27 D w F).act a).σ (constantElement h27 D w F b)) =
      (constantAction h27 D w F a).σ
        (presentation h27 D w F (constantElement h27 D w F b)) from
      EquivEtale.ofAlgebraEquiv_act _ _ _ _]
  simp only [constantElement,AlgEquiv.apply_symm_apply]
  exact congrArg (fun r : (nativeAffine h27 D w).R => r ⊗ₜ[K h27 D w] b) (smul_one a)

section Fiber
variable (T : Type v) [CommRing T] [Algebra (K h27 D w) T]
variable [Algebra (nativeAffine h27 D w).R T]
variable [IsScalarTower (K h27 D w) (nativeAffine h27 D w).R T]

/-- The actual geometric fiber point induced by a true finite-constant embedding. -/
def fibrePoint (e : F →ₐ[K h27 D w] T) :
    (constantCover h27 D w F).B →ₐ[(nativeAffine h27 D w).R] T :=
  ((Algebra.TensorProduct.liftEquivRight (K h27 D w) (nativeAffine h27 D w).R F T) e).comp
    (presentation h27 D w F).toAlgHom

/-- Constant evaluation in the actual finite-etale fiber is literally the field embedding. -/
theorem fibrePoint_constant (e : F →ₐ[K h27 D w] T) (b : F) :
    fibrePoint h27 D w F T e (constantElement h27 D w F b) = e b := by
  simp [fibrePoint,constantElement,Algebra.TensorProduct.liftEquivRight]
end Fiber

/-- EVERY actual algebra-map fiber is determined by its finite-constant values.
The base R-values are already fixed by the genuine geometric point. -/
theorem fibre_ext {T : Type v} [CommRing T] [Algebra (K h27 D w) T]
    [Algebra (nativeAffine h27 D w).R T]
    [IsScalarTower (K h27 D w) (nativeAffine h27 D w).R T]
    {f g : (constantCover h27 D w F).B →ₐ[(nativeAffine h27 D w).R] T}
    (h : ∀ b : F, f (constantElement h27 D w F b) = g (constantElement h27 D w F b)) : f = g := by
  have he : f.comp (presentation h27 D w F).symm.toAlgHom =
      g.comp (presentation h27 D w F).symm.toAlgHom := by
    ext b
    change f ((presentation h27 D w F).symm (1 ⊗ₜ[K h27 D w] b)) =
      g ((presentation h27 D w F).symm (1 ⊗ₜ[K h27 D w] b))
    exact h b
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun k : ConstantAlgebra h27 D w F →ₐ[(nativeAffine h27 D w).R] T =>
    k (presentation h27 D w F x)) he
  change f ((presentation h27 D w F).symm (presentation h27 D w F x)) =
    g ((presentation h27 D w F).symm (presentation h27 D w F x)) at hx
  simpa only [AlgEquiv.symm_apply_apply] using hx

/-- Presentation transport retains the ACTUAL original semilinear action. -/
theorem presentation_action (a : (nativeAffine h27 D w).A)
    (x : (constantCover h27 D w F).B) :
    presentation h27 D w F (((constantCover h27 D w F).act a).σ x) =
      constantActionEquiv h27 D w F a (presentation h27 D w F x) :=
  EquivEtale.ofAlgebraEquiv_act _ _ _ _

section Naturality
variable (F' : Type u) [Field F'] [Algebra (K h27 D w) F']
variable [FiniteDimensional (K h27 D w) F']
variable (f : F →ₐ[K h27 D w] F')

omit [FiniteDimensional (K h27 D w) F] [FiniteDimensional (K h27 D w) F'] in
/-- Actual constant base-change maps commute with the ORIGINAL R-action. -/
theorem constantMap_action (a : (nativeAffine h27 D w).A) (x : ConstantAlgebra h27 D w F) :
    Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) f
        (constantActionEquiv h27 D w F a x) =
      constantActionEquiv h27 D w F' a
        (Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r b => simp only [constantActionEquiv_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Genuine cover arrow induced by a true finite-constant embedding, contravariantly. -/
def constantCoverHom : constantCover h27 D w F' ⟶ constantCover h27 D w F where
  f := (presentation h27 D w F').symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) f).comp
      (presentation h27 D w F).toAlgHom)
  f_act a y := by
    apply (presentation h27 D w F').injective
    rw [presentation_action]
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
    change Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) f
        (presentation h27 D w F (((constantCover h27 D w F).act a).σ y)) =
      constantActionEquiv h27 D w F' a
        (Algebra.TensorProduct.map (AlgHom.id (nativeAffine h27 D w).R _) f
          (presentation h27 D w F y))
    rw [presentation_action]
    exact constantMap_action h27 D w F F' f a _

/-- The actual cover arrow carries the true constant b to the true constant f(b). -/
theorem constantCoverHom_element (b : F) :
    (constantCoverHom h27 D w F F' f).f (constantElement h27 D w F b) =
      constantElement h27 D w F' (f b) := by
  apply (presentation h27 D w F').injective
  simp only [constantCoverHom,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,constantElement,
    AlgEquiv.apply_symm_apply,Algebra.TensorProduct.map_tmul,map_one]

/-- Full finite-constant naturality on the SAME actual geometric cover fibers. -/
theorem fibrePoint_natural {T : Type v} [CommRing T] [Algebra (K h27 D w) T]
    [Algebra (nativeAffine h27 D w).R T]
    [IsScalarTower (K h27 D w) (nativeAffine h27 D w).R T]
    (e : F' →ₐ[K h27 D w] T) :
    (fibrePoint h27 D w F' T e).comp (constantCoverHom h27 D w F F' f).f =
      fibrePoint h27 D w F T (e.comp f) := by
  apply fibre_ext h27 D w F
  intro b
  rw [AlgHom.comp_apply,constantCoverHom_element,fibrePoint_constant,fibrePoint_constant]
  rfl
end Naturality

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverFibres
