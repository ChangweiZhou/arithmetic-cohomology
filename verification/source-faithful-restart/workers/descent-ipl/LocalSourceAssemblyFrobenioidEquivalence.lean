import LocalSourceAssemblyFrobenioidFunctor
import LocalSourceAssemblyOrbitEquivalence
import LocalAllLogDefiningFieldEquivalence

/-!
# The genuine finite post-equivalence of a field-bearing source arrow

The inverse on each fixed PREQUOTIENT rational-function group is the
inverse of the SAME actual field map. Fullness and essential surjectivity
are proved on original covers/functions, not assumed. Composing with the
checked defining log-field equivalence yields the correctly oriented
LogFrobenioid-to-GFrob arrow used by the finite source consumer.

This constructs the field-bearing branch. It does not assert that the
entire full source poly-family is field-induced, or that an arbitrary
categorical postarrow has a canonical additive field map.
UNVERIFIED draft; no compiler process has run for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence

open CategoryTheory Iut.Frobenioid ActualGaloisUnits ActualTautologicalLogFrobenioid
open LocalSourceAssemblyFrobenioidFunctor

variable (p : Nat.Primes)
  (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (c : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  (ground : ∀ x : PadicAlgCl p, x ∈ Kpre ↔ c x ∈ Ksucc)
  (Γ : AddSubgroup ℝ)

/-- Literal inverse field map on each actual fixed rational-function group. -/
def inverseFixedFunctionMap (A : OrbitObj (PAdicGalois.GK p Kpre)) :
    (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).obj
        ((baseFunctor p Kpre Ksucc c ground).obj A) →+
    (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).obj A where
  toFun y := ⟨(rationalMap p c).symm y.val, by
    change PAdicGalois.ord p ((rationalMap p c).symm y.val) ∈ Γ
    have h := rationalMap_ord p c ((rationalMap p c).symm y.val)
    rw [AddEquiv.apply_symm_apply] at h
    rw [← h]
    exact y.property.1,
    by
      intro sigma hsigma
      apply (rationalMap p c).injective
      rw [rationalMap_galois p Kpre Ksucc c ground sigma,
        AddEquiv.apply_symm_apply]
      exact y.property.2
        (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground sigma)
        ⟨sigma, hsigma, rfl⟩⟩
  map_zero' := Subtype.ext ((rationalMap p c).symm.map_zero)
  map_add' x y := Subtype.ext ((rationalMap p c).symm.map_add x.val y.val)

theorem inverse_left (A : OrbitObj (PAdicGalois.GK p Kpre))
    (x : (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).obj A) :
    inverseFixedFunctionMap p Kpre Ksucc c ground Γ A
      (fixedFunctionMap p Kpre Ksucc c ground Γ A x) = x :=
  Subtype.ext ((rationalMap p c).symm_apply_apply x.val)

theorem inverse_right (A : OrbitObj (PAdicGalois.GK p Kpre))
    (y : (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).obj
        ((baseFunctor p Kpre Ksucc c ground).obj A)) :
    fixedFunctionMap p Kpre Ksucc c ground Γ A
      (inverseFixedFunctionMap p Kpre Ksucc c ground Γ A y) = y :=
  Subtype.ext ((rationalMap p c).apply_symm_apply y.val)

theorem inverse_div (A : OrbitObj (PAdicGalois.GK p Kpre))
    (y : (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).obj
        ((baseFunctor p Kpre Ksucc c ground).obj A)) :
    (divGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ).app A
        (inverseFixedFunctionMap p Kpre Ksucc c ground Γ A y) =
    (divGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ).app _ y := by
  have h := fixedFunctionMap_div p Kpre Ksucc c ground Γ A
    (inverseFixedFunctionMap p Kpre Ksucc c ground Γ A y)
  rw [inverse_right] at h
  exact h.symm

/-- Preimage of EVERY actual Frobenioid morphism; the same degree, divisor
and inverse field rational function satisfy the original source relation. -/
def homPreimage {X Y : PAdicGalois.GFrob p Kpre Γ}
    (f : (functor p Kpre Ksucc c ground Γ).obj X ⟶
      (functor p Kpre Ksucc c ground Γ).obj Y) : X ⟶ Y where
  deg := f.deg
  base := LocalSourceAssemblyOrbitEquivalence.unmap
    (LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground) f.base
  div := f.div
  div_mem := f.div_mem
  u := inverseFixedFunctionMap p Kpre Ksucc c ground Γ X.base f.u
  rel := by
    rw [inverse_div]
    exact f.rel

theorem map_homPreimage {X Y : PAdicGalois.GFrob p Kpre Γ}
    (f : (functor p Kpre Ksucc c ground Γ).obj X ⟶
      (functor p Kpre Ksucc c ground Γ).obj Y) :
    (functor p Kpre Ksucc c ground Γ).map
      (homPreimage p Kpre Ksucc c ground Γ f) = f := by
  apply Model.hom_ext
  · rfl
  · exact LocalSourceAssemblyOrbitEquivalence.map_unmap _ f.base
  · rfl
  · exact inverse_right p Kpre Ksucc c ground Γ X.base f.u

theorem homPreimage_map {X Y : PAdicGalois.GFrob p Kpre Γ} (f : X ⟶ Y) :
    homPreimage p Kpre Ksucc c ground Γ
      ((functor p Kpre Ksucc c ground Γ).map f) = f := by
  apply Model.hom_ext
  · rfl
  · exact LocalSourceAssemblyOrbitEquivalence.unmap_map _ f.base
  · rfl
  · exact inverse_left p Kpre Ksucc c ground Γ X.base f.u

instance full : (functor p Kpre Ksucc c ground Γ).Full where
  map_surjective f := ⟨homPreimage p Kpre Ksucc c ground Γ f,
    map_homPreimage p Kpre Ksucc c ground Γ f⟩

instance faithful : (functor p Kpre Ksucc c ground Γ).Faithful where
  map_injective {X Y} {f g} h := by
    have he := congrArg (homPreimage p Kpre Ksucc c ground Γ) h
    simpa only [homPreimage_map] using he

theorem obj_surjective : Function.Surjective (functor p Kpre Ksucc c ground Γ).obj := by
  intro Y
  let sigma := LocalSourceAssemblyPostField.galoisMap p Kpre Ksucc c ground
  refine ⟨⟨ActualOrbitTransport.object sigma.symm Y.base, Y.α⟩, ?_⟩
  have h := LocalSourceAssemblyOrbitEquivalence.object_inverse sigma Y.base
  cases Y with
  | mk B alpha =>
    exact congrArg (fun A : OrbitObj (PAdicGalois.GK p Ksucc) =>
      (⟨A, alpha⟩ : PAdicGalois.GFrob p Ksucc Γ)) h

instance essSurj : (functor p Kpre Ksucc c ground Γ).EssSurj :=
  (functor p Kpre Ksucc c ground Γ).essSurj_of_surj
    (obj_surjective p Kpre Ksucc c ground Γ)

instance isEquivalence : (functor p Kpre Ksucc c ground Γ).IsEquivalence where

/-- The actual same-field-map arithmetic equivalence, with all covers retained. -/
def equivalence : PAdicGalois.GFrob p Kpre Γ ≌ PAdicGalois.GFrob p Ksucc Γ :=
  (functor p Kpre Ksucc c ground Γ).asEquivalence

/-- Correct source orientation: the field-bearing post-arrow acts AFTER the
tautological log construction, not in place of the nonlinear partial log. -/
def logPostEquivalence (L : NativeLogarithm p) :
    LogFrobenioid L Kpre Γ ≌ PAdicGalois.GFrob p Ksucc Γ :=
  (LocalAllLogDefiningFieldEquivalence.definingFieldEquivalence p L Kpre Γ).symm.trans
    (equivalence p Kpre Ksucc c ground Γ)

end Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence

#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence.inverseFixedFunctionMap
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence.homPreimage
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence.equivalence
#print axioms Iut.SourceFaithful.LocalSourceAssemblyFrobenioidEquivalence.logPostEquivalence
