import ActualTautologicalLogFrobenioid

/-!
# The defining field functor is an equivalence on the actual log Frobenioid

The original cover object, divisor, Frobenius degree and every pullback remain
unchanged. The inverse applies the defining analytic field isomorphism to
the same fixed rational function. This is the ordinary field interpretation
of log(F), distinct from the nonlinear unit-to-log correspondence.

No source post-link, FieldInterpretation, horizontal Lambda or q comparison
is assumed. The only analytic input is the existing exact NativeLogarithm.
DRAFT: pending the root's serialized compiler check.
-/
noncomputable section

namespace Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence

open CategoryTheory Iut.Frobenioid
open ActualTautologicalLogFrobenioid

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (Γ : AddSubgroup ℝ)

/-- Inverse on the original fixed rational-function group at EACH cover. -/
def inverseFixedFunctionMap (A : OrbitObj (PAdicGalois.GK p K)) :
    (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).obj A →+
      (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
        (PAdicGalois.ord_smul p K) Γ).obj A where
  toFun x := ⟨logRationalEquiv L x.1, x.2.1, by
    intro σ hσ
    have h := congrArg (logRationalEquiv L) (x.2.2 σ hσ)
    change logRationalEquiv L
      ((logRationalEquiv L).symm (σ • logRationalEquiv L x.1)) =
      logRationalEquiv L x.1 at h
    simpa only [AddEquiv.apply_symm_apply] using h⟩
  map_zero' := Subtype.ext ((logRationalEquiv L).map_zero)
  map_add' x y := Subtype.ext ((logRationalEquiv L).map_add _ _)

@[simp] theorem inverseFixedFunctionMap_left
    (A : OrbitObj (PAdicGalois.GK p K))
    (x : (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).obj A) :
    inverseFixedFunctionMap p L K Γ A (logFixedFunctionMap L K Γ A x) = x :=
  Subtype.ext ((logRationalEquiv L).apply_symm_apply x.1)

@[simp] theorem inverseFixedFunctionMap_right
    (A : OrbitObj (PAdicGalois.GK p K))
    (x : (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).obj A) :
    logFixedFunctionMap L K Γ A (inverseFixedFunctionMap p L K Γ A x) = x :=
  Subtype.ext ((logRationalEquiv L).symm_apply_apply x.1)

theorem inverseFixedFunctionMap_div
    (A : OrbitObj (PAdicGalois.GK p K))
    (x : (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).obj A) :
    (divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).app A (inverseFixedFunctionMap p L K Γ A x) =
    (divGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).app A x := rfl

theorem inverseFixedFunctionMap_natural
    {A B : OrbitObj (PAdicGalois.GK p K)} (f : A ⟶ B)
    (x : (bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).obj B) :
    inverseFixedFunctionMap p L K Γ A
      ((bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).pb f x) =
    (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).pb f (inverseFixedFunctionMap p L K Γ B x) := by
  apply Subtype.ext
  change logRationalEquiv L
    ((logRationalEquiv L).symm (OrbitHom.rep f • logRationalEquiv L x.1)) =
    OrbitHom.rep f • logRationalEquiv L x.1
  exact (logRationalEquiv L).apply_symm_apply _

/-- The inverse functor keeps the same actual cover and arithmetic divisor. -/
def inverseDefiningFieldFunctor : LogFrobenioid L K Γ ⥤ PAdicGalois.GFrob p K Γ where
  obj X := ⟨X.base, X.α⟩
  map {X Y} f :=
    { deg := f.deg
      base := f.base
      div := f.div
      div_mem := f.div_mem
      u := inverseFixedFunctionMap p L K Γ _ f.u
      rel := by
        rw [inverseFixedFunctionMap_div]
        exact f.rel }
  map_id X := by
    apply Model.hom_ext
    · rfl
    · rfl
    · rfl
    · change inverseFixedFunctionMap p L K Γ X.base 0 = 0
      exact map_zero (inverseFixedFunctionMap p L K Γ X.base)
  map_comp {X Y Z} f g := by
    apply Model.hom_ext
    · rfl
    · rfl
    · rfl
    · change inverseFixedFunctionMap p L K Γ X.base
        ((bGal (PAdicGalois.GK p K) (logOrd L) (logOrd_smul L K) Γ).pb f.base g.u +
          (g.deg : ℕ) • f.u) =
        (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p K) Γ).pb f.base
            (inverseFixedFunctionMap p L K Γ Y.base g.u) +
          (g.deg : ℕ) • inverseFixedFunctionMap p L K Γ X.base f.u
      rw [map_add, map_nsmul, inverseFixedFunctionMap_natural]

@[simp] theorem inverseDefiningFieldFunctor_left
    {X Y : PAdicGalois.GFrob p K Γ} (f : X ⟶ Y) :
    (inverseDefiningFieldFunctor p L K Γ).map
      ((definingFieldFunctor L K Γ).map f) = f := by
  apply Model.hom_ext
  · rfl
  · rfl
  · rfl
  · exact inverseFixedFunctionMap_left p L K Γ _ _

@[simp] theorem inverseDefiningFieldFunctor_right
    {X Y : LogFrobenioid L K Γ} (f : X ⟶ Y) :
    (definingFieldFunctor L K Γ).map
      ((inverseDefiningFieldFunctor p L K Γ).map f) = f := by
  apply Model.hom_ext
  · rfl
  · rfl
  · rfl
  · exact inverseFixedFunctionMap_right p L K Γ _ _

/-- The actual tautological FIELD interpretation is an equivalence of the
original Frobenioids, with identity cover/divisor components in both directions. -/
def definingFieldEquivalence : PAdicGalois.GFrob p K Γ ≌ LogFrobenioid L K Γ where
  functor := definingFieldFunctor L K Γ
  inverse := inverseDefiningFieldFunctor p L K Γ
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun f => by
    simp only [Functor.id_map, Iso.refl_hom, Functor.comp_map,
      inverseDefiningFieldFunctor_left]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun f => by
    simp only [Functor.id_map, Iso.refl_hom, Functor.comp_map,
      inverseDefiningFieldFunctor_right]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by
    simp only [NatIso.ofComponents_hom_app, Iso.refl_hom]
    exact (Category.comp_id _).trans ((definingFieldFunctor L K Γ).map_id X)

end Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence

#print axioms Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence.inverseFixedFunctionMap
#print axioms Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence.inverseFixedFunctionMap_natural
#print axioms Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence.inverseDefiningFieldFunctor
#print axioms Iut.SourceFaithful.LocalAllLogDefiningFieldEquivalence.definingFieldEquivalence
