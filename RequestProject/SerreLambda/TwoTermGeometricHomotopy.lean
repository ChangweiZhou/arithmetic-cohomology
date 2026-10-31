module

public import RequestProject.SerreLambda.TwoTermCochainHomotopyCore
public import RequestProject.SerreLambda.S3BSerreTwoTermHomotopy

/-! Literal two-term maps and homotopies commute with passage to the actual
cochain complexes and with translation. These are the small adapters needed
to compare independently formed geometric Serre maps on arbitrary models. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]
  {P0 P1 Q0 Q1 T0 T1 : Type}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dT : T0 →ₗ[R] T1}

@[simp] theorem twoTermCochainMap_id :
    twoTermCochainMap (TwoTermHom.id dP) = 𝟙 (twoTermCochain dP) := by
  apply HomologicalComplex.hom_ext
  intro n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

@[simp] theorem twoTermCochainMap_comp (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dT) :
    twoTermCochainMap (g.comp f) = twoTermCochainMap f ≫ twoTermCochainMap g := by
  apply HomologicalComplex.hom_ext
  intro n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

/-- The original degree-one-to-zero homotopy is an actual cochain homotopy,
with every other component literally zero. -/
def twoTermCochainHomotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    Homotopy (twoTermCochainMap f) (twoTermCochainMap g) where
  hom
    | 1, 0 => ModuleCat.ofHom H.h
    | _, _ => 0
  zero i j hij := by
    rcases i with _ | _ | i
    · rfl
    · cases j with
      | zero => exact False.elim (hij rfl)
      | succ j => rfl
    · rfl
  comm i := by
    rcases i with _ | _ | i
    · rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero _ 0 (by simp), add_zero, twoTermCochain_d_zero]
      apply ModuleCat.hom_ext
      change f.f0 = H.h ∘ₗ dP + g.f0
      exact sub_eq_iff_eq_add.mp H.h0
    · rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
      simp only [twoTermCochain_d_succ, zero_comp, zero_add, twoTermCochain_d_zero]
      apply ModuleCat.hom_ext
      change f.f1 = dQ ∘ₗ H.h + g.f1
      exact sub_eq_iff_eq_add.mp H.h1
    · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

@[simp] theorem twoTermHomOfCochainMap_comp
    (f : twoTermCochain dP ⟶ twoTermCochain dQ)
    (g : twoTermCochain dQ ⟶ twoTermCochain dT) :
    twoTermHomOfCochainMap (f ≫ g) =
      (twoTermHomOfCochainMap g).comp (twoTermHomOfCochainMap f) := by
  apply TwoTermHom.ext' <;> rfl

/-- The fully faithful translation extraction preserves literal composition. -/
theorem twoTermMapOfExtension_comp (c : ℤ)
    (f : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c))
    (g : (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dT).extend (ComplexShape.embeddingUpIntGE c)) :
    twoTermMapOfExtension c (f ≫ g) =
      twoTermMapOfExtension c f ≫ twoTermMapOfExtension c g := by
  apply ((ComplexShape.embeddingUpIntGE c).fullyFaithfulExtendFunctor (ModuleCat R)).map_injective
  change HomologicalComplex.extendMap (twoTermMapOfExtension c (f ≫ g)) _ =
    HomologicalComplex.extendMap (twoTermMapOfExtension c f ≫ twoTermMapOfExtension c g) _
  rw [HomologicalComplex.extendMap_comp, twoTermMapOfExtension_map,
    twoTermMapOfExtension_map, twoTermMapOfExtension_map]

/-- Extracting a literally translated two-term map recovers its two original
components, without an unspecified isomorphism of complexes. -/
theorem twoTermMapOfExtension_extend (c : ℤ) (f : TwoTermHom dP dQ) :
    twoTermHomOfCochainMap (twoTermMapOfExtension c
      (HomologicalComplex.extendMap (twoTermCochainMap f) (ComplexShape.embeddingUpIntGE c))) = f := by
  have h : twoTermMapOfExtension c
      (HomologicalComplex.extendMap (twoTermCochainMap f) (ComplexShape.embeddingUpIntGE c)) =
        twoTermCochainMap f := by
    apply ((ComplexShape.embeddingUpIntGE c).fullyFaithfulExtendFunctor (ModuleCat R)).map_injective
    exact twoTermMapOfExtension_map c _
  rw [h, twoTermHomOfCochainMap_map]

end ArithCoh.SerreLambda

