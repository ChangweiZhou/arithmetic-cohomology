module

public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The actual Hom complex of an affine projective resolution

The homology of `P.complex.linearYonedaObj B W` computes the modern
`CategoryTheory.Abelian.Ext`.  The map is prescribed on representatives by
`ProjectiveResolution.extMk`.  In particular this does not identify the older
left-derived-functor `Ext` with the modern Ext type by definition.

The only quotient comparison used here is the existing
`ShortComplex.moduleCatHomologyIso`.  Its boundary submodule is exactly the
kernel of `extMk`, including degree zero.  Linearity follows from the existing
formula for scalar multiplication on Ext and `extMk_comp_mk₀`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits CochainComplex HomComplex

universe u

namespace CategoryTheory.ProjectiveResolution

variable {B : Type u} [CommRing B] {X W : ModuleCat.{u} B}
  (P : ProjectiveResolution X)

/-- In degree zero there are no nonzero coboundaries: the extended resolution
has zero term in degree one. -/
theorem extMk_zero_degree_eq_zero_iff
    (f : P.complex.X 0 ⟶ W) (hf : P.complex.d 1 0 ≫ f = 0) :
    P.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  simp only [← P.extEquivCohomologyClass.apply_eq_iff_eq,
    extEquivCohomologyClass_extMk, extEquivCohomologyClass_zero,
    CohomologyClass.mk_eq_zero_iff]
  rw [Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by simp)]
  constructor
  · rintro ⟨g, hg⟩
    have hg0 : g = 0 :=
      (P.cochainComplex.isZero_of_isStrictlyLE 0 1 (by omega)).eq_of_src _ _
    rw [hg0, comp_zero] at hg
    apply (cancel_epi (P.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom).mp
    simpa using hg.symm
  · rintro rfl
    exact ⟨0, by simp⟩

/-- The concrete cycles of the actual Hom complex. -/
abbrev linearYonedaCocycles (W : ModuleCat.{u} B) (q : ℕ) :=
  LinearMap.ker ((P.complex.linearYonedaObj B W).sc q).g.hom

/-- The concrete boundaries inside the cycles of the actual Hom complex. -/
abbrev linearYonedaBoundaries (W : ModuleCat.{u} B) (q : ℕ) :
    Submodule B (P.linearYonedaCocycles W q) :=
  LinearMap.range ((P.complex.linearYonedaObj B W).sc q).moduleCatToCycles

lemma linearYonedaCocycle_condition {q : ℕ} (f : P.linearYonedaCocycles W q) :
    P.complex.d (q + 1) q ≫ f.1 = 0 := by
  have hf := f.2
  change P.complex.d ((ComplexShape.up ℕ).next q) q ≫ f.1 = 0 at hf
  rw [CochainComplex.next ℕ q] at hf
  exact hf

/-- Regard an actual closed degree-`q` morphism as a cycle. -/
def linearYonedaCocycle {q : ℕ} (f : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) : P.linearYonedaCocycles W q :=
  ⟨f, by
    change P.complex.d ((ComplexShape.up ℕ).next q) q ≫ f = 0
    rw [CochainComplex.next ℕ q]
    exact hf⟩

@[simp]
lemma linearYonedaCocycle_val {q : ℕ} (f : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (P.linearYonedaCocycle f hf).1 = f := rfl

/-- The prescribed linear map from actual Hom cocycles to modern Ext. -/
def linearYonedaCocycleToExt (W : ModuleCat.{u} B) (q : ℕ) :
    P.linearYonedaCocycles W q →ₗ[B] Abelian.Ext X W q where
  toFun f := P.extMk f.1 (q + 1) rfl (P.linearYonedaCocycle_condition f)
  map_add' f g := (P.add_extMk f.1 g.1 (q + 1) rfl
    (P.linearYonedaCocycle_condition f) (P.linearYonedaCocycle_condition g)).symm
  map_smul' b f := by
    rw [Abelian.Ext.smul_eq_comp_mk₀, P.extMk_comp_mk₀]
    simp only [Linear.comp_smul, Category.comp_id]
    rfl

@[simp]
lemma linearYonedaCocycleToExt_apply {q : ℕ} (f : P.linearYonedaCocycles W q) :
    P.linearYonedaCocycleToExt W q f =
      P.extMk f.1 (q + 1) rfl (P.linearYonedaCocycle_condition f) := rfl

lemma mem_linearYonedaBoundaries_iff {q : ℕ} (f : P.linearYonedaCocycles W q) :
    f ∈ P.linearYonedaBoundaries W q ↔
      ∃ g : P.complex.X ((ComplexShape.up ℕ).prev q) ⟶ W,
        P.complex.d q ((ComplexShape.up ℕ).prev q) ≫ g = f.1 := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩

/-- The kernel is the actual boundary submodule, not a transported replacement. -/
theorem linearYonedaBoundaries_eq_ker (W : ModuleCat.{u} B) (q : ℕ) :
    P.linearYonedaBoundaries W q = LinearMap.ker (P.linearYonedaCocycleToExt W q) := by
  ext f
  rw [P.mem_linearYonedaBoundaries_iff, LinearMap.mem_ker,
    P.linearYonedaCocycleToExt_apply]
  cases q with
  | zero =>
      rw [CochainComplex.prev_nat_zero, P.extMk_zero_degree_eq_zero_iff]
      rw [P.complex.shape 0 0 (by simp)]
      simp only [zero_comp, exists_const, eq_comm]
  | succ q =>
      rw [CochainComplex.prev_nat_succ,
        P.extMk_eq_zero_iff _ _ _ _ q rfl]

theorem linearYonedaCocycleToExt_surjective (W : ModuleCat.{u} B) (q : ℕ) :
    Function.Surjective (P.linearYonedaCocycleToExt W q) := by
  intro e
  obtain ⟨f, hf, h⟩ := P.extMk_surjective e (q + 1) rfl
  exact ⟨P.linearYonedaCocycle f hf, h⟩

/-- The quotient of actual Hom cocycles by actual Hom boundaries computes Ext. -/
def linearYonedaQuotientEquivExt (W : ModuleCat.{u} B) (q : ℕ) :
    (P.linearYonedaCocycles W q ⧸ P.linearYonedaBoundaries W q) ≃ₗ[B]
      Abelian.Ext X W q :=
  (Submodule.quotEquivOfEq _ _ (P.linearYonedaBoundaries_eq_ker W q)).trans
    ((P.linearYonedaCocycleToExt W q).quotKerEquivOfSurjective
      (P.linearYonedaCocycleToExt_surjective W q))

@[simp]
lemma linearYonedaQuotientEquivExt_mk {q : ℕ} (f : P.linearYonedaCocycles W q) :
    P.linearYonedaQuotientEquivExt W q (Submodule.Quotient.mk f) =
      P.extMk f.1 (q + 1) rfl (P.linearYonedaCocycle_condition f) := by
  simp [linearYonedaQuotientEquivExt]
  rfl

/-- The bounded-use adapter from the actual Hom cochain complex of a projective
resolution to the modern Ext group. -/
def homologyLinearYonedaEquivExt (W : ModuleCat.{u} B) (q : ℕ) :
    (P.complex.linearYonedaObj B W).homology q ≃ₗ[B] Abelian.Ext X W q :=
  (((P.complex.linearYonedaObj B W).sc q).moduleCatHomologyIso.toLinearEquiv).trans
    (P.linearYonedaQuotientEquivExt W q)

/-- The actual homology class of a closed morphism in the Hom complex. -/
def linearYonedaHomologyClass {q : ℕ} (f : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (P.complex.linearYonedaObj B W).homology q :=
  ((P.complex.linearYonedaObj B W).sc q).moduleCatHomologyIso.toLinearEquiv.symm
    (Submodule.Quotient.mk (P.linearYonedaCocycle f hf))

/-- The class above is obtained by the standard cycle inclusion and homology
projection of the original complex. -/
theorem linearYonedaHomologyClass_eq {q : ℕ} (f : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) :
    P.linearYonedaHomologyClass f hf =
      (((P.complex.linearYonedaObj B W).sc q).moduleCatCyclesIso.inv ≫
        (P.complex.linearYonedaObj B W).homologyπ q) (P.linearYonedaCocycle f hf) := by
  rw [HomologicalComplex.homologyπ, ShortComplex.moduleCatCyclesIso_inv_π]
  rfl

/-- The adapter is prescribed on representatives by `extMk`. -/
@[simp]
theorem homologyLinearYonedaEquivExt_class {q : ℕ} (f : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) :
    P.homologyLinearYonedaEquivExt W q (P.linearYonedaHomologyClass f hf) =
      P.extMk f (q + 1) rfl hf := by
  change P.linearYonedaQuotientEquivExt W q
    (((P.complex.linearYonedaObj B W).sc q).moduleCatHomologyIso.toLinearEquiv
      (((P.complex.linearYonedaObj B W).sc q).moduleCatHomologyIso.toLinearEquiv.symm
        (Submodule.Quotient.mk (P.linearYonedaCocycle f hf)))) = _
  rw [LinearEquiv.apply_symm_apply, P.linearYonedaQuotientEquivExt_mk]
  rfl

/-- Every element of the actual Hom homology has a representative with the
original differential's cocycle condition. -/
theorem linearYonedaHomologyClass_surjective {q : ℕ}
    (z : (P.complex.linearYonedaObj B W).homology q) :
    ∃ (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0),
      P.linearYonedaHomologyClass f hf = z := by
  obtain ⟨f, hf, h⟩ := P.extMk_surjective (P.homologyLinearYonedaEquivExt W q z)
    (q + 1) rfl
  refine ⟨f, hf, (P.homologyLinearYonedaEquivExt W q).injective ?_⟩
  simpa only [homologyLinearYonedaEquivExt_class] using h

/-- Postcomposition is the actual postcomposition of the representing morphism. -/
theorem homologyLinearYonedaEquivExt_class_postcomp {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0)
    {W' : ModuleCat.{u} B} (g : W ⟶ W') :
    (P.homologyLinearYonedaEquivExt W q (P.linearYonedaHomologyClass f hf)).comp
        (Abelian.Ext.mk₀ g) (add_zero _) =
      P.homologyLinearYonedaEquivExt W' q
        (P.linearYonedaHomologyClass (f ≫ g) (by simp [reassoc_of% hf])) := by
  simp only [homologyLinearYonedaEquivExt_class]
  exact P.extMk_comp_mk₀ f (q + 1) rfl hf g

/-- Precomposition by a map of projective resolutions is the actual chain map. -/
theorem homologyLinearYonedaEquivExt_class_precomp {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0)
    {X' : ModuleCat.{u} B} {P' : ProjectiveResolution X'} {g : X' ⟶ X}
    (φ : Hom P' P g) :
    (Abelian.Ext.mk₀ g).comp
        (P.homologyLinearYonedaEquivExt W q (P.linearYonedaHomologyClass f hf))
        (zero_add _) =
      P'.homologyLinearYonedaEquivExt W q
        (P'.linearYonedaHomologyClass (φ.hom.f q ≫ f)
          (by simp [← φ.hom.comm_assoc, hf])) := by
  simp only [homologyLinearYonedaEquivExt_class]
  exact mk₀_comp_extMk f (q + 1) rfl hf φ

end CategoryTheory.ProjectiveResolution
