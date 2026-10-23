module

public import RequestProject.SerreLambda.ExtEquationChangeMatrix
public import RequestProject.SerreLambda.EquationYonedaNaturality
public import RequestProject.SerreLambda.RegularSequenceAllCodimensions
public import RequestProject.SerreLambda.RegularSequenceAllCodimensionsContinuation

/-!
# Actual regular-equation fundamental classes under matrix changes

The canonical quotient map and the concrete exterior-induced comparison of
the existing equation resolution are supplied to retained-row Yoneda
naturality. Consequently the normalized actual Ext classes transform by the
determinant of the actual coefficient matrix, including codimension zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

universe u
variable {B : Type u} [CommRing B] {n : ℕ}

theorem matrixEquationIdeal_le (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    Ideal.span (Set.range g) ≤ Ideal.span (Set.range f) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [ha i]
  apply Ideal.sum_mem
  intro j hj
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The actual quotient map in the direction induced by g = a f. -/
def equationQuotientMap (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    equationSyzygy g 0 ⟶ equationSyzygy f 0 :=
  ModuleCat.ofHom (Ideal.Quotient.factorₐ B (matrixEquationIdeal_le f g a ha)).toLinearMap

theorem equationComparison_augmentation (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j) :
    (equationAugmentation f).comp (equationComparison a 0) =
      (equationQuotientMap f g a ha).hom.comp (equationAugmentation g) := by
  rw [equationComparison_zero, LinearMap.comp_id]
  apply LinearMap.ext
  intro x
  rfl

/-- Naturality of the actual cochain-to-Yoneda map for the constructed
arbitrary-matrix comparison of the existing equation resolution. -/
theorem equationTopExtMap_matrix {k : ℕ} (f g : Fin (k + 1) → B)
    (a : Matrix (Fin (k + 1)) (Fin (k + 1)) B)
    (ha : ∀ i, g i = ∑ j, a i j * f j)
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g)
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    (Ext.mk₀ (equationQuotientMap f g a ha)).comp (equationTopExtMap f hf φ)
        (zero_add (k + 1)) =
      equationTopExtMap g hg (φ.comp (equationComparison a (k + 1))) :=
  equationTopExtMap_naturality f g (equationComparison a)
    (equationComparison_differential f g a ha) (equationQuotientMap f g a ha)
    (equationComparison_augmentation f g a ha) hf hg φ

/-- The determinant law for actual normalized Yoneda fundamental classes.
The top scalar is derived from the concrete exterior map, not imposed on Ext. -/
theorem equationTopExtGenerator_matrix {k : ℕ} (f g : Fin (k + 1) → B)
    (a : Matrix (Fin (k + 1)) (Fin (k + 1)) B)
    (ha : ∀ i, g i = ∑ j, a i j * f j)
    (hf : RegularEquationFamily (k + 1) f) (hg : RegularEquationFamily (k + 1) g) :
    (Ext.mk₀ (equationQuotientMap f g a ha)).comp (equationTopExtGenerator f hf)
        (zero_add (k + 1)) = a.det • equationTopExtGenerator g hg :=
  equationTopExtGenerator_naturality f g (equationComparison a)
    (equationComparison_differential f g a ha) (equationQuotientMap f g a ha)
    (equationComparison_augmentation f g a ha) hf hg a.det
    (equationComparison_topGenerator a)

/-- The same actual fundamental-class law in every codimension. Empty
equations use the canonical quotient identity and actual Ext degree zero. -/
theorem equationExtTopGenerator_matrix (f g : Fin n → B)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i, g i = ∑ j, a i j * f j)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g) :
    (Ext.mk₀ (equationQuotientMap f g a ha)).comp (equationExtTopGenerator f hf)
        (zero_add n) = a.det • equationExtTopGenerator g hg := by
  cases n with
  | zero =>
      have hfg : f = g := Subsingleton.elim _ _
      subst g
      have hu : equationQuotientMap f f a ha = 𝟙 _ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        refine Quotient.inductionOn x ?_
        intro b
        rfl
      rw [hu, Ext.mk₀_id_comp]
      simp
  | succ k => exact equationTopExtGenerator_matrix f g a ha hf hg

end ArithCoh.SerreLambda.ExtEquationChange
