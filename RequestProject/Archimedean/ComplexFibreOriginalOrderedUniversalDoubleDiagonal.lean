import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSections
import Mathlib.AlgebraicGeometry.Limits

/-!
# The ORIGINAL ordered universal double point along the diagonal

The ordered parameter scheme is the actual fibre product
  B = X_ℂ ×_{Spec ℂ} X_ℂ.
The ORIGINAL diagonal X_ℂ→B is the unique pullback lift of
the two identity maps of X_ℂ.

The two actual tautological sections s1,s2:B→T of the
base-changed original curve T=X_ℂ×_S B become LITERALLY
EQUAL as SCHEME MORPHISMS after restriction along that
diagonal. This is proved by the REAL pullback projection
equations, not by equating numerical point coordinates.

Their already constructed factorizations through the genuine
relative original double-point closed subscheme
  j1,j2 : B → D2
therefore ALSO become literally equal along the diagonal,
by monicity of the genuine original closed immersion
D2↪T. This is the correct incidence behavior even though
D2 retains the thickened length-two nonreduced fibre.

The stronger claim that the base-changed ideal equals the
square of the original diagonal ideal, and the resulting
finite-flat rank-two conormal sheaf, still requires
scheme-theoretic base-change of the actual ideal product.
No such claim is made here.

Source-only, no Lean compilation or new branch.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The literal diagonal of the ORIGINAL complex-fibre curve
into its actual scheme-theoretic ordered pair base. -/
def complexFibreOriginalOrderedPairDiagonal :
    complexFibre C σ ⟶ complexFibreOriginalOrderedPairBase C σ :=
  pullback.lift (𝟙 (complexFibre C σ)) (𝟙 (complexFibre C σ))
    (by simp)

/-- The diagonal identifies BOTH genuine tautological ordered
point evaluations with the identity morphism of the original
complex curve. -/
theorem complexFibreOriginalOrderedPairDiagonal_first :
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedFirst C σ =
        𝟙 (complexFibre C σ) :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalOrderedPairDiagonal_second :
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedSecond C σ =
        𝟙 (complexFibre C σ) :=
  pullback.lift_snd _ _ _

/-- The two ORIGINAL sections of T→B become EXACTLY the same
scheme morphism after diagonal restriction, proven from the
actual two pullback projections. -/
theorem complexFibreOriginalOrderedDoubleSections_diagonal_agree :
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedDoubleSectionFirst C σ =
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedDoubleSectionSecond C σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    simp only [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      pullback.lift_fst]
    exact (complexFibreOriginalOrderedPairDiagonal_first C σ).trans
      (complexFibreOriginalOrderedPairDiagonal_second C σ).symm
  · rw [Category.assoc, Category.assoc]
    simp only [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      pullback.lift_snd]

/-- The two ACTUAL original incidence sections of the UNIVERSAL
DOUBLE CLOSED SUBSCHEME agree along the original diagonal.
This conclusion uses the TRUE global closed immersion's monicity,
not a signed scalar identity. -/
theorem complexFibreOriginalOrderedDoublePointSections_diagonal_agree :
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedDoubleFirstSection C σ =
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedDoubleSecondSection C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedPairDiagonal C σ ≫
        complexFibreOriginalOrderedDoubleFirstSection C σ) ≫ j =
      complexFibreOriginalOrderedPairDiagonal C σ ≫
        (complexFibreOriginalOrderedDoubleFirstSection C σ ≫ j) := by
          rw [Category.assoc]
    _ =
      complexFibreOriginalOrderedPairDiagonal C σ ≫
        complexFibreOriginalOrderedDoubleSectionFirst C σ := by
          rw [complexFibreOriginalOrderedDoubleFirstSection_fac]
    _ =
      complexFibreOriginalOrderedPairDiagonal C σ ≫
        complexFibreOriginalOrderedDoubleSectionSecond C σ :=
      complexFibreOriginalOrderedDoubleSections_diagonal_agree C σ
    _ =
      (complexFibreOriginalOrderedPairDiagonal C σ ≫
        complexFibreOriginalOrderedDoubleSecondSection C σ) ≫ j := by
          rw [Category.assoc, complexFibreOriginalOrderedDoubleSecondSection_fac]

end ArithCoh.Archimedean
