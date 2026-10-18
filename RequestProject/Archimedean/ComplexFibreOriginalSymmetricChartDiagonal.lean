import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartAffineInvariants
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDiagonal

/-!
# The ACTUAL original diagonal is covered chartwise by U×U

Let X be the real original complex fibre of the Faltings arithmetic
curve, not an affine-line fixture. The diagonal Δ_X:X→B=X×X is a
scheme morphism.

For EVERY genuine original affine open U⊆X, we explicitly construct
its scheme diagonal U→B_U=U×U and prove the commuting square

        U  -------> B_U
        |             |
        v             v
        X  ------->   B.

The equality is checked on BOTH original X projections of B.
The local involution acts trivially on the entire chart diagonal
AS A MORPHISM OF SCHEMES, rather than only on reduced points.

Because original affine opens cover every scheme, these equalities
supply the local diagram at all points on the original diagonal.
They do not prove that U×U charts cover off-diagonal pairs,
construct a Sym² quotient or descend the universal double divisor.

No Lean/Lake/CI, source candidate U.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- Scheme-theoretic ORIGINAL affine chart diagonal
U→U×_{Spec ℂ}U, using the genuine pullback limit. -/
def complexFibreOriginalSymmetricOrderedChartDiagonal :
    complexFibreOriginalSymmetricChartCurve C σ U ⟶
      complexFibreOriginalSymmetricOrderedChart C σ U :=
  pullback.lift
    (𝟙 (complexFibreOriginalSymmetricChartCurve C σ U))
    (𝟙 (complexFibreOriginalSymmetricChartCurve C σ U))
    (by simp)

/-- Its two maps to the TRUE original affine chart U are
literally its identity scheme map. -/
theorem complexFibreOriginalSymmetricOrderedChartDiagonal_first :
    complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
      complexFibreOriginalSymmetricOrderedChartFirst C σ U =
        𝟙 (complexFibreOriginalSymmetricChartCurve C σ U) :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalSymmetricOrderedChartDiagonal_second :
    complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
      complexFibreOriginalSymmetricOrderedChartSecond C σ U =
        𝟙 (complexFibreOriginalSymmetricChartCurve C σ U) :=
  pullback.lift_snd _ _ _

/-- ACTUAL commutation of the original geometric diagonal with the
original U×U chart inclusion. This retains all scheme structure;
no coordinate or pointwise reduction is used. -/
theorem complexFibreOriginalSymmetricOrderedChartDiagonal_natural :
    complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
      complexFibreOriginalSymmetricOrderedChartToPair C σ U =
    complexFibreOriginalSymmetricChartCurveInclusion C σ U ≫
      complexFibreOriginalOrderedPairDiagonal C σ := by
  apply pullback.hom_ext
  · calc
      (complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ U) ≫
          complexFibreOriginalOrderedFirst C σ =
        (complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
          complexFibreOriginalSymmetricOrderedChartFirst C σ U) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_first,
              ← Category.assoc]
      _ = complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [complexFibreOriginalSymmetricOrderedChartDiagonal_first]
            simp
      _ =
        (complexFibreOriginalSymmetricChartCurveInclusion C σ U ≫
          complexFibreOriginalOrderedPairDiagonal C σ) ≫
          complexFibreOriginalOrderedFirst C σ := by
            rw [Category.assoc,
              complexFibreOriginalOrderedPairDiagonal_first]
            simp
  · calc
      (complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ U) ≫
          complexFibreOriginalOrderedSecond C σ =
        (complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
          complexFibreOriginalSymmetricOrderedChartSecond C σ U) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_second,
              ← Category.assoc]
      _ = complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [complexFibreOriginalSymmetricOrderedChartDiagonal_second]
            simp
      _ =
        (complexFibreOriginalSymmetricChartCurveInclusion C σ U ≫
          complexFibreOriginalOrderedPairDiagonal C σ) ≫
          complexFibreOriginalOrderedSecond C σ := by
            rw [Category.assoc,
              complexFibreOriginalOrderedPairDiagonal_second]
            simp

/-- The TRUE factor swap is the IDENTITY on the ORIGINAL
scheme diagonal of each actual U×U chart. Its induced
action on the thickened universal D diagonal is separate
and was handled by ComplexFibreOriginalOrderedUniversalDoubleDiagonalSwap. -/
theorem complexFibreOriginalSymmetricOrderedChartDiagonal_swap_fixed :
    complexFibreOriginalSymmetricOrderedChartDiagonal C σ U ≫
      complexFibreOriginalSymmetricOrderedChartSwap C σ U =
    complexFibreOriginalSymmetricOrderedChartDiagonal C σ U := by
  apply pullback.hom_ext
  · change _ ≫ _ ≫ complexFibreOriginalSymmetricOrderedChartFirst C σ U =
      _ ≫ complexFibreOriginalSymmetricOrderedChartFirst C σ U
    rw [complexFibreOriginalSymmetricOrderedChartSwap_first,
      complexFibreOriginalSymmetricOrderedChartDiagonal_second,
      complexFibreOriginalSymmetricOrderedChartDiagonal_first]
  · change _ ≫ _ ≫ complexFibreOriginalSymmetricOrderedChartSecond C σ U =
      _ ≫ complexFibreOriginalSymmetricOrderedChartSecond C σ U
    rw [complexFibreOriginalSymmetricOrderedChartSwap_second,
      complexFibreOriginalSymmetricOrderedChartDiagonal_first,
      complexFibreOriginalSymmetricOrderedChartDiagonal_second]

end ArithCoh.Archimedean
