import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwapDescent
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDiagonal

/-!
# The genuine swapped double-point family is fixed on the ORIGINAL diagonal

The original ordered pair transposition fixes the actual diagonal
Δ : X_ℂ → B=X_ℂ×X_ℂ scheme-theoretically, not just on complex points.
Pull the ORIGINAL universal (possibly nonreduced) finite double divisor
d : D=V(I₁ I₂) → B back along Δ.

The ambient transposition acts trivially on this base-changed family's
TRUE T-coordinate, because the total-curve coordinate remains unchanged
and the two parameter points are identified by Δ. Monicity of the actual
closed immersion D↪T then proves that the induced swap is the identity
on the whole base-changed D scheme, including its nilpotent directions.

This is a genuine geometric diagonal-coherence lemma for the next
unordered/symmetric-square descent, NOT an assertion that the symmetric
square has already been constructed.

Source-only, no Lean elaboration, Lake or CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The factor transposition fixes the actual scheme-theoretic
diagonal of X_ℂ×X_ℂ, by BOTH fibre-product projections. -/
theorem complexFibreOriginalOrderedPairSwap_diagonal :
    complexFibreOriginalOrderedPairDiagonal C σ ≫
      complexFibreOriginalOrderedPairSwap C σ =
    complexFibreOriginalOrderedPairDiagonal C σ := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    change _ ≫ _ ≫ complexFibreOriginalOrderedFirst C σ =
      _ ≫ complexFibreOriginalOrderedFirst C σ
    rw [complexFibreOriginalOrderedPairSwap_first,
      complexFibreOriginalOrderedPairDiagonal_first,
      complexFibreOriginalOrderedPairDiagonal_second]
  · simp only [Category.assoc]
    change _ ≫ _ ≫ complexFibreOriginalOrderedSecond C σ =
      _ ≫ complexFibreOriginalOrderedSecond C σ
    rw [complexFibreOriginalOrderedPairSwap_second,
      complexFibreOriginalOrderedPairDiagonal_first,
      complexFibreOriginalOrderedPairDiagonal_second]

/-- The actual fibre product of the original universal double divisor
with the actual diagonal of the ORIGINAL complex curve. This is the
scheme-theoretic thickened double point, not the reduced point scheme. -/
abbrev complexFibreOriginalOrderedDoubleDiagonalFamily : Scheme :=
  pullback (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedPairDiagonal C σ)

/-- Projection to the ACTUAL double divisor of the diagonal family. -/
def complexFibreOriginalOrderedDoubleDiagonalToDouble :
    complexFibreOriginalOrderedDoubleDiagonalFamily C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ :=
  pullback.fst (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedPairDiagonal C σ)

/-- Projection to the original complex curve of the diagonal family. -/
def complexFibreOriginalOrderedDoubleDiagonalToCurve :
    complexFibreOriginalOrderedDoubleDiagonalFamily C σ ⟶
      complexFibre C σ :=
  pullback.snd (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedPairDiagonal C σ)

/-- The true original base-change square, with the actual degree-two
closed subscheme and not a formal rank-two module proxy. -/
theorem complexFibreOriginalOrderedDoubleDiagonal_square :
    complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
      complexFibreOriginalOrderedDoubleToParameters C σ =
    complexFibreOriginalOrderedDoubleDiagonalToCurve C σ ≫
      complexFibreOriginalOrderedPairDiagonal C σ :=
  pullback.condition

/-- Above the ORIGINAL diagonal, the actual T-swap is the identity
on the genuine original ambient total-curve morphism of the fibre
product D×_B X_ℂ. Both its curve and parameter coordinates agree. -/
theorem complexFibreOriginalOrderedDoubleDiagonal_ambientSwap_fixed :
    (complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
      complexFibreOriginalOrderedDoubleImmersion C σ) ≫
        complexFibreOriginalOrderedDoubleTotalSwap C σ =
    complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
      complexFibreOriginalOrderedDoubleImmersion C σ := by
  let φ := complexFibreOriginalOrderedDoubleDiagonalToDouble C σ
  let ψ := complexFibreOriginalOrderedDoubleDiagonalToCurve C σ
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let τT := complexFibreOriginalOrderedDoubleTotalSwap C σ
  let τB := complexFibreOriginalOrderedPairSwap C σ
  let Δ := complexFibreOriginalOrderedPairDiagonal C σ
  have hBase : (φ ≫ j) ≫ π = ψ ≫ Δ := by
    change φ ≫ complexFibreOriginalOrderedDoubleToParameters C σ = ψ ≫ Δ
    exact complexFibreOriginalOrderedDoubleDiagonal_square C σ
  apply pullback.hom_ext
  · rw [Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_first]
  · calc
      ((φ ≫ j) ≫ τT) ≫ π =
          ((φ ≫ j) ≫ π) ≫ τB := by
            simp only [Category.assoc]
            rw [show τT ≫ π = π ≫ τB from
              complexFibreOriginalOrderedDoubleTotalSwap_projection C σ]
      _ = (ψ ≫ Δ) ≫ τB := by rw [hBase]
      _ = ψ ≫ Δ := by
            rw [Category.assoc, complexFibreOriginalOrderedPairSwap_diagonal]
      _ = (φ ≫ j) ≫ π := hBase.symm

/-- The actual original scheme D's involution, when pulled back to
the nonreduced double point over Δ, becomes the identity in D.
The proof cancels the TRUE closed immersion, so it includes all
nilpotent structure rather than checking reduced points alone. -/
theorem complexFibreOriginalOrderedDoubleDiagonal_doubleSwap_fixed :
    complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
      complexFibreOriginalOrderedDoubleSchemeSwap C σ =
    complexFibreOriginalOrderedDoubleDiagonalToDouble C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
        complexFibreOriginalOrderedDoubleSchemeSwap C σ) ≫ j =
      (complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫ j) ≫
        complexFibreOriginalOrderedDoubleTotalSwap C σ := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleSchemeSwap_immersion,
            ← Category.assoc]
    _ = complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫ j :=
      complexFibreOriginalOrderedDoubleDiagonal_ambientSwap_fixed C σ

/-- Lift the genuine D swap to the actual base-changed doubled fibre
D×_B X_ℂ using its scheme-theoretic pullback universal property. -/
noncomputable def complexFibreOriginalOrderedDoubleDiagonalSwap :
    complexFibreOriginalOrderedDoubleDiagonalFamily C σ ⟶
      complexFibreOriginalOrderedDoubleDiagonalFamily C σ :=
  pullback.lift
    (complexFibreOriginalOrderedDoubleDiagonalToDouble C σ ≫
      complexFibreOriginalOrderedDoubleSchemeSwap C σ)
    (complexFibreOriginalOrderedDoubleDiagonalToCurve C σ)
    (by
      rw [complexFibreOriginalOrderedDoubleDiagonal_doubleSwap_fixed]
      exact complexFibreOriginalOrderedDoubleDiagonal_square C σ)

/-- The original factor-exchange involution is the IDENTITY on the
entire actual nonreduced diagonal double scheme (not just its points).
This is the precise diagonal coherence needed before constructing an
unordered universal degree-two divisor. -/
theorem complexFibreOriginalOrderedDoubleDiagonalSwap_eq_id :
    complexFibreOriginalOrderedDoubleDiagonalSwap C σ =
      𝟙 (complexFibreOriginalOrderedDoubleDiagonalFamily C σ) := by
  apply pullback.hom_ext
  · simp only [complexFibreOriginalOrderedDoubleDiagonalSwap,
      pullback.lift_fst, Category.id_comp,
      complexFibreOriginalOrderedDoubleDiagonal_doubleSwap_fixed]
    rfl
  · simp only [complexFibreOriginalOrderedDoubleDiagonalSwap,
      pullback.lift_snd, Category.id_comp]
    rfl

end ArithCoh.Archimedean
