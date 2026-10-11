import RequestProject.Archimedean.ComplexFibreCotangentBaseChange
import RequestProject.Archimedean.ConormalAdjunctionNormalization

/-! The literal original complex-curve cotangent maps produce determinant
adjunction after two scalar extensions. Only the local bases are parameters;
the splitting, exactness and quotient surjectivity are constructed from the
original smooth geometry. Common local bases are supplied separately. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance localizedAdjunctionSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (i : Fin (C.dimension + 1)) (S T : Type*) [CommRing S] [CommRing T]
  [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S] [Algebra S T]

 def complexFibreDoubleCotangentSplitting :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    { e : T ⊗[S] (S ⊗[A] P.CotangentSpace) ≃ₗ[T]
        (T ⊗[S] (S ⊗[A] P.Cotangent)) ×
          (T ⊗[S] (S ⊗[A] KaehlerDifferential ℂ A)) //
      (∀ x, e ((P.cotangentComplex.baseChange S).baseChange T x) = (x, 0)) ∧
      (∀ x, (P.toKaehler.baseChange S).baseChange T x = (e x).2) } := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCotangentBaseChange C σ hSmooth i S
  exact ⟨splitCotangentBaseChange E.val,
    splitCotangentBaseChange_injection (P.cotangentComplex.baseChange S) E.val E.property.1,
    splitCotangentBaseChange_quotient (P.toKaehler.baseChange S) E.val E.property.2⟩

include hSmooth in
 theorem complexFibreDoubleCotangent_exact :
    let P := complexFibreCoordinatePolynomialExtension C σ i
    Function.Exact ((P.cotangentComplex.baseChange S).baseChange T)
      ((P.toKaehler.baseChange S).baseChange T) := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCotangentBaseChange C σ hSmooth i S
  exact splitCotangentBaseChange_exact (P.cotangentComplex.baseChange S)
    (P.toKaehler.baseChange S) E.val E.property.1 E.property.2

include hSmooth in
 theorem complexFibreDoubleCotangent_surjective :
    Function.Surjective (((complexFibreCoordinatePolynomialExtension C σ i).toKaehler.baseChange S).baseChange T) := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreCotangentBaseChange C σ hSmooth i S
  exact splitCotangentBaseChange_surjective (P.toKaehler.baseChange S) E.val E.property.2

 def complexFibreLocalizedTensorAdjunction {n : ℕ}
    (b : Module.Basis (Fin n) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        (complexFibreCoordinatePolynomialExtension C σ i).Cotangent)))
    (q : Module.Basis (Fin 1) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        KaehlerDifferential ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)))) :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    (Module.Dual T (ExteriorAlgebra.exteriorPower T n (T ⊗[S] (S ⊗[A] P.Cotangent))) ⊗[T]
      ExteriorAlgebra.exteriorPower T (n + 1) (T ⊗[S] (S ⊗[A] P.CotangentSpace))) ≃ₗ[T]
        (T ⊗[S] (S ⊗[A] KaehlerDifferential ℂ A)) := by
  let P := complexFibreCoordinatePolynomialExtension C σ i
  let E := complexFibreDoubleCotangentSplitting C σ hSmooth i S T
  exact conormalTensorAdjunction ((P.cotangentComplex.baseChange S).baseChange T) b
    ((P.toKaehler.baseChange S).baseChange T)
    (complexFibreDoubleCotangent_exact C σ hSmooth i S T)
    (complexFibreDoubleCotangent_surjective C σ hSmooth i S T)
    q E.val E.property.1 E.property.2

 theorem complexFibreLocalizedTensorAdjunction_lift {n : ℕ}
    (b : Module.Basis (Fin n) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        (complexFibreCoordinatePolynomialExtension C σ i).Cotangent)))
    (q : Module.Basis (Fin 1) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        KaehlerDifferential ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)))) :
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    ∀ (φ : Module.Dual T (ExteriorAlgebra.exteriorPower T n
      (T ⊗[S] (S ⊗[A] P.Cotangent))))
      (x : T ⊗[S] (S ⊗[A] P.CotangentSpace)),
      complexFibreLocalizedTensorAdjunction C σ hSmooth i S T b q
        (φ ⊗ₜ[T] exteriorPower.ιMulti T (n + 1)
          (Fin.snoc (fun j => (P.cotangentComplex.baseChange S).baseChange T (b j)) x)) =
        φ (exteriorPower.ιMulti T n b) • (P.toKaehler.baseChange S).baseChange T x := by
  dsimp only
  intro φ x
  unfold complexFibreLocalizedTensorAdjunction
  exact conormalTensorAdjunction_lift _ _ _ _ _ _ _ _ _ φ x

 theorem complexFibreLocalizedTensorAdjunction_basis_independent {n : ℕ}
    (b b' : Module.Basis (Fin n) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        (complexFibreCoordinatePolynomialExtension C σ i).Cotangent)))
    (q : Module.Basis (Fin 1) T (T ⊗[S]
      (S ⊗[Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)]
        KaehlerDifferential ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)))) :
    (complexFibreLocalizedTensorAdjunction C σ hSmooth i S T b' q).toLinearMap =
      (complexFibreLocalizedTensorAdjunction C σ hSmooth i S T b q).toLinearMap := by
  unfold complexFibreLocalizedTensorAdjunction
  exact conormalTensorAdjunction_basis_independent _ _ _ _ _ _ _ _ _ b'

end ArithCoh.Archimedean
