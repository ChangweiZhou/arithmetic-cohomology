import OriginalPointChartIdealIndexed
import RequestProject.SerreLambda.RegularSequenceExactness

/-!
SOURCE ONLY, NOT COMPILED. This is the immediate original-point consumer of
primeHorizontalOriginalPoint_chartIdeal. The quotient is the section ring of
the SAME original point immersion, not a replacement quotient scheme.

Only existing closed-immersion section surjectivity, the first isomorphism
theorem, equality transport of quotient ideals, and equationAugmentation are
applied. No regular point atlas, Koszul comparison tower, or trace scalar is
postulated. This closes only the local normalized augmentation application
if accepted; it is not the higher global trace attachment.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Archimedean MvPolynomial
open ArithCoh.DRR.Divisor ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.SerreLambda

namespace ArithCoh.Faltings.RRPointChartApplication

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- The SAME original point has a containing standard chart whose actual
section pullback is precisely the explicit point-equation augmentation.
The original section-ring unit maps to 1 without any scalar choice. -/
theorem primeHorizontalOriginalPoint_equationAugmentation :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ k : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
    let p := primeHorizontalOriginalPoint C E σ k
    let j := p.val ≫ complexFibreProjectiveEmbedding C σ
    ∃ (i : Fin (C.dimension + 1))
      (q : AffineSchemePoint (X := complexProjectiveAmbient C σ)
        (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
        (complexProjectiveAmbientChartOpen C σ i)),
      q.val ≫ (complexProjectiveAmbientChartOpen C σ i).ι = j ∧
      (letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
          complexProjectiveAmbientChartOpen C σ i) :=
        affineSectionAlgebra (X := complexProjectiveAmbient C σ)
          (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
          (complexProjectiveAmbientChartOpen C σ i)
       let B := Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
       let e : MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ] B :=
         complexProjectiveAmbientPolynomialAlgEquiv C σ i
       let φ : B →ₐ[ℂ] ℂ :=
         (AffineSchemePoint.toAffineComplexPoint (X := complexProjectiveAmbient C σ)
           (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
           (complexProjectiveAmbientChart_isAffine C σ i) q).toAlgHom
       let a : Fin C.dimension → ℂ := fun r => φ (e (MvPolynomial.X r))
       let F : Fin C.dimension → B := fun r =>
         e (MvPolynomial.X r - MvPolynomial.C (a r))
       ∃ β : Γ(Spec (CommRingCat.of ℂ), j ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ i)
           ≃+* B ⧸ Ideal.span (Set.range F),
         (∀ b : B,
           β ((j.app (complexProjectiveAmbientChartOpen C σ i)).hom b) =
             Ideal.Quotient.mk (Ideal.span (Set.range F)) b) ∧
         β 1 = 1 ∧
         ∀ z : EquationTerm B C.dimension 0,
           β ((j.app (complexProjectiveAmbientChartOpen C σ i)).hom
             (equationZeroEquiv B C.dimension z)) = equationAugmentation F z) := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro k
  classical
  let p := primeHorizontalOriginalPoint C E σ k
  let j := p.val ≫ complexFibreProjectiveEmbedding C σ
  have hj : j ≫ pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    dsimp only [j]
    rw [Category.assoc, complexFibreProjectiveEmbedding_base]
    exact p.property
  letI : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)) j hj
  obtain ⟨i, q, hq, hchart⟩ := primeHorizontalOriginalPoint_chartIdeal C σ E k
  let U := complexProjectiveAmbientChartOpen C σ i
  let B := Γ(complexProjectiveAmbient C σ, U)
  letI : Algebra ℂ B := affineSectionAlgebra (X := complexProjectiveAmbient C σ)
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)) U
  let e : MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ] B :=
    complexProjectiveAmbientPolynomialAlgEquiv C σ i
  let φ : B →ₐ[ℂ] ℂ :=
    (AffineSchemePoint.toAffineComplexPoint (X := complexProjectiveAmbient C σ)
      (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
      (complexProjectiveAmbientChart_isAffine C σ i) q).toAlgHom
  let a : Fin C.dimension → ℂ := fun r => φ (e (MvPolynomial.X r))
  let F : Fin C.dimension → B := fun r =>
    e (MvPolynomial.X r - MvPolynomial.C (a r))
  have hI : Ideal.span (Set.range F) = RingHom.ker (j.app U).hom := hchart.1
  let α : (B ⧸ Ideal.span (Set.range F)) ≃+*
      Γ(Spec (CommRingCat.of ℂ), j ⁻¹ᵁ U) :=
    (Ideal.quotEquivOfEq hI).trans
      (RingHom.quotientKerEquivOfSurjective
        (j.app_surjective U (complexProjectiveAmbientChart_isAffine C σ i)))
  have hα (b : B) : α (Ideal.Quotient.mk (Ideal.span (Set.range F)) b) =
      (j.app U).hom b := by
    simp only [α, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  have hβ (b : B) : α.symm ((j.app U).hom b) =
      Ideal.Quotient.mk (Ideal.span (Set.range F)) b := by
    apply α.injective
    rw [RingEquiv.apply_symm_apply]
    exact (hα b).symm
  refine ⟨i, q, hq, α.symm, hβ, map_one α.symm, ?_⟩
  intro z
  exact hβ (equationZeroEquiv B C.dimension z)

end ArithCoh.Faltings.RRPointChartApplication

#print axioms ArithCoh.Faltings.RRPointChartApplication.primeHorizontalOriginalPoint_equationAugmentation
