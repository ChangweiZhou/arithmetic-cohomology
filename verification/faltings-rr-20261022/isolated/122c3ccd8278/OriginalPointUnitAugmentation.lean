import OriginalPointEquationAugmentation
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.RelativeCanonical.PullbackUnit

/-! SOURCE ONLY, NOT COMPILED. A literal application of existing
unit_app_unit_comp to the SAME original point augmentation. This is not a
new coefficient/sheafification construction, and is not a trace-one proof. -/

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

/-- The SAME original point has an actual global adjunction-unit augmentation.
On its containing chart this original global arrow is precisely the point-
equation augmentation, using the previously established normalized beta.
No higher comparison, residue scalar, or trace assertion is made. -/
theorem primeHorizontalOriginalPoint_unitAugmentation :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ k : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
    let p := primeHorizontalOriginalPoint C E σ k
    let j := p.val ≫ complexFibreProjectiveEmbedding C σ
    let O := SheafOfModules.unit (complexProjectiveAmbient C σ).ringCatSheaf
    let ε := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app O ≫
      (Scheme.Modules.pushforward j).map
        (ArithCoh.RelativeCanonical.pullbackUnitIso j).hom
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
           β (ε.app (complexProjectiveAmbientChartOpen C σ i) b) =
             Ideal.Quotient.mk (Ideal.span (Set.range F)) b) ∧
         β 1 = 1 ∧
         ∀ z : EquationTerm B C.dimension 0,
           β (ε.app (complexProjectiveAmbientChartOpen C σ i)
             (equationZeroEquiv B C.dimension z)) = equationAugmentation F z) := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro k
  classical
  let p := primeHorizontalOriginalPoint C E σ k
  let j := p.val ≫ complexFibreProjectiveEmbedding C σ
  let O := SheafOfModules.unit (complexProjectiveAmbient C σ).ringCatSheaf
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app O ≫
    (Scheme.Modules.pushforward j).map
      (ArithCoh.RelativeCanonical.pullbackUnitIso j).hom
  have hε : ε = ArithCoh.RelativeCanonical.structureSheafMap j := by
    exact ArithCoh.DRR.Divisor.unit_app_unit_comp j
  obtain ⟨i, q, hq, β, hβ, hOne, hAug⟩ :=
    primeHorizontalOriginalPoint_equationAugmentation C E σ k
  refine ⟨i, q, hq, β, ?_, hOne, ?_⟩
  · intro b
    change β (ε.app (complexProjectiveAmbientChartOpen C σ i) b) = _
    rw [hε]
    exact hβ b
  · intro z
    change β (ε.app (complexProjectiveAmbientChartOpen C σ i)
      (equationZeroEquiv
        Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
        C.dimension z)) = _
    rw [hε]
    exact hAug z

end ArithCoh.Faltings.RRPointChartApplication

#print axioms ArithCoh.Faltings.RRPointChartApplication.primeHorizontalOriginalPoint_unitAugmentation
