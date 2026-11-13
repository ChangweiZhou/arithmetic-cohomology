import RequestProject.Archimedean.ComplexProjectiveAmbientPolynomial
import RequestProject.Archimedean.SectionPointEvaluationIdeal
import RequestProject.Archimedean.SmoothAffinePointPresentation
import Mathlib.Combinatorics.Nullstellensatz
import RequestProject.Archimedean.ComplexFibreCompact
import FaltingsPrimeHorizontalSupportAttachment

/-!
SOURCE ONLY, NOT COMPILED. One application on the actual base-changed
projective ambient and an existing standard chart containing the SAME point. No general vanishing-ideal theorem,
new chart, sheafification, Koszul tower, or trace assertion is introduced.

Source reuse gate:
* complexProjectiveAmbientPolynomialAlgEquiv and its _X theorem provide
  the actual chart, including the original scalars and coordinate sections.
* q and hq below are obtained from the existing literal application
    exists_affineSchemePoint_of_mem f U j hj hx
  where hj : j ≫ f = 𝟙 _ and hx : j default ∈ U.
* affinePointEvaluation_ker_eq_sectionIdeal retains this SAME j.
* This Mathlib snapshot has no located direct multivariate ker_eval/span
  declaration. Its existing combinatorial Nullstellensatz, specialized ONLY
  to singleton sets at these actual complex coordinates, supplies the needed
  ideal containment. This file does not declare a new general kernel lemma.

The unchanged Groebner and Nullstellensatz sources have accepted central
compile receipts in import-cut02. This application is a revised, unverified
source-only candidate; no compiler was invoked by its preparation worker.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Archimedean MvPolynomial

namespace ArithCoh.Faltings.RRPointChartApplication

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

section Indexed

variable (i : Fin (C.dimension + 1))
local notation "P" => complexProjectiveAmbient C σ
local notation "U" => complexProjectiveAmbientChartOpen C σ i
local notation "f" => pullback.snd (structureMap (𝓞 K) C.dimension)
  (complexArithmeticBaseMap K σ)
local notation "B" => Γ(P, U)

local instance : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
local instance : Algebra (𝓞 K)
    Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
local instance : Algebra ℂ B := affineSectionAlgebra (X := P) f U

/-- Indexed form of the checked literal chart application. The family is
(X_(i.succAbove r)-a_r X_i)/X_i, retaining this chart index and order.
No permutation to chart zero or normalized S6 identification is asserted. -/
theorem actualPointChartIdeal (j : Spec (CommRingCat.of ℂ) ⟶ P)
    (q : AffineSchemePoint (X := P) f U) (hq : q.val ≫ (U).ι = j) :
    let e : MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ] B :=
      complexProjectiveAmbientPolynomialAlgEquiv C σ i
    let φ : B →ₐ[ℂ] ℂ := (AffineSchemePoint.toAffineComplexPoint (X := P) f
      (complexProjectiveAmbientChart_isAffine C σ i) q).toAlgHom
    let a : Fin C.dimension → ℂ := fun r => φ (e (MvPolynomial.X r))
    Ideal.span (Set.range (fun r : Fin C.dimension =>
      e (MvPolynomial.X r - MvPolynomial.C (a r)))) =
        RingHom.ker (j.app U).hom ∧
    ∀ r : Fin C.dimension,
      e (MvPolynomial.X r - MvPolynomial.C (a r)) =
        (show B from (complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension i)
          (coordinateSection (𝓞 K) C.dimension i (i.succAbove r))) -
        algebraMap ℂ B (a r) := by
  classical
  let e : MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ] B :=
      complexProjectiveAmbientPolynomialAlgEquiv C σ i
  let φ : B →ₐ[ℂ] ℂ := (AffineSchemePoint.toAffineComplexPoint (X := P) f
    (complexProjectiveAmbientChart_isAffine C σ i) q).toAlgHom
  let a : Fin C.dimension → ℂ := fun r => φ (e (MvPolynomial.X r))
  let Ua : (P).affineOpens := ⟨U, complexProjectiveAmbientChart_isAffine C σ i⟩
  letI : QuasiCompact j :=
    ⟨fun V _ _ => (Set.toFinite (j ⁻¹' V)).isCompact⟩
  change Ideal.span (Set.range (fun r : Fin C.dimension =>
    e (MvPolynomial.X r - MvPolynomial.C (a r)))) =
      RingHom.ker (j.app U).hom ∧ _
  have hEval : φ.comp e.toAlgHom = MvPolynomial.aeval a := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  have hpoly :
      Ideal.span (Set.range (fun r : Fin C.dimension =>
        MvPolynomial.X r - MvPolynomial.C (a r))) =
      RingHom.ker (MvPolynomial.aeval a).toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.range_subset_iff]
      intro r
      change (MvPolynomial.aeval a)
        (MvPolynomial.X r - MvPolynomial.C (a r)) = 0
      simp only [map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, sub_self]
    · intro g hg
      have hgEval : MvPolynomial.eval a g = 0 := by
        change (MvPolynomial.aeval a) g = 0 at hg
        simpa only [MvPolynomial.aeval_eq_eval] using hg
      obtain ⟨v, _, hv⟩ :=
        MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
          (fun r : Fin C.dimension => ({a r} : Finset ℂ))
          (fun r => Finset.singleton_nonempty (a r)) g (by
            intro x hx
            have hxa : x = a := funext fun r => Finset.mem_singleton.mp (hx r)
            simpa only [hxa] using hgEval)
      have hv' : Finsupp.linearCombination (MvPolynomial (Fin C.dimension) ℂ)
          (fun r => MvPolynomial.X r - MvPolynomial.C (a r)) v = g := by
        simpa only [Finset.prod_singleton] using hv.symm
      change g ∈ Submodule.span (MvPolynomial (Fin C.dimension) ℂ)
        (Set.range (fun r => MvPolynomial.X r - MvPolynomial.C (a r)))
      rw [← Finsupp.range_linearCombination]
      exact ⟨v, hv'⟩
  have hComap : (RingHom.ker φ.toRingHom).comap e.toRingHom =
      RingHom.ker (MvPolynomial.aeval a).toRingHom := by
    rw [RingHom.comap_ker]
    exact congrArg (fun z : MvPolynomial (Fin C.dimension) ℂ →ₐ[ℂ] ℂ =>
      RingHom.ker z.toRingHom) hEval
  constructor
  · calc
      Ideal.span (Set.range (fun r : Fin C.dimension =>
          e (MvPolynomial.X r - MvPolynomial.C (a r)))) =
        Ideal.map e.toRingHom (Ideal.span (Set.range (fun r : Fin C.dimension =>
          MvPolynomial.X r - MvPolynomial.C (a r)))) := by
            rw [Ideal.map_span, ← Set.range_comp]
            rfl
      _ = Ideal.map e.toRingHom (RingHom.ker (MvPolynomial.aeval a).toRingHom) :=
        congrArg (Ideal.map e.toRingHom) hpoly
      _ = RingHom.ker φ.toRingHom := by
        rw [← hComap]
        exact Ideal.map_comap_of_surjective e.toRingHom e.surjective _
      _ = j.ker.ideal Ua :=
        affinePointEvaluation_ker_eq_sectionIdeal (X := P) f j Ua q hq
      _ = RingHom.ker (j.app U).hom := Scheme.Hom.ker_apply j Ua
  · intro r
    have hX : e (MvPolynomial.X r) =
        (complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension i)
          (coordinateSection (𝓞 K) C.dimension i (i.succAbove r)) := by
      exact complexProjectiveAmbientPolynomialAlgEquiv_X C σ i r
    calc
      e (MvPolynomial.X r - MvPolynomial.C (a r)) =
          e (MvPolynomial.X r) - e (MvPolynomial.C (a r)) := map_sub _ _ _
      _ = _ := congrArg₂ (fun x y : B => x - y) hX (e.commutes (a r))

end Indexed

section OriginalPrimePoint

open ArithCoh.DRR.Divisor ArithCoh.Faltings.RiemannRochConstruction

variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- Apply the existing cover and point-factorization producers to the SAME
retained prime-horizontal point. Chart membership, the over-base equation,
and q/hq are derived here, not supplied as canonical residue premises.
This identifies only the equation ideal and indexed coordinate sections. -/
theorem primeHorizontalOriginalPoint_chartIdeal :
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
       let e : MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ]
           Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
         complexProjectiveAmbientPolynomialAlgEquiv C σ i
       let φ : Γ(complexProjectiveAmbient C σ,
           complexProjectiveAmbientChartOpen C σ i) →ₐ[ℂ] ℂ :=
         (AffineSchemePoint.toAffineComplexPoint (X := complexProjectiveAmbient C σ)
           (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
           (complexProjectiveAmbientChart_isAffine C σ i) q).toAlgHom
       let a : Fin C.dimension → ℂ := fun r => φ (e (MvPolynomial.X r))
       Ideal.span (Set.range (fun r : Fin C.dimension =>
         e (MvPolynomial.X r - MvPolynomial.C (a r)))) =
           RingHom.ker (j.app (complexProjectiveAmbientChartOpen C σ i)).hom ∧
       ∀ r : Fin C.dimension,
         e (MvPolynomial.X r - MvPolynomial.C (a r)) =
           (show Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
             from (complexProjectiveAmbientProjection C σ).app
               (standardOpen (𝓞 K) C.dimension i)
               (coordinateSection (𝓞 K) C.dimension i (i.succAbove r))) -
           algebraMap ℂ Γ(complexProjectiveAmbient C σ,
             complexProjectiveAmbientChartOpen C σ i) (a r)) := by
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
  obtain ⟨i, hxi⟩ := complexFibreCurveChartOpen_exists C σ (p.val default)
  have hx : j default ∈ complexProjectiveAmbientChartOpen C σ i := by
    change p.val default ∈ complexFibreProjectiveEmbedding C σ ⁻¹ᵁ
      complexProjectiveAmbientChartOpen C σ i
    rw [complexProjectiveAmbientChart_curve_preimage]
    exact hxi
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem
    (X := complexProjectiveAmbient C σ)
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexProjectiveAmbientChartOpen C σ i) j hj hx
  refine ⟨i, q, hq, ?_⟩
  exact actualPointChartIdeal C σ i j q hq

end OriginalPrimePoint

end ArithCoh.Faltings.RRPointChartApplication

#print axioms ArithCoh.Faltings.RRPointChartApplication.actualPointChartIdeal
#print axioms ArithCoh.Faltings.RRPointChartApplication.primeHorizontalOriginalPoint_chartIdeal
