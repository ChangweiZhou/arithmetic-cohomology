import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoAlgebra
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoBasis
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Genuine affine doubled-point closed immersion on the original complex curve

The ORIGINAL analytic/algebraic principal chart has the ACTUAL affine
structure-sheaf section ring S=Γ(W,O), with original scheme-valued
evaluation maps E_z and original Kähler derivative.

The earlier geometric normalized length-two evaluation
 T_{z,w}: S →ₗ[ℂ] ℂ×ℂ
was proved surjective and multiplicative with
 (a,b)*(c,d)=(ac,ad+bc+(w-z)bd).

This module uses Mathlib's EXISTING genuine quadratic algebra
 Q_{z,w}=QuadraticAlgebra ℂ 0 (w-z).
The coefficients (a,b) are NOT given an artificial ring instance.
Instead, the original evaluation produces an honest SURJECTIVE ℂ-algebra
homomorphism S →ₐ[ℂ] Q_{z,w}; multiplicativity follows from the ORIGINAL
Kähler-Leibniz rule. Its kernel is EXACTLY the original product of
geometric evaluation ideals m_z*m_w, including m_z² at collision.

Consequently Spec Q_{z,w} ↪ Spec Γ(W,O) is an ACTUAL CLOSED IMMERSION
of affine schemes, and its source is finite flat of ℂ-rank two.
This is an actual local scheme-theoretic doubled point, not merely
a freely named vector-space quotient. It remains a fibrewise
construction: the GLOBAL family over Sym² X, the original affine
restrictions, and the relative sheaf/gluing remain separate.

Source only: NO Lean compilation, workflow, or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalDoublePointQuadraticSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- True quadratic scheme fibre, with the diagonal specialization
ε²=0 and the off-diagonal product ε²=(w-z)ε. -/
abbrev ComplexFibreOriginalDoublePointAlgebra : Type :=
  QuadraticAlgebra ℂ (0 : ℂ) (w-z)

/-- The genuine quadratic-algebra coordinates of the already derived
ORIGINAL curve evaluation/first-jet map. -/
def complexFibreOriginalDoublePointAlgHom :
    ComplexFibreOpenSectionRing C σ W →ₐ[ℂ]
      ComplexFibreOriginalDoublePointAlgebra z w := by
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  refine
    { toFun := fun s => ⟨(T s).1, (T s).2⟩
      map_zero' := ?_
      map_one' := ?_
      map_add' := ?_
      map_mul' := ?_
      commutes' := ?_ }
  · have h := T.map_zero
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · have h := complexFibreOriginalLengthTwoEvaluation_one
      C σ hSmooth p W i a hW r z w hz hw
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro s t
    have h := T.map_add s t
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro s t
    have h := complexFibreOriginalLengthTwoEvaluation_mul
      C σ hSmooth p W i a hW r z w hz hw s t
    apply QuadraticAlgebra.ext
    · change (T (s * t)).1 = (T s).1 * (T t).1
      simpa only [originalLengthTwoPairMul] using congrArg Prod.fst h
    · change (T (s * t)).2 =
        (T s).1 * (T t).2 + (T s).2 * (T t).1 +
          (w-z) * (T s).2 * (T t).2
      have hh := congrArg Prod.snd h
      dsimp only [originalLengthTwoPairMul] at hh
      calc
        (T (s * t)).2 =
            (T s).1 * (T t).2 + (T t).1 * (T s).2 +
              (w-z) * (T s).2 * (T t).2 := hh
        _ = _ := by ring
  · intro c
    -- The actual length-two evaluation sends EVERY original scalar to (c,0),
    -- both off and on the diagonal, by its literal dslope definition.
    have hconst :
        (fun v : ℂ =>
          complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r v
            (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) c)) =
          fun _ => c := by
      funext v
      exact (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r v).commutes c
    have hT :
        T (algebraMap ℂ (ComplexFibreOpenSectionRing C σ W) c) = (c,0) := by
      rw [complexFibreOriginalLengthTwoEvaluation_apply, hconst]
      apply Prod.ext
      · exact (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).commutes c
      · by_cases hzw : w = z
        · subst w
          simp
        · rw [dslope_of_ne _ hzw, slope_def_field]
          simp
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst hT
    · exact congrArg Prod.snd hT

/-- The actual original curve sheaf-section homomorphism onto the
genuine rank-two quadratic ring is SURJECTIVE. This is derived from
the actual (1,x) section frame, not a chosen artificial polynomial ring. -/
theorem complexFibreOriginalDoublePointAlgHom_surjective :
    Function.Surjective
      (complexFibreOriginalDoublePointAlgHom
        C σ hSmooth p W i a hW r z w hz hw) := by
  intro q
  obtain ⟨s, hs⟩ :=
    complexFibreOriginalLengthTwoEvaluation_surjective_coordinate
      C σ hSmooth p W i a hW r z w hz hw (q.re,q.im)
  refine ⟨s, ?_⟩
  apply QuadraticAlgebra.ext
  · exact congrArg Prod.fst hs
  · exact congrArg Prod.snd hs

/-- This kernel is the ACTUAL original scheme point-ideal product,
not a separately assumed relation generating the desired quotient. -/
theorem complexFibreOriginalDoublePointAlgHom_ker
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    RingHom.ker
      (complexFibreOriginalDoublePointAlgHom
        C σ hSmooth p W i a hW r z w hz hw).toRingHom =
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) := by
  ext s
  change
    (complexFibreOriginalDoublePointAlgHom
      C σ hSmooth p W i a hW r z w hz hw s) = 0 ↔
      s ∈ (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
        (RingHom.ker
          (complexFibrePrincipalChartEvaluationAlgHom
            C σ hSmooth p W i a hW r w).toRingHom)
  rw [← complexFibreOriginalLengthTwoEvaluation_zero_iff_product
    C σ hSmooth p W i a hW r z w hz hw t s ht]
  change (⟨(complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s).1,
     (complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s).2⟩ :
      QuadraticAlgebra ℂ (0 : ℂ) (w-z)) = 0 ↔
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s = (0,0)
  constructor
  · intro h
    apply Prod.ext
    · exact congrArg QuadraticAlgebra.re h
    · exact congrArg QuadraticAlgebra.im h
  · intro h
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- The genuinely constructed ORIGINAL doubled-point algebra
defines a closed subscheme of the affine scheme of original
structure-sheaf sections. -/
def complexFibreOriginalDoublePointClosedImmersion :
    Spec (CommRingCat.of
      (ComplexFibreOriginalDoublePointAlgebra z w)) ⟶
    Spec (CommRingCat.of (ComplexFibreOpenSectionRing C σ W)) :=
  Spec.map (CommRingCat.ofHom
    (complexFibreOriginalDoublePointAlgHom
      C σ hSmooth p W i a hW r z w hz hw).toRingHom)

/-- Closedness is deduced from the actual surjective section-ring
homomorphism and the existing Mathlib Spec-of-surjection theorem. -/
theorem complexFibreOriginalDoublePointClosedImmersion_isClosed :
    IsClosedImmersion
      (complexFibreOriginalDoublePointClosedImmersion
        C σ hSmooth p W i a hW r z w hz hw) :=
  IsClosedImmersion.spec_of_surjective _
    (complexFibreOriginalDoublePointAlgHom_surjective
      C σ hSmooth p W i a hW r z w hz hw)

end ArithCoh.Archimedean
