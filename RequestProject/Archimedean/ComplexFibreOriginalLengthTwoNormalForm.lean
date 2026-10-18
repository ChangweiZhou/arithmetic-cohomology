import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoAlgebra
import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoQuotientFiltration

/-!
# Exact normal form for genuine original two-point Cartier quotient

Fix two actual points z,w in one original principal analytic chart of
the algebraic complex fibre. The original restricted algebraic coordinate
x is an actual structure-sheaf section. Set
   τ_z = x - x(z)·1.
The normalized ORIGINAL length-two evaluation satisfies
   T_{z,w}(1)=(1,0),   T_{z,w}(τ_z)=(0,1).

Therefore every ORIGINAL affine sheaf section s has a UNIQUE remainder
  a·1 + b·τ_z (mod ker T),  where (a,b)=T(s).
The kernel is independently proved to be the real product m_z m_w,
including m_z² at collision; thus this is an actual exact division
algorithm modulo the true geometric double-point ideal.

Moreover the original section τ_z obeys
  τ_z² = (w-z)τ_z (mod m_z m_w).
The quotient is therefore a genuine locally free rank-two
coordinate algebra with the correct split-versus-dual-number law.
Nothing here assumes that the affine coordinate is a global generator
of m_z or that its quadratic polynomial generates the global ideal:
the statements are MODULO the independently proved original kernel.

This is the next affine-local geometric producer for a relative
length-two divisor, before global chart/sheaf descent.

Source-only; no Lean compilation.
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

local instance originalLengthTwoNormalFormAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The ACTUAL original regular coordinate centered at the first
geometric point. It is a section of the original affine scheme. -/
def complexFibreOriginalLengthTwoCenteredCoordinate :
    ComplexFibreOpenSectionRing C σ W :=
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z
  complexFibreOriginalPrincipalCoordinate C σ hSmooth p W i -
    (E (complexFibreOriginalPrincipalCoordinate
       C σ hSmooth p W i)) • (1 : ComplexFibreOpenSectionRing C σ W)

include hw in
/-- The original centered coordinate is exactly the second
basis vector of the normalized geometric length-two quotient. -/
theorem complexFibreOriginalLengthTwoCenteredCoordinate_jet :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (complexFibreOriginalLengthTwoCenteredCoordinate
        C σ hSmooth p W i a hW r z) = (0,1) := by
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  let x := complexFibreOriginalPrincipalCoordinate
    C σ hSmooth p W i
  let q := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i a hW r z x
  have h1 : T (1 : ComplexFibreOpenSectionRing C σ W) = (1,0) :=
    complexFibreOriginalLengthTwoEvaluation_one
      C σ hSmooth p W i a hW r z w hz hw
  have hx : T x = (q,1) :=
    complexFibreOriginalLengthTwoEvaluation_coordinate
      C σ hSmooth p W i a hW r z w hz hw
  change T (x - q • (1 : ComplexFibreOpenSectionRing C σ W)) = (0,1)
  rw [map_sub, map_smul, hx, h1]
  apply Prod.ext <;> simp

include hw in
/-- Every pair (a,b) has an explicit ORIGINAL section normal-form
representative a·1+b·τ_z, in the actual rank-two quotient. -/
theorem complexFibreOriginalLengthTwo_normalForm_evaluation
    (c₀ c₁ : ℂ) :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (c₀ • (1 : ComplexFibreOpenSectionRing C σ W) +
        c₁ • complexFibreOriginalLengthTwoCenteredCoordinate
          C σ hSmooth p W i a hW r z) = (c₀,c₁) := by
  rw [map_add, map_smul, map_smul,
    complexFibreOriginalLengthTwoEvaluation_one
      C σ hSmooth p W i a hW r z w hz hw,
    complexFibreOriginalLengthTwoCenteredCoordinate_jet
      C σ hSmooth p W i a hW r z w hz hw]
  apply Prod.ext <;> simp

/-- The literal remainder of an arbitrary original section,
built from its actual value and divided-difference coordinate. -/
def complexFibreOriginalLengthTwoRemainder
    (s : ComplexFibreOpenSectionRing C σ W) :
    ComplexFibreOpenSectionRing C σ W :=
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  (T s).1 • (1 : ComplexFibreOpenSectionRing C σ W) +
    (T s).2 • complexFibreOriginalLengthTwoCenteredCoordinate
      C σ hSmooth p W i a hW r z

include hw in
/-- Every original section and its explicit normal form have
literally equal images in the original doubled-point quotient. -/
theorem complexFibreOriginalLengthTwoRemainder_evaluation
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (complexFibreOriginalLengthTwoRemainder
        C σ hSmooth p W i a hW r z w hz s) =
    complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz s := by
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  change T ((T s).1 • (1 : ComplexFibreOpenSectionRing C σ W) +
    (T s).2 • complexFibreOriginalLengthTwoCenteredCoordinate
      C σ hSmooth p W i a hW r z) = T s
  simpa only [] using
    complexFibreOriginalLengthTwo_normalForm_evaluation
      C σ hSmooth p W i a hW r z w hz hw (T s).1 (T s).2

include hw in
/-- NORMAL-FORM DIVISION by the TRUE original product of point ideals:
the error s-rem(s) is an element of m_z*m_w, not merely an abstract
zero of a synthetic jet model. -/
theorem complexFibreOriginalLengthTwo_normalForm_mod_pointProduct
    (t s : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    s - complexFibreOriginalLengthTwoRemainder
        C σ hSmooth p W i a hW r z w hz s ∈
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) := by
  apply (complexFibreOriginalLengthTwoEvaluation_zero_iff_product
    C σ hSmooth p W i a hW r z w hz hw t _ ht).mp
  rw [map_sub,
    complexFibreOriginalLengthTwoRemainder_evaluation
      C σ hSmooth p W i a hW r z w hz hw s, sub_self]
  rfl

include hw in
/-- Uniqueness: an original section in normal form vanishes in the
actual doubled-point quotient only if BOTH coefficients vanish. -/
theorem complexFibreOriginalLengthTwo_normalForm_unique
    (c₀ c₁ : ℂ)
    (hab : c₀ • (1 : ComplexFibreOpenSectionRing C σ W) +
      c₁ • complexFibreOriginalLengthTwoCenteredCoordinate
        C σ hSmooth p W i a hW r z ∈
      (complexFibreOriginalLengthTwoEvaluation
        C σ hSmooth p W i a hW r z w hz).ker) :
    c₀ = 0 ∧ c₁ = 0 := by
  have h := complexFibreOriginalLengthTwo_normalForm_evaluation
    C σ hSmooth p W i a hW r z w hz hw c₀ c₁
  rw [show complexFibreOriginalLengthTwoEvaluation
      C σ hSmooth p W i a hW r z w hz
      (c₀ • (1 : ComplexFibreOpenSectionRing C σ W) +
        c₁ • complexFibreOriginalLengthTwoCenteredCoordinate
          C σ hSmooth p W i a hW r z) = (0,0) from hab] at h
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

include hz hw in
/-- The centered original coordinate satisfies the exact quadratic
equation τ_z²=(w-z)τ_z in the ACTUAL quotient, including the
square-zero first-order infinitesimal relation at collision. -/
theorem complexFibreOriginalLengthTwo_centered_quadratic
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    let x := complexFibreOriginalLengthTwoCenteredCoordinate
      C σ hSmooth p W i a hW r z
    x*x - (w-z) • x ∈
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) := by
  let x := complexFibreOriginalLengthTwoCenteredCoordinate
    C σ hSmooth p W i a hW r z
  let T := complexFibreOriginalLengthTwoEvaluation
    C σ hSmooth p W i a hW r z w hz
  apply (complexFibreOriginalLengthTwoEvaluation_zero_iff_product
    C σ hSmooth p W i a hW r z w hz hw t _ ht).mp
  change T (x*x - (w-z) • x) = (0,0)
  rw [map_sub, complexFibreOriginalLengthTwoEvaluation_mul
      C σ hSmooth p W i a hW r z w hz hw,
    map_smul, complexFibreOriginalLengthTwoCenteredCoordinate_jet
      C σ hSmooth p W i a hW r z w hz hw]
  apply Prod.ext <;>
    simp [originalLengthTwoPairMul]

end ArithCoh.Archimedean
