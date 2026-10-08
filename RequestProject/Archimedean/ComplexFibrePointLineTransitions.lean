module

public import RequestProject.Archimedean.ComplexFibreLineFrameCharts

/-!
# Actual line coefficients at global complex points

A genuine global point in an algebraic open has a unique lift through its
open immersion. Evaluating a frame transition through this lift is independent
of restriction to any smaller open containing the point. Thus the scalar
identities below are identities of actual evaluated sheaf sections.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuine factorization of a complex point through an open containing it. -/
def complexRationalPointLift (U : (complexFibre C σ).Opens)
    (p : ComplexRationalPoint C σ) (hp : p.val default ∈ U) :
    ComplexFibreAffinePoint C σ U :=
  Classical.choose (exists_affineSchemePoint_of_mem (complexFibreMap C σ) U
    p.val p.property hp)

/-- The selected lift has exactly the original global point. -/
theorem complexRationalPointLift_inclusion (U : (complexFibre C σ).Opens)
    (p : ComplexRationalPoint C σ) (hp : p.val default ∈ U) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ U
      (complexRationalPointLift C σ U p hp) = p := by
  apply Subtype.ext
  exact Classical.choose_spec (exists_affineSchemePoint_of_mem (complexFibreMap C σ) U
    p.val p.property hp)

/-- Monicity of the actual open immersion proves uniqueness of the point lift. -/
theorem complexRationalPointLift_eq (U : (complexFibre C σ).Opens)
    (p : ComplexRationalPoint C σ) (hp : p.val default ∈ U)
    (q : ComplexFibreAffinePoint C σ U)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ U q = p) :
    complexRationalPointLift C σ U p hp = q := by
  apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ U
  exact (complexRationalPointLift_inclusion C σ U p hp).trans hq.symm

variable {L : C.X.Modules} {U V T : (complexFibre C σ).Opens}

/-- The actual algebraic transition evaluated at a genuine point in both frame domains. -/
def complexLineTransitionAt
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V) : ℂ :=
  evaluatedLineTransition (complexFibreMap C σ) A B (U ⊓ V) inf_le_left inf_le_right
    (complexRationalPointLift C σ (U ⊓ V) p ⟨hA, hB⟩)

/-- Any actual lift to any smaller common open gives the same scalar. -/
theorem complexLineTransitionAt_eq_evaluated
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V)
    (W : (complexFibre C σ).Opens) (hU : W ≤ U) (hV : W ≤ V)
    (q : ComplexFibreAffinePoint C σ W)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ W q = p) :
    complexLineTransitionAt C σ A B p hA hB =
      evaluatedLineTransition (complexFibreMap C σ) A B W hU hV q := by
  unfold complexLineTransitionAt
  have hlift := complexRationalPointLift_eq C σ (U ⊓ V) p ⟨hA, hB⟩
    (mapOfLE (complexFibreMap C σ) (le_inf hU hV) q)
    ((ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ (le_inf hU hV) q).trans hq)
  rw [hlift, evaluatedLineTransition_mapOfLE]

/-- The globally evaluated coefficient is nonzero by its genuine inverse. -/
theorem complexLineTransitionAt_ne_zero
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V) :
    complexLineTransitionAt C σ A B p hA hB ≠ 0 :=
  evaluatedLineTransition_ne_zero (complexFibreMap C σ) A B _ _ _ _

/-- A frame's genuine self-transition evaluates to one. -/
theorem complexLineTransitionAt_self
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) :
    complexLineTransitionAt C σ A A p hA hA = 1 := by
  simp only [complexLineTransitionAt, evaluatedLineTransition, lineTransition_self,
    sectionEvaluation, map_one]

/-- Reverse frame coefficients are inverse at the same genuine point. -/
theorem complexLineTransitionAt_mul_reverse
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U) (hB : p.val default ∈ V) :
    complexLineTransitionAt C σ A B p hA hB *
      complexLineTransitionAt C σ B A p hB hA = 1 := by
  let q := complexRationalPointLift C σ (U ⊓ V) p ⟨hA, hB⟩
  have hq := complexRationalPointLift_inclusion C σ (U ⊓ V) p ⟨hA, hB⟩
  rw [complexLineTransitionAt_eq_evaluated C σ A B p hA hB _ inf_le_left inf_le_right q hq,
    complexLineTransitionAt_eq_evaluated C σ B A p hB hA _ inf_le_right inf_le_left q hq]
  exact evaluatedLineTransition_mul_reverse (complexFibreMap C σ) A B _ _ _ q

/-- The three-frame identity is evaluated on the actual triple intersection. -/
theorem complexLineTransitionAt_comp
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (D : ModuleTrivialOn (complexLine C σ L) T)
    (p : ComplexRationalPoint C σ) (hA : p.val default ∈ U)
    (hB : p.val default ∈ V) (hD : p.val default ∈ T) :
    complexLineTransitionAt C σ A B p hA hB *
        complexLineTransitionAt C σ B D p hB hD =
      complexLineTransitionAt C σ A D p hA hD := by
  let W := U ⊓ V ⊓ T
  have hU : W ≤ U := inf_le_left.trans inf_le_left
  have hV : W ≤ V := inf_le_left.trans inf_le_right
  have hT : W ≤ T := inf_le_right
  let q := complexRationalPointLift C σ W p ⟨⟨hA, hB⟩, hD⟩
  have hq := complexRationalPointLift_inclusion C σ W p ⟨⟨hA, hB⟩, hD⟩
  rw [complexLineTransitionAt_eq_evaluated C σ A B p hA hB W hU hV q hq,
    complexLineTransitionAt_eq_evaluated C σ B D p hB hD W hV hT q hq,
    complexLineTransitionAt_eq_evaluated C σ A D p hA hD W hU hT q hq]
  exact evaluatedLineTransition_comp (complexFibreMap C σ) A B D W hU hV hT q

end ArithCoh.Archimedean
