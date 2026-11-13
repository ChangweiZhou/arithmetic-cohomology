import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairInvariantCocycle
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Arbitrary original symmetric-pair affine-chart overlaps reduce to a TRUE affine intersection

For actual affine curve opens U,V, both W_U,W_V are genuine affine
opens in the ORIGINAL ordered pair scheme B=X_C×_C X_C.

The mathematical point is to prove that U∩V is itself affine:
the ORIGINAL complex curve is proper over Spec C, hence separated;
its terminal diagonal is a closed immersion and therefore affine.
The pinned Mathlib theorem IsAffineOpen.inf then applies to the
actual Zariski opens U,V of the real complex fibre.

Their original two-coordinate pair loci satisfy the literal
scheme-open equality W_U∩W_V = W_(U∩V).
Thus EVERY pairwise overlap has a concrete affine chart whose
source is the actual product (U∩V)×_C(U∩V), via the genuine
source-level chart identification previously constructed.

This is NOT the missing invariant quotient sheaf descent:
taking invariants does not automatically commute with arbitrary
localization, and we still need the true module/localization
theorems and mixed-chart quotient transition functions.

No Lean/Lake/CI run: U source candidate only.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ORIGINAL complex fibre is separated as a SCHEME.
Its structure morphism is proper by actual base change of the
original arithmetic projective curve. Since Spec C is affine
(and hence separated), the absolute terminal morphism is
separated, giving the actual closed diagonal. -/
theorem complexFibreOriginal_isSeparated :
    (complexFibre C σ).IsSeparated := by
  let X := complexFibre C σ
  let f := complexFibreMap C σ
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsSeparated f := inferInstance
  letI : IsAffineHom
      (terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
  letI : IsSeparated
      (terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
  refine ⟨?_⟩
  rw [show terminal.from X =
      f ≫ terminal.from (Spec (CommRingCat.of ℂ))
    from terminal.hom_ext _ _]
  infer_instance

/-- Both arbitrary original affine curve opens have an AFFINE
intersection, by their genuine scheme separatedness. This
is a real geometric instance, not an assumption about
intersections of arbitrary open subsets of a scheme. -/
theorem complexFibreOriginalAffineOpen_inf_isAffine
    (U V : (complexFibre C σ).affineOpens) :
    IsAffineOpen (U.1 ⊓ V.1) := by
  let X := complexFibre C σ
  letI : IsSeparated (terminal.from X) :=
    (complexFibreOriginal_isSeparated C σ).1
  letI : IsClosedImmersion (pullback.diagonal (terminal.from X)) :=
    inferInstance
  letI : IsAffineHom (pullback.diagonal (terminal.from X)) :=
    inferInstance
  exact U.2.inf V.2

/-- A TRUE affine open of the original curve representing
the actual intersection U∩V. -/
def complexFibreOriginalAffineOpen_inf
    (U V : (complexFibre C σ).affineOpens) :
    (complexFibre C σ).affineOpens :=
  ⟨U.1 ⊓ V.1, complexFibreOriginalAffineOpen_inf_isAffine C σ U V⟩

/-- Affine intersection lies in the first actual original open. -/
theorem complexFibreOriginalAffineOpen_inf_le_left
    (U V : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalAffineOpen_inf C σ U V).1 ≤ U.1 :=
  inf_le_left

theorem complexFibreOriginalAffineOpen_inf_le_right
    (U V : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalAffineOpen_inf C σ U V).1 ≤ V.1 :=
  inf_le_right

/-- The ORIGINAL pair-locus overlap is precisely the pair locus
for the ORIGINAL affine intersection. Not just an equality
of restricted complex rational point-sets. -/
theorem complexFibreOriginalSymmetricPairOpen_inf
    (U V : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricPairOpen C σ
      (complexFibreOriginalAffineOpen_inf C σ U V) =
    complexFibreOriginalSymmetricPairOpen C σ U ⊓
      complexFibreOriginalSymmetricPairOpen C σ V := by
  apply TopologicalSpace.Opens.ext
  intro b
  change
    ((complexFibreOriginalOrderedFirst C σ b ∈ U.1 ⊓ V.1) ∧
      (complexFibreOriginalOrderedSecond C σ b ∈ U.1 ⊓ V.1)) ↔
    ((complexFibreOriginalOrderedFirst C σ b ∈ U.1 ∧
      complexFibreOriginalOrderedSecond C σ b ∈ U.1) ∧
     (complexFibreOriginalOrderedFirst C σ b ∈ V.1 ∧
      complexFibreOriginalOrderedSecond C σ b ∈ V.1))
  tauto

/-- Every ACTUAL original pair-chart intersection is AFFINE:
identify it with the genuine already constructed product chart
for the curve intersection U∩V. -/
theorem complexFibreOriginalSymmetricPairOpen_inf_isAffine
    (U V : (complexFibre C σ).affineOpens) :
    IsAffineOpen (complexFibreOriginalSymmetricPairOpen C σ U ⊓
      complexFibreOriginalSymmetricPairOpen C σ V) := by
  rw [← complexFibreOriginalSymmetricPairOpen_inf C σ U V]
  exact complexFibreOriginalSymmetricPairOpen_isAffine C σ
    (complexFibreOriginalAffineOpen_inf C σ U V)

/-- Exact original affine-overlap chart with its real
scheme-theoretic source, not a synthetic polynomial ring.
This is the future restriction domain for invariant gluing. -/
noncomputable def complexFibreOriginalSymmetricPairOpen_overlapIso
    (U V : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricOrderedChart C σ
        (complexFibreOriginalAffineOpen_inf C σ U V) ≅
      (complexFibreOriginalSymmetricPairOpen C σ U ⊓
        complexFibreOriginalSymmetricPairOpen C σ V).toScheme := by
  rw [← complexFibreOriginalSymmetricPairOpen_inf C σ U V]
  exact complexFibreOriginalSymmetricPairChartIso C σ
    (complexFibreOriginalAffineOpen_inf C σ U V)

end ArithCoh.Archimedean
