import RequestProject.Archimedean.ComplexFibreOriginalNonaffineTargetOpenLattice
import RequestProject.Archimedean.ComplexFibreOriginalNonaffineRestrictedSwap
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Faltings nonaffine scheme quotient: DESCEND an entire TRUE TARGET AFFINE COVER

Let f:B=X_ℂ×_ℂX_ℂ→Y be any original scheme morphism into an
arbitrary target Y (possibly nonaffine and nonseparated), invariant
under the ACTUAL ordered-pair swap. The original finite
surjective q:B→Q has exact orbit fibres and iteration 101
constructs the UNIQUE open W⊆Q with q⁻¹W=f⁻¹V
for EVERY target Zariski open V⊆Y.

To glue true local scheme factors into Y, these individually
descended opens must COVER Q, not just be uniquely chosen.
For an arbitrary family of genuine affine target opens
V_i⊆Y covering Y, this module constructs the REAL descended
family W_i, proves that it covers the entire original glued
symmetric scheme Q, and proves that every actual overlap
W_i∩W_j corresponds to the SAME exact target overlap
V_i∩V_j on the original ordered source.

The proof of coverage uses the original q-surjectivity:
given y∈Q choose b∈B above y, then f(b) lies in one of the
actual target affine opens, so y lies in its descended W_i.
No target quasi-compactness, finite subcover, abstract quotient
sheaf, or compatibility field is assumed.

This closes the TOPOLOGICAL cover-and-overlap part of nonaffine
categorical quotient gluing. The still missing nontrivial step
is the STRUCTURE-SHEAF equalizer on those W_i and construction
of the associated genuine scheme morphisms W_i→V_i.
Neither finite/surjective q nor topological cover descent
alone proves that missing ringed-space property.

Source-level U, not Lean/Lake/CI/kernel verified.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Every genuine affine cover V_i of any NONAFFINE target
Y of an original invariant scheme map f:B→Y descends
to a genuine covering family of opens W_i of the SAME Q.

Both covering and preimage equations are derived from
the actual q-orbit/open-descent theorems. -/
theorem complexFibreOriginalNonaffineAffineCover_descends
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
    {ι : Type*} (V : ι → Y.affineOpens)
    (hCover : ∀ y : Y, ∃ i : ι, y ∈ (V i).1) :
    ∃ W : ι → (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      (∀ i, (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ
        W i = f ⁻¹ᵁ (V i).1) ∧
      (⨆ i, W i) = ⊤ := by
  classical
  have hExists (i : ι) :
      ∃ W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
        (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
          f ⁻¹ᵁ (V i).1 :=
    (complexFibreOriginalSymmetricQuotient_targetOpen_existsUnique
      C σ hSmooth f hf (V i).1).exists
  choose W hW using hExists
  refine ⟨W,hW,?_⟩
  apply TopologicalSpace.Opens.ext
  intro y
  change (y ∈ ⨆ i, W i) ↔ True
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨b,hb⟩ :=
      (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ) y
    obtain ⟨i,hi⟩ := hCover (f b)
    have hmem := congrArg
      (fun O : (complexFibreOriginalOrderedPairBase C σ).Opens => b ∈ O)
      (hW i)
    have hiW : complexFibreOriginalGlobalSymmetricQuotient C σ b ∈ W i := by
      exact hmem.mpr hi
    have hyW : y ∈ W i := by simpa only [hb] using hiW
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hyW⟩

/-- The descended target affine cover has the correct
scheme-open intersections, not merely an abstract covering
of the underlying set. Every original source overlap
is the exact inverse image of the ORIGINAL target
affine intersection. -/
theorem complexFibreOriginalNonaffineAffineCover_overlap
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    {ι : Type*} (V : ι → Y.affineOpens)
    (W : ι → (complexFibreOriginalSymmetricGluedScheme C σ).Opens)
    (hW : ∀ i, (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ
      W i = f ⁻¹ᵁ (V i).1)
    (i j : ι) :
    (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ
      (W i ⊓ W j) =
    f ⁻¹ᵁ ((V i).1 ⊓ (V j).1) := by
  exact complexFibreOriginalSymmetricQuotient_targetOpen_inf
    C σ f (V i).1 (V j).1 (W i) (W j) (hW i) (hW j)

end ArithCoh.Archimedean
