import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import RequestProject.Archimedean.ComplexFibreOriginalNonaffineRestrictedQuotient
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Faltings quotient into NONAFFINE targets: canonical descent of target opens

Let q:B=X_ℂ×X_ℂ→Q be the actual original finite,
surjective symmetric quotient candidate and f:B→Y an
original swap-invariant SCHEME morphism to an arbitrary
(possibly nonaffine or nonseparated) scheme Y.

Iteration 76 constructed, for each target Zariski open V⊆Y,
a quotient open W⊆Q satisfying q⁻¹W=f⁻¹V.
Existence ALONE gives no canonical localization, and
would leave ambiguity when gluing restricted scheme maps.

Using surjectivity of the SAME original q on every scheme
point, we prove that the map on Zariski opens
  (q⁻¹ᵁ):Opens(Q)→Opens(B)
is INJECTIVE. Consequently for each target open V
there is exactly ONE W with that original inverse-image
identity. We further prove these unique descended opens
respect the full order relation and pairwise intersections:
a target cover may therefore be transported to Q
without arbitrary choices of chart refinements.

This is the precise *topological* gluing-input needed for
nonaffine target scheme factorization. It does NOT supply
the missing regular-section sheaf equalizer or local stalk
homomorphisms. In particular no inference from a finite
surjective topological quotient to a categorical SCHEME
coequalizer is made.

Source-level U candidate; no Lean/Lake/kernel run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- All genuine original Zariski quotient opens are determined
uniquely by inverse image along the SAME global q:B→Q.
No separatedness or affine structure of a target is assumed. -/
theorem complexFibreOriginalSymmetricQuotient_preimageOpen_injective :
    Function.Injective
      (fun W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens =>
        (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W) := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  intro W W' h
  apply TopologicalSpace.Opens.ext
  intro y
  obtain ⟨x,hx⟩ :=
    (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ) y
  have hmem := congrArg
    (fun O : (complexFibreOriginalOrderedPairBase C σ).Opens => x ∈ O) h
  change q x ∈ W ↔ q x ∈ W' at hmem
  simpa only [hx] using hmem

/-- Every open V of an arbitrary NONAFFINE target has exactly
one descended open W of the ACTUAL original quotient, with
the exact equality of source inverse-image scheme opens.
The proof combines the earlier actual existence with
the original q-surjectivity-derived uniqueness. -/
theorem complexFibreOriginalSymmetricQuotient_targetOpen_existsUnique
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
    (V : Y.Opens) :
    ∃! W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
        f ⁻¹ᵁ V := by
  obtain ⟨W,hW⟩ :=
    complexFibreOriginalGlobalSymmetricQuotient_targetOpen_descends
      C σ hSmooth f hf V
  refine ⟨W,hW,?_⟩
  intro W' hW'
  apply complexFibreOriginalSymmetricQuotient_preimageOpen_injective
    C σ
  exact hW'.trans hW.symm

/-- When target affine opens V,V' descend to the actual W,W',
their INTERSECTION descends to the literal intersection W∩W'.
This is an equality on all source SCHEME points and follows
from the real inverse-image identities, not any synthetic
finite-group quotient topology. -/
theorem complexFibreOriginalSymmetricQuotient_targetOpen_inf
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (V V' : Y.Opens)
    (W W' : (complexFibreOriginalSymmetricGluedScheme C σ).Opens)
    (hV : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
      f ⁻¹ᵁ V)
    (hV' : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W' =
      f ⁻¹ᵁ V') :
    (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ (W ⊓ W') =
      f ⁻¹ᵁ (V ⊓ V') := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  apply TopologicalSpace.Opens.ext
  intro x
  have hx := congrArg
    (fun O : (complexFibreOriginalOrderedPairBase C σ).Opens => x ∈ O)
    hV
  have hx' := congrArg
    (fun O : (complexFibreOriginalOrderedPairBase C σ).Opens => x ∈ O)
    hV'
  change q x ∈ W ↔ f x ∈ V at hx
  change q x ∈ W' ↔ f x ∈ V' at hx'
  change (q x ∈ W ∧ q x ∈ W') ↔
    (f x ∈ V ∧ f x ∈ V')
  exact and_congr hx hx'

/-- The unique original descended-open assignment is ORDER PRESERVING,
so a nested affine target cover is represented by genuine nested
opens of the same quotient Q (rather than independently selected
incompatible chart domains). -/
theorem complexFibreOriginalSymmetricQuotient_targetOpen_mono
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    {V V' : Y.Opens} (hVV' : V ≤ V')
    (W W' : (complexFibreOriginalSymmetricGluedScheme C σ).Opens)
    (hV : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
      f ⁻¹ᵁ V)
    (hV' : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W' =
      f ⁻¹ᵁ V') :
    W ≤ W' := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  intro y hy
  obtain ⟨x,hx⟩ :=
    (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ) y
  have hxW : x ∈ f ⁻¹ᵁ V := by
    rw [← hV]
    change q x ∈ W
    rw [hx]
    exact hy
  have hxV : f x ∈ V := hxW
  have hxV' : f x ∈ V' := hVV' hxV
  have hxW' : x ∈ q ⁻¹ᵁ W' := by
    rw [hV']
    exact hxV'
  change q x ∈ W' at hxW'
  simpa only [hx] using hxW'

end ArithCoh.Archimedean
