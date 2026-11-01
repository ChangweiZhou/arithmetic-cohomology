import RequestProject.Archimedean.ComplexFibreOriginalNonaffineRestrictedQuotient
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSwap
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Original nonaffine target restriction inherits the EXACT swap orbit quotient

Given an actual original invariant scheme map f:B→Y with
arbitrary nonaffine target Y, every target affine open V
has an original source open O=f⁻¹V and a real quotient
open W⊆Q with q⁻¹W=O (iteration 92).

Here the ORIGINAL scheme involution τ_B preserves O.
We construct its real restricted SCHEME automorphism
τ_O:O.toScheme→O.toScheme by the true open immersion
universal property, not just by restricting a point map.
We prove τ_O²=id on the entire original sheaf.

The original restricted finite quotient q_W:O→W is
swap-invariant as an equality of SCHEME morphisms.
Its fibres on all original scheme points are exactly the
orbits of τ_O, using the global original prime-spectrum
orbit theorem and injectivity of the actual O.ι.

This is the precise group-action input for the still
missing invariant structure-sheaf equalizer on W and
its local scheme-morphism universal property.
Topological quotient/orbit classification alone is
NOT substituted for that regular-section descent.

Source candidate U; no Lean/Lake/kernel receipt.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {Y : Scheme}
  (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
  (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
  (V : Y.affineOpens)

private theorem originalTargetAffine_preimage_swap :
    complexFibreOriginalOrderedPairSwap C σ ⁻¹ᵁ
      (f ⁻¹ᵁ V.1) = f ⁻¹ᵁ V.1 := by
  apply TopologicalSpace.Opens.ext
  intro b
  have hb := congrArg
    (fun g : complexFibreOriginalOrderedPairBase C σ ⟶ Y => g b) hf
  change f (complexFibreOriginalOrderedPairSwap C σ b) ∈ V.1 ↔
    f b ∈ V.1
  have heq : f (complexFibreOriginalOrderedPairSwap C σ b) = f b := by
    simpa only [Scheme.Hom.comp_apply] using hb
  rw [heq]

/-- The true original transposition RESTRICTED to f⁻¹(V),
preserving its entire scheme, not only its point set. -/
noncomputable def complexFibreOriginalNonaffineTargetAffine_swap :
    (f ⁻¹ᵁ V.1).toScheme ⟶ (f ⁻¹ᵁ V.1).toScheme :=
  originalSchemePullbackOpenMap
    (complexFibreOriginalOrderedPairSwap C σ)
    (f ⁻¹ᵁ V.1) (f ⁻¹ᵁ V.1)
    (originalTargetAffine_preimage_swap C σ f hf V)

/-- Exact geometric restriction equation on the ACTUAL
original affine-target-preimage open immersion. -/
theorem complexFibreOriginalNonaffineTargetAffine_swap_fac :
    complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V ≫
      (f ⁻¹ᵁ V.1).ι =
    (f ⁻¹ᵁ V.1).ι ≫ complexFibreOriginalOrderedPairSwap C σ :=
  originalSchemePullbackOpenMap_fac _ _ _ _

/-- The restricted original swap is an actual involution
of SCHEMES, including its structure sheaf. -/
theorem complexFibreOriginalNonaffineTargetAffine_swap_involutive :
    complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V ≫
      complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V =
    𝟙 ((f ⁻¹ᵁ V.1).toScheme) := by
  let τ := complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V
  let j := (f ⁻¹ᵁ V.1).ι
  letI : IsOpenImmersion j := inferInstance
  apply (cancel_mono j).1
  calc
    (τ ≫ τ) ≫ j = τ ≫ (τ ≫ j) := by rw [Category.assoc]
    _ = τ ≫ (j ≫ complexFibreOriginalOrderedPairSwap C σ) := by
      rw [complexFibreOriginalNonaffineTargetAffine_swap_fac]
    _ = (τ ≫ j) ≫ complexFibreOriginalOrderedPairSwap C σ := by
      rw [Category.assoc]
    _ = (j ≫ complexFibreOriginalOrderedPairSwap C σ) ≫
        complexFibreOriginalOrderedPairSwap C σ := by
      rw [complexFibreOriginalNonaffineTargetAffine_swap_fac]
    _ = j := by
      rw [Category.assoc, complexFibreOriginalOrderedPairSwap_involutive]
      simp
    _ = (𝟙 _) ≫ j := by simp

/-- Over every genuine target affine V, the REAL restricted
original quotient q_W is invariant under the actual
restricted scheme transposition, with q_W finite and
surjective by the preceding original theorem.

No final nonaffine categorical quotient is assumed. -/
theorem complexFibreOriginalNonaffineTargetAffine_quotient_swap
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ∃ W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      ∃ hW : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
        f ⁻¹ᵁ V.1,
      let qW := originalSchemePullbackOpenMap
        (complexFibreOriginalGlobalSymmetricQuotient C σ)
        W (f ⁻¹ᵁ V.1) hW
      complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V ≫ qW =
        qW := by
  obtain ⟨W, hW⟩ :=
    complexFibreOriginalGlobalSymmetricQuotient_targetOpen_descends
      C σ hSmooth f hf V.1
  refine ⟨W, hW, ?_⟩
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let O := f ⁻¹ᵁ V.1
  let qW := originalSchemePullbackOpenMap q W O hW
  let τ := complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V
  letI : IsOpenImmersion W.ι := inferInstance
  apply (cancel_mono W.ι).1
  calc
    (τ ≫ qW) ≫ W.ι = τ ≫ (qW ≫ W.ι) := by rw [Category.assoc]
    _ = τ ≫ (O.ι ≫ q) := by rw [originalSchemePullbackOpenMap_fac]
    _ = (τ ≫ O.ι) ≫ q := by rw [Category.assoc]
    _ = (O.ι ≫ complexFibreOriginalOrderedPairSwap C σ) ≫ q := by
      rw [complexFibreOriginalNonaffineTargetAffine_swap_fac]
    _ = O.ι ≫ (complexFibreOriginalOrderedPairSwap C σ ≫ q) := by
      rw [Category.assoc]
    _ = O.ι ≫ q := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_swap_invariant]
    _ = qW ≫ W.ι := (originalSchemePullbackOpenMap_fac q W O hW).symm

/-- On every target affine preimage O with descended W,
the TRUE restricted quotient fibres are exactly the
orbits of the same original restricted transposition τ_O.

This uses the prior global prime-orbit theorem, not
surjectivity alone. It is a classification of ALL
scheme points including generic and nonclosed points. -/
theorem complexFibreOriginalNonaffineTargetAffine_fibreOrbit
    (W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens)
    (hW : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
      f ⁻¹ᵁ V.1)
    (x y : (f ⁻¹ᵁ V.1).toScheme)
    (hxy :
      let qW := originalSchemePullbackOpenMap
        (complexFibreOriginalGlobalSymmetricQuotient C σ)
        W (f ⁻¹ᵁ V.1) hW
      qW x = qW y) :
    x = y ∨
      x = complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V y := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let O := f ⁻¹ᵁ V.1
  let qW := originalSchemePullbackOpenMap q W O hW
  let τ := complexFibreOriginalNonaffineTargetAffine_swap C σ f hf V
  letI : IsOpenImmersion O.ι := inferInstance
  have hp (z : O.toScheme) : W.ι (qW z) = q (O.ι z) := by
    have he := congrArg
      (fun g : O.toScheme ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
        g z) (originalSchemePullbackOpenMap_fac q W O hW)
    simpa only [Scheme.Hom.comp_apply] using he
  have h : q (O.ι x) = q (O.ι y) := by
    calc
      q (O.ι x) = W.ι (qW x) := (hp x).symm
      _ = W.ι (qW y) := congrArg W.ι hxy
      _ = q (O.ι y) := hp y
  rcases complexFibreOriginalGlobalSymmetricQuotient_fibreOrbit
      C σ (O.ι x) (O.ι y) h with he | he
  · exact Or.inl (O.ι.isOpenEmbedding.injective he)
  · right
    apply O.ι.isOpenEmbedding.injective
    have hτ := congrArg
      (fun m : O.toScheme ⟶ complexFibreOriginalOrderedPairBase C σ =>
        m y) (complexFibreOriginalNonaffineTargetAffine_swap_fac
          C σ f hf V)
    calc
      O.ι x = complexFibreOriginalOrderedPairSwap C σ (O.ι y) := he
      _ = O.ι (τ y) := by
        simpa only [Scheme.Hom.comp_apply] using hτ.symm

end ArithCoh.Archimedean
