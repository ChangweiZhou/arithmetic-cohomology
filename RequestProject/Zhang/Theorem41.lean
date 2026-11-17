import RequestProject.Zhang.Theorem15
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import RequestProject.DRR.Divisor.InsertionGeometricCore

/-!
# Zhang (1992), Theorem 4.1: the order of the image in `H¹`

Let `D ⊂ X` be a horizontal divisor (finite flat over `𝓞_K`), `L, M` line
bundles, and consider the restriction sequence

  `0 → L^n ⊗ M(−D) → L^n ⊗ M → (L^n ⊗ M)|_D → 0`

(on the branch: `ArithCoh.DRR.Divisor.insertionSequence`, short exact by
`insertionSequence_shortExact`, with the `𝓞_K`-linear long exact sequence
`kernelCohomologyLinearSequence_exact`). Zhang's Theorem 4.1 concerns

  `h_n = #(image of δ : H⁰(D, (L^n ⊗ M)|_D) → H¹(X, L^n ⊗ M(−D)))`,

the obstruction to lifting sections from `D` (the index `m` of
`zhang_theorem_1_5`), and asserts that `h_n` is finite and subexponential.

This module

* defines `connectingImageOrder f` for any epimorphism `f : E ⟶ F` of
  `𝒪_X`-modules: the cardinality of the image of the connecting map
  `H⁰(F) → H¹(ker f)`, and states Zhang's Theorem 4.1 as the `Prop`
  `ZhangTheorem41` (finiteness and `Subexponential`);
* proves `connectingImageOrder_eq_one`: if `H¹(ker f) = 0` then `h = 1`
  (every section of `F` lifts — this is the exactness of the long exact
  sequence, no input);
* proves `subexponential_of_eventually_le_one` and hence
  **`zhang_theorem_4_1_of_eventual_vanishing`**: if `H¹(X, ker f_n) = 0` for
  `n ≫ 0` and every `h_n` is finite, then Theorem 4.1 holds. When `L` is
  numerically positive and `ker f_n ≅ O(nA + M − D)`, the vanishing is
  `StacksSerreVanishingDivisor` (or `h1_vanishing_of_fibrewise_positive`);
  the identification of the insertion kernel with the divisor sheaf
  `O(nA + M − D)` is not on the branch (`InsertionGeometricCore.lean`,
  "CUBE-H"), so it enters as the hypothesis `hvan`.

Zhang's Theorem 4.1 in the merely *relatively semipositive* case (where
`H¹` need not vanish and the bound comes from Lemmas 4.2/4.3 by twisting with
the vertical divisor `V₀` of `zhang_lemma_4_3_actual`) is not formalized.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits Filter Real

namespace ArithCoh.Zhang

open AlgebraicGeometry ArithCoh.Curves ArithCoh.TwistGeneration

variable {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- `h(f) = #(image of δ : H⁰(F) → H¹(ker f))` (as a cardinal in `ℕ`;
`0` if infinite). -/
def connectingImageOrder {E F : X.Modules} (f : E ⟶ F) [Epi f] : ℕ :=
  Nat.card (LinearMap.range (kernelConnectingLinearMap φ f 0))

/-- If `H¹(ker f) = 0`, every section of `F` lifts and `h(f) = 1`. -/
theorem connectingImageOrder_eq_one {E F : X.Modules} (f : E ⟶ F) [Epi f]
    (hvan : Subsingleton (HR φ (kernel f) (0 + 1))) :
    connectingImageOrder φ f = 1 := by
  unfold connectingImageOrder
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨0⟩⟩

/-- A nonnegative sequence which is `≤ 1` for `n ≫ 0` is subexponential. -/
theorem subexponential_of_eventually_le_one (h : ℕ → ℝ) (h0 : ∀ n, 0 ≤ h n)
    (hev : ∀ᶠ n : ℕ in atTop, h n ≤ 1) : Subexponential h := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨1 + ∑ k ∈ Finset.range n₀, h k, fun k => ⟨h0 k, ?_⟩⟩
  have hexp : 1 ≤ exp (ε * k) := one_le_exp (by positivity)
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range n₀, h k := Finset.sum_nonneg fun k _ => h0 k
  have hC : 0 ≤ 1 + ∑ k ∈ Finset.range n₀, h k := by linarith
  refine le_trans ?_ (le_mul_of_one_le_right hC hexp)
  by_cases hk : n₀ ≤ k
  · have := hn₀ k hk; linarith
  · have hmem : k ∈ Finset.range n₀ := Finset.mem_range.mpr (not_le.mp hk)
    have := Finset.single_le_sum (fun j _ => h0 j) hmem
    linarith

/-- **Zhang, Theorem 4.1** (statement): for the restriction maps
`f n : L^n ⊗ M → (L^n ⊗ M)|_D`, every `h_n` is finite (the image is a
finite group) and `n ↦ h_n` is subexponential. -/
def ZhangTheorem41 (f : ∀ n : ℕ, Σ E : X.Modules, Σ F : X.Modules, E ⟶ F)
    [∀ n, Epi (f n).2.2] : Prop :=
  (∀ n, Finite (LinearMap.range (kernelConnectingLinearMap φ (f n).2.2 0))) ∧
    Subexponential (fun n => (connectingImageOrder φ (f n).2.2 : ℝ))

/-- **Zhang, Theorem 4.1, when `H¹(X, L^n ⊗ M(−D))` vanishes for `n ≫ 0`.** -/
theorem zhang_theorem_4_1_of_eventual_vanishing
    (f : ∀ n : ℕ, Σ E : X.Modules, Σ F : X.Modules, E ⟶ F) [∀ n, Epi (f n).2.2]
    (hfin : ∀ n, Finite (LinearMap.range (kernelConnectingLinearMap φ (f n).2.2 0)))
    (hvan : ∀ᶠ n : ℕ in atTop, Subsingleton (HR φ (kernel (f n).2.2) (0 + 1))) :
    ZhangTheorem41 φ f := by
  refine ⟨hfin, subexponential_of_eventually_le_one _ (fun n => Nat.cast_nonneg _) ?_⟩
  filter_upwards [hvan] with n hn
  rw [connectingImageOrder_eq_one φ _ hn]
  norm_num

end ArithCoh.Zhang
