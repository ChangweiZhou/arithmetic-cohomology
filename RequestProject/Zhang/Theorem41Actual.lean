import RequestProject.Zhang.DivisorSheafAdditivity
import RequestProject.Zhang.Theorem41
import RequestProject.Zhang.StacksInputs
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.DRR.Divisor.ClosedUnitEpi

/-!
# Zhang's Theorem 4.1 and restriction to horizontal divisors, on the actual surface

For a prime divisor `P` of the arithmetic surface (in Zhang's application a
horizontal one) with closed immersion `ι_P : P̄ ⟶ X` (`RR.primeImmersion`), and a
line bundle `N = O(E)`, the restriction `N → ι_* ι^* N` is an epimorphism
(`closedImmersion_unit_epi`). Its kernel is `twistDown ι N` (CUBE-H4), and by
`twistDownIdealTensorIso` together with the additivity of divisor sheaves
(DivisorSheafAdditivity.lean) we get

* **`restriction_kernel_iso`**: `ker(O(E) → ι_* ι^* O(E)) ≅ O(E − P)`.

This is the restriction sequence `0 → O(E − P) → O(E) → O(E)|_P → 0` on the
branch's divisor sheaves. With `E = nA + M` and Serre vanishing
(`StacksSerreVanishingDivisor`, for a numerically positive `A`):

* **`zhang_theorem_4_1_actual`**: the order `h_n` of the image of
  `δ : H⁰(P, (L^n ⊗ M)|_P) → H¹(X, L^n ⊗ M(−P))` is `1` for `n ≫ 0`, and
  `n ↦ h_n` is subexponential.

The hypothesis `hvan` of `zhang_theorem_4_1_of_eventual_vanishing` is thereby
discharged, modulo the Stacks Serre-vanishing input. For `h_n` with small `n`
the convention `Nat.card = 0` for an infinite image is used; Zhang only uses
`h_n` for `n ≫ 0`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits Filter

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
  ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The restriction `O(E) → ι_* ι^* O(E)` to the closure of the prime `P`. -/
abbrev primeRestriction (P : RR.Prime C) (E : RR.Divisor C) :
    RR.divisorSheaf C hregular hdim E ⟶
      (Scheme.Modules.pushforward (RR.primeImmersion C P)).obj
        ((Scheme.Modules.pullback (RR.primeImmersion C P)).obj (RR.divisorSheaf C hregular hdim E)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (RR.primeImmersion C P)).unit.app _

instance primeRestriction_epi (P : RR.Prime C) (E : RR.Divisor C) :
    Epi (primeRestriction C hregular hdim P E) := by
  haveI := RR.primeImmersion_isClosedImmersion C P
  exact closedImmersion_unit_epi _ _ (RR.divisorSheaf_locallyRankOne C hregular hdim E)

/-- **The kernel of the restriction to `P̄` is `O(E − P)`.** -/
theorem restriction_kernel_iso (P : RR.Prime C) (E : RR.Divisor C) :
    Nonempty (kernel (primeRestriction C hregular hdim P E) ≅
      RR.divisorSheaf C hregular hdim (E - finitePrime (RR.Prime C) (InfinitePlace K) P)) := by
  obtain ⟨e⟩ := divisorSheaf_sub_prime_iso C hregular hdim E P
  have f := twistDownIdealTensorIso (RR.primeImmersion C P) (RR.divisorSheaf C hregular hdim E)
    (RR.divisorSheaf_locallyRankOne C hregular hdim E)
  exact ⟨f.symm ≪≫ ArithCoh.Mumford.SheafTensorSymmetry.sheafTensorCommIso _ _ ≪≫ e.symm⟩

/-- **Zhang, Theorem 4.1, on the actual surface.** Let `A` be numerically
positive, `M` any divisor and `P` a prime divisor. For the restriction maps
`O(nA + M) → O(nA + M)|_P`, the order `h_n` of the image of the connecting map
`H⁰(P, ·) → H¹(X, O(nA + M − P))` is `1` for `n ≫ 0`, and `n ↦ h_n` is
subexponential. Input: `StacksSerreVanishingDivisor`. -/
theorem zhang_theorem_4_1_actual (hSerre : StacksSerreVanishingDivisor C hregular hdim)
    (A M : RR.Divisor C) (hA : NumericallyPositiveDivisor C hregular hdim A) (P : RR.Prime C) :
    (∀ᶠ n : ℕ in atTop, connectingImageOrder (baseHom C.f)
        (primeRestriction C hregular hdim P (n • A + M)) = 1) ∧
      Subexponential (fun n : ℕ => (connectingImageOrder (baseHom C.f)
        (primeRestriction C hregular hdim P (n • A + M)) : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := hSerre A (M - finitePrime (RR.Prime C) (InfinitePlace K) P) hA
  have hev : ∀ᶠ n : ℕ in atTop, connectingImageOrder (baseHom C.f)
      (primeRestriction C hregular hdim P (n • A + M)) = 1 := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    apply connectingImageOrder_eq_one
    obtain ⟨e⟩ := restriction_kernel_iso C hregular hdim P (n • A + M)
    have hv := hn₀ n hn 1 one_pos
    have heq : n • A + M - finitePrime (RR.Prime C) (InfinitePlace K) P =
        n • A + (M - finitePrime (RR.Prime C) (InfinitePlace K) P) := by abel
    rw [← heq] at hv
    exact HR_subsingleton_of_iso (baseHom C.f) e 1 hv
  refine ⟨hev, subexponential_of_eventually_le_one _ (fun n => Nat.cast_nonneg _) ?_⟩
  filter_upwards [hev] with n hn
  rw [hn]; norm_num

end ArithCoh.Zhang
