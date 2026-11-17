import RequestProject.Zhang.Theorem15
import RequestProject.Zhang.StacksFibreInputs

/-!
# Zhang (1992), Theorem 1.3 from Theorem 1.5 (arithmetic Nakai–Moishezon)

Zhang's Theorem 1.3: a hermitian line bundle `L̄` on the arithmetic surface
whose underlying `L` is positive on every vertical curve and on the generic
fibre, with positive metric and positive heights of horizontal curves, is
*arithmetically ample*: `L` is ample, `H¹(X, L^{⊗ n} ⊗ M) = 0` for `n ≫ 0`,
and `H⁰(X, L^{⊗ n})` has a `ℤ`-basis of small sections for `n ≫ 0`.

## The ampleness notion

The repository has no `IsAmple` for `Scheme.Modules`. We use the
cohomological characterization of [Stacks, Tag 0B5U] (condition (2):
eventual vanishing of the higher cohomology of all twists), restricted to the
divisor sheaves of the regular surface:

  `CohomologicallyAmpleDivisor D :⇔ ∀ E, ∃ n₀, ∀ n ≥ n₀, ∀ q > 0, Hᵠ(X, O(nD + E)) = 0`.

For `X` proper over the Noetherian ring `𝓞_K` this is equivalent to
ampleness of `O(D)` by 0B5U (`isAmple_of_eventualTwistVanishing`,
`hasEventualTwistCohomologyVanishing_of_isAmple`,
AmpleDegreeCriterion/CohomologicalCriterion.lean), except that only line
bundles `O(E)` are tested here, not all coherent sheaves; this is a genuine
definition, not an assumption.

## What is proved

* `cohomologicallyAmple_of_numericallyPositive`: positive degree on every
  vertical component and positive generic degree give ampleness (the
  Stacks chain 0B5Y/0D2N/01VK/0B5T, input `StacksSerreVanishingDivisor`);
* `zhang_theorem_1_3`: under the hypotheses of `zhang_theorem_1_5` for the
  section lattices of `L^{⊗ N}`, and numerical positivity, `L̄` is
  arithmetically ample: ample, `H¹(X, L^N ⊗ M) = 0` for `N ≫ 0` (also from
  the fibres, via `h1_vanishing_of_fibrewise_positive`), and small bases.

## Not formalized

Zhang's proof of 1.3 from 1.5 also checks that the hypotheses of 1.5 hold:
finiteness of the normalization `D' → D` of a horizontal divisor, reduction
to `D'_red`, positivity of heights on `D'` (Theorem 2.2 on arithmetic
curves), and removal of base points. Those enter here through the
hypotheses of `zhang_theorem_1_5` (the filtration along `D`, Theorem 2.2 on
`D`, Theorems 3.2 and 4.1); the scheme-theoretic construction of the
section lattices `H⁰(X, L^{⊗ N})` with their sup norms is not on the branch.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Real Module Submodule

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Faltings
  ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction

section Ample

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **Cohomological ampleness** of `O(D)` ([Stacks, Tag 0B5U], condition
(2), tested on line bundles `O(E)`). -/
def CohomologicallyAmpleDivisor (D : RR.Divisor C) : Prop :=
  ∀ E : RR.Divisor C, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ, 0 < q →
    Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + E)) q)

/-- **Ampleness via positive degree on curves.** A numerically positive
divisor is cohomologically ample (Stacks chain of `StacksSerreVanishingDivisor`:
0B5Y on the fibres, 0D2N, 01VK, 0B5T(4)). -/
theorem cohomologicallyAmple_of_numericallyPositive
    (hSerre : StacksSerreVanishingDivisor C hregular hdim) (D : RR.Divisor C)
    (hD : NumericallyPositiveDivisor C hregular hdim D) :
    CohomologicallyAmpleDivisor C hregular hdim D :=
  fun E => hSerre D E hD

end Ample

section Theorem13

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  {V : ℕ → Type*} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, FiniteDimensional ℝ (V N)]
  {E : ℕ → ℕ → Type*} [∀ N k, NormedAddCommGroup (E N k)] [∀ N k, NormedSpace ℝ (E N k)]
  [∀ N k, FiniteDimensional ℝ (E N k)]

/-- **Zhang, Theorem 1.3 (from Theorem 1.5).** Let `L = O(D)` be numerically
positive (positive native degree on every vertical component, positive
generic degree), and let `Γ N N ⊆ V N` be the lattices `H⁰(X, L^{⊗ N})` in
their sup-normed real spans, with the §5 data and inputs of
`zhang_theorem_1_5`. Then `L̄` is arithmetically ample:

1. `O(D)` is ample (cohomologically, Stacks 0B5U);
2. for every `M = O(E)`, `H¹(X, L^{⊗ n} ⊗ M) = 0` for `n ≫ 0` — obtained
   from the fibres exactly as in Zhang (`h1_vanishing_of_fibrewise_positive`:
   fibrewise Serre vanishing, finiteness, top-degree base change, Nakayama);
3. for `N ≫ 0`, `H⁰(X, L^{⊗ N})` has a `ℤ`-basis of sections of sup norm `< 1`.

Stacks inputs: `StacksSerreVanishingDivisor`, `StacksProperCohomologyFinite`,
`StacksTopDegreeBaseChange`, `StacksSerreVanishingFibres`. -/
theorem zhang_theorem_1_3
    (hSerre : StacksSerreVanishingDivisor C hregular hdim)
    (hFin : StacksProperCohomologyFinite C hregular hdim)
    (hBC : StacksTopDegreeBaseChange C hregular hdim)
    (hSerreFib : StacksSerreVanishingFibres C hregular hdim)
    (D : RR.Divisor C) (hD : NumericallyPositiveDivisor C hregular hdim D)
    -- the section lattices and the §5 data (Theorem 1.5)
    (Γ : ∀ N, ℕ → Submodule ℤ (V N)) (hmono : ∀ N, Monotone (Γ N)) (h0 : ∀ N, Γ N 0 = ⊥)
    (φ : ∀ N k, (V N ⧸ span ℝ (Γ N k : Set (V N))) →ₗ[ℝ] E N k)
    (hφ : ∀ N k, Function.Injective (φ N k))
    (ρ : ℕ → ℕ → ℝ) (hρ0 : ∀ N k, 0 ≤ ρ N k) (hnorm : ∀ N k y, ‖y‖ ≤ ρ N k * ‖φ N k y‖)
    (Δ : ∀ N k, Submodule ℤ (E N k)) (m : ℕ → ℕ → ℕ) (hm0 : ∀ N k, 0 < m N k)
    (hGΔ : ∀ N k, ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
      ((φ N k).restrictScalars ℤ) ≤ Δ N k)
    (hsmul : ∀ N k, ∀ x ∈ Δ N k, m N k • x ∈
      ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
        ((φ N k).restrictScalars ℤ))
    (σ : ℕ → ℕ → ℝ) (ρD : ℕ → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hσ : ∀ k N, k < N → 0 ≤ σ k N ∧ σ k N ≤ exp (((k : ℝ) - N) * c₁ + c₂))
    (hρ : ∀ N k, k < N → ρ N k ≤ σ k N * ρD k)
    (hρD : Subexponential ρD)
    (h : ℕ → ℝ) (hm : ∀ N k, k < N → (m N k : ℝ) ≤ h k)
    (hh : Subexponential h)
    (lD : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hΔ : ∀ N k, k < N → lam (Δ N k) ≤ lD k)
    (hlD : ∃ C, ∀ k, 0 ≤ lD k ∧ lD k ≤ C * exp (-c * k))
    (r : ℕ → ℝ) (a b : ℝ) (hr : ∀ k, 0 ≤ r k) (hrk : ∀ N k, k < N → gradedRank (Γ N) k ≤ r k)
    (hrank : ∀ N, ∑ k ∈ Finset.range N, r k ≤ a * N + b)
    [∀ N, Module.Free ℤ (Γ N N)] [∀ N, Module.Finite ℤ (Γ N N)]
    (hfull : ∀ N, finrank ℤ (Γ N N) = finrank ℝ (span ℝ (Γ N N : Set (V N))))
    (a' b' : ℝ) (hrankN : ∀ N, (finrank ℤ (Γ N N) : ℝ) ≤ a' * N + b') :
    CohomologicallyAmpleDivisor C hregular hdim D ∧
      (∀ M : RR.Divisor C, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + M)) 1)) ∧
      ∀ᶠ N : ℕ in atTop, ∃ e : Module.Basis (Fin (finrank ℤ (Γ N N))) ℤ (Γ N N),
        ∀ i, ‖(e i : V N)‖ < 1 :=
  ⟨cohomologicallyAmple_of_numericallyPositive C hregular hdim hSerre D hD,
    fun M => h1_vanishing_of_fibrewise_positive C hregular hdim hFin hBC hSerreFib D M hD.1,
    zhang_theorem_1_5 Γ hmono h0 φ hφ ρ hρ0 hnorm Δ m hm0 hGΔ hsmul σ ρD c₁ c₂ hc₁ hσ hρ hρD
      h hm hh lD c hc hΔ hlD r a b hr hrk hrank hfull a' b' hrankN⟩

end Theorem13

end ArithCoh.Zhang
