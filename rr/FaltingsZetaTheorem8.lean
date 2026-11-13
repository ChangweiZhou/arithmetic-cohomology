import FaltingsZetaSetupQuotient
import FaltingsZetaTheorem8Assembly

/-! # M21c–M21d, row Z13: Theorem 8 on the actual surface

Faltings 1984, §8, p.422 [p✓]:

> THEOREM 8. The sum `ζ(L, d, s)` converges absolutely for
> `Re(s) > s₀ = (1/r) sup{dim_K Γ(X ⊗_B K, O(D)) | deg D = d}` and the limit
> `lim (s − s₀) ζ(L, d, s)` exists and is positive.

Everything in the conclusion is an actual object:
* `ζ(L, d, s)` is `faltingsZeta` (rr/FaltingsZetaSetupQuotient.lean, row Z02): the sum over the
  effective finite divisors of degree `d` modulo the (−2)-curves of `exp(−s⟨L, D⟩)`, with the actual
  pairing (A04, `ArakelovPairingSpec.actual`);
* `dim_K Γ(X ⊗_B K, O(D))` is `faltingsZetaH0 D = dim_K (K ⊗_{O_K} H⁰(X, O(D)))`
  (`originalHRRank` of the actual sheaf `RR.divisorSheaf`, by flat base change this is `h⁰` of the
  generic fibre);
* `s₀` is `faltingsZetaAbscissa L d = sup{h⁰(D) | deg D = d} / r`, `r = deg L_K`.

## Inputs (all named; none mentions `ζ`, its abscissa as a free variable, or its limit)

The data of the class decomposition is `FaltingsZetaClassData L d`: a type `Cl` of classes
(the degree-zero group modulo rational equivalence, fibres at infinity and (−2)-curves, p.420),
a representative finite divisor `D_c` for each class, for each class the local logarithms
`localLog_c f v` (`∫_{X_v} log‖f‖_v dμ_v`, p.420) on nonzero elements of the actual `H⁰` lattice
`FaltingsZetaH0Lattice D_c = H⁰(X, O(D_c))`, and an equivalence between the index set of
`ζ(L, d, ·)` and `Σ_c (nonzero sections of H⁰(X, O(D_c))) / O_K^×`. The data never occurs in a
conclusion. The Props on it are:
* `FaltingsZetaClassData.IsDecomposition` (rows **Z03, Z04, Z05**, p.420): the representatives have
  degree `d` and `h⁰ > 0`; the height formula `⟨L, D⟩ = ⟨L, D_c⟩ + r·Σ_v ε_v localLog_c(f, v)`; and the
  supremum of `h⁰` over degree `d` is attained by a representative. Z03 (finite generation of the
  class group, Mordell–Weil) is what makes `Cl` the paper's class group; the theorem itself does
  not need finiteness of `Cl`, only the summable envelope below.
* `FaltingsZetaH0FundamentalRegion` for every class (row **Z07**, the named geometric input of
  rr/FaltingsZetaFixedClassLatticeCount.lean, `FaltingsZetaUnitFundamentalRegion`): a fundamental
  region for the unit action on `Π_{v∈S∞} H⁰ ⊗ K_v` with the boundary-layer bound.
* `FaltingsZetaClassData.UniformEnvelope` (row **Z10**, p.421–422): a summable `env : Cl → ℝ` with
  `(s − s₀)·exp(−s⟨L, D_c⟩)·Z_c(s) ≤ env c` for `s₀ < s < s₀ + δ`. In the paper this is the Gaussian
  bound from Z11–Z12 (Hodge index, Mordell–Weil); the `[src]` reduction from shell counts is
  `global_positive_divisor_pole_of_uniform_section_packing`.

`FaltingsZetaTheorem8Inputs L d` bundles these as one `∃`.

## Main statements

* `faltingsZeta_theorem8_real`: the real-axis Theorem 8, `FaltingsZetaTheorem8Conclusion L d`:
  `Σ exp(−s⟨L, D⟩)` converges for real `s > s₀`, and `(s − s₀)·ζ_ℝ(L, d, s)` has a positive limit
  as `s → s₀⁺`.
* `faltingsZeta_theorem8`: the printed form: absolute convergence of `faltingsZeta L d s` for all
  complex `s` with `Re s > s₀`, and `(s − s₀)·faltingsZeta L d s → ρ > 0` as real `s → s₀⁺`.
* `FaltingsZetaTheorem8Conclusion.pole_lower`: the lower bound `ρ/2 ≤ (s − s₀) ζ_ℝ(s)` on some
  `(s₀, s₀ + δ)`, the form consumed by the density theorems (`hPole` of the `[src]` files).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology

namespace ArithCoh.Faltings.Zeta

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

section Integral
variable [IsIntegral C.X]
variable
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-! ### `h⁰` of divisors and the abscissa -/

/-- The actual `H⁰(X, O(D))` of a finite divisor, an `O_K`-module (the lattice of p.420). -/
abbrev FaltingsZetaH0Lattice (d : RR.Prime C →₀ ℤ) : Type :=
  HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)) 0

/-- `dim_K Γ(X ⊗_B K, O(D)) = dim_K (K ⊗ H⁰(X, O(D)))` for a finite divisor `D`. -/
def faltingsZetaH0 (d : RR.Prime C →₀ ℤ) : ℕ :=
  originalHRRank C (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)) 0

/-- The values `h⁰(D)` over the finite divisors of degree `n`. -/
def faltingsZetaH0Values (n : ℕ) : Set ℕ :=
  {k | ∃ d : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim d = n ∧
    faltingsZetaH0 C hregular hdim d = k}

/-- `sup{h⁰(D) | deg D = n}` (as a natural number; `0` if the set is unbounded or empty). -/
def faltingsZetaH0Max (n : ℕ) : ℕ :=
  sSup (faltingsZetaH0Values C hregular hdim n)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsZetaTheorem8Topology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)

/-- **The abscissa `s₀ = (1/r) sup{h⁰(D) | deg D = n}`** of Theorem 8, `r = deg L_K`. -/
def faltingsZetaAbscissa (n : ℕ) : ℝ :=
  (faltingsZetaH0Max C hregular hdim n : ℝ) / faltingsZetaDegree C hregular hdim L.1

/-- The weight `x ↦ ⟨L, x⟩` on the index set of `ζ(L, n, ·)`. -/
def faltingsZetaWeight (n : ℕ) :
    faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n → ℝ :=
  fun x => faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1

/-- The real-axis `ζ_ℝ(L, n, s) = Σ exp(−s⟨L, D⟩)` (the `[src]` series
`arithmeticDivisorWeightedSeries`). -/
def faltingsZetaReal (n : ℕ) (s : ℝ) : ℝ :=
  arithmeticDivisorWeightedSeries (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n) s

/-! ### The class data and the named inputs -/

/-- **The class decomposition data** for degree `n` (p.420). Data only; the Props are
`IsDecomposition`, `FaltingsZetaH0FundamentalRegion` and `UniformEnvelope`. -/
structure FaltingsZetaClassData (n : ℕ) : Type 1 where
  /-- The classes. -/
  Cl : Type
  /-- A representative finite divisor `D_c = D₀ + E` of each class. -/
  rep : Cl → (RR.Prime C →₀ ℤ)
  /-- `localLog c f v = ∫_{X_v} log‖f‖_v dμ_v` (p.420). -/
  localLog : ∀ c, {f : FaltingsZetaH0Lattice C hregular hdim (rep c) // f ≠ 0} →
    InfinitePlace K → ℝ
  /-- Divisors in class `c` ↔ nonzero sections of `H⁰(X, O(D_c))` modulo `O_K^×` (p.420). -/
  equiv : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n ≃
    Σ c, arithmeticSectionUnitOrbits (K := K) (M := FaltingsZetaH0Lattice C hregular hdim (rep c))

namespace FaltingsZetaClassData

variable {C hregular hdim hSmooth P A hConnected L} {n : ℕ}

/-- **Rows Z03–Z05 (p.420).** The representatives have degree `n` and `h⁰ > 0`; the height formula
`⟨L, D⟩ = ⟨L, D_c⟩ + r·Σ_v ε_v ∫ log‖f‖_v dμ_v`; the supremum of `h⁰` in degree `n` is attained by a
representative. -/
structure IsDecomposition (Q : FaltingsZetaClassData C hregular hdim hSmooth P A hConnected L n) :
    Prop where
  rep_degree : ∀ c, faltingsZetaDegree C hregular hdim (Q.rep c) = n
  h0_pos : ∀ c, 0 < faltingsZetaH0 C hregular hdim (Q.rep c)
  height : ∀ c q, faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L
      (Q.equiv.symm ⟨c, q⟩).1 =
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L (Q.rep c) +
      faltingsZetaDegree C hregular hdim L.1 * faltingsZetaOrbitHeight (Q.localLog c) q
  sup_attained : ∃ c, IsGreatest (faltingsZetaH0Values C hregular hdim n)
    (faltingsZetaH0 C hregular hdim (Q.rep c))

/-- **Row Z10 (p.421–422)**: the uniform summable envelope of the class terms near `s₀`. -/
def UniformEnvelope (Q : FaltingsZetaClassData C hregular hdim hSmooth P A hConnected L n) :
    Prop :=
  ∃ env : Q.Cl → ℝ, Summable env ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ c s, faltingsZetaAbscissa C hregular hdim L n < s →
      s < faltingsZetaAbscissa C hregular hdim L n + δ →
      (s - faltingsZetaAbscissa C hregular hdim L n) *
          (Real.exp (-s * faltingsZetaHeight C hregular hdim hSmooth P A hConnected L (Q.rep c)) *
            ∑' q, Real.exp (-(s * faltingsZetaDegree C hregular hdim L.1) *
              faltingsZetaOrbitHeight (Q.localLog c) q)) ≤ env c

end FaltingsZetaClassData

/-- **Row Z07, the named geometric input** for one class: a fundamental region
(`FaltingsZetaUnitFundamentalRegion`) for the unit orbits of nonzero sections of an
`O_K`-module `M`, in a real space of dimension `n·[K:ℚ]` (`Π_{v∈S∞} M ⊗ K_v`). -/
def FaltingsZetaH0FundamentalRegion {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    (localLog : {f : M // f ≠ 0} → InfinitePlace K → ℝ) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (μ : MeasureTheory.Measure E)
    (_ : μ.IsAddHaarMeasure) (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ E) (S : Set E)
    (w : ℕ), 0 < w ∧ Module.finrank ℝ E = n * Module.finrank ℚ K ∧
      FaltingsZetaUnitFundamentalRegion μ b
        (fun q => Real.exp (faltingsZetaOrbitHeight localLog q)) S (Module.finrank ℚ K) w

/-- **All inputs of Theorem 8 in degree `n`** (rows Z03–Z05, Z07, Z10). -/
def FaltingsZetaTheorem8Inputs (n : ℕ) : Prop :=
  ∃ Q : FaltingsZetaClassData C hregular hdim hSmooth P A hConnected L n,
    Q.IsDecomposition ∧
    (∀ c, FaltingsZetaH0FundamentalRegion (Q.localLog c)
      (faltingsZetaH0 C hregular hdim (Q.rep c))) ∧
    Q.UniformEnvelope

/-- **The conclusion of Theorem 8 on the real axis** in degree `n`. -/
def FaltingsZetaTheorem8Conclusion (n : ℕ) : Prop :=
  (∀ s : ℝ, faltingsZetaAbscissa C hregular hdim L n < s →
    Summable (fun x => Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x))) ∧
  ∃ ρ : ℝ, 0 < ρ ∧
    Tendsto (fun s : ℝ => (s - faltingsZetaAbscissa C hregular hdim L n) *
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L n s)
      (𝓝[>] (faltingsZetaAbscissa C hregular hdim L n)) (𝓝 ρ)

/-! ### Theorem 8 -/

/-- The weights of `ζ(L, n, ·)` are `≥ 0` (d10 `pos`). -/
theorem faltingsZetaWeight_nonneg (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (n : ℕ) (x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n) :
    0 ≤ faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x :=
  faltingsZetaClassHeight_nonneg C hregular hdim hSmooth P A hConnected L h x.1 x.2.1

/-- **Theorem 8, real-axis form** (p.422), from the named inputs. -/
theorem faltingsZeta_theorem8_real
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (n : ℕ)
    (hI : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L n) :
    FaltingsZetaTheorem8Conclusion C hregular hdim hSmooth P A hConnected L n := by
  obtain ⟨Q, hQ, hR, env, henv, δ, hδ, hbound⟩ := hI
  have hr : 0 < faltingsZetaDegree C hregular hdim L.1 := h.deg_pos
  obtain ⟨c₀, hc₀⟩ := hQ.sup_attained
  set N : ℕ := faltingsZetaH0 C hregular hdim (Q.rep c₀) with hNdef
  have hmax : faltingsZetaH0Max C hregular hdim n = N := hc₀.csSup_eq
  have hs₀ : faltingsZetaAbscissa C hregular hdim L n =
      (N : ℝ) / faltingsZetaDegree C hregular hdim L.1 := by
    rw [faltingsZetaAbscissa, hmax]
  have hnN : ∀ c, faltingsZetaH0 C hregular hdim (Q.rep c) ≤ N := fun c =>
    hc₀.2 ⟨Q.rep c, hQ.rep_degree c, rfl⟩
  have hpole : ∀ c, FaltingsZetaFixedClassPole (faltingsZetaOrbitHeight (Q.localLog c))
      (faltingsZetaDegree C hregular hdim L.1) (faltingsZetaH0 C hregular hdim (Q.rep c)) := by
    intro c
    obtain ⟨E, i1, i2, i3, i4, i5, μ, i6, ι, i7, b, S, w, hw, hdimE, hreg⟩ := hR c
    exact faltingsZetaFixedClassPole_of_fundamentalRegion μ b (Q.localLog c) hreg hw
      (hQ.h0_pos c) hdimE hr
  have key := faltingsZeta_sigma_pole_of_classwise Q.equiv
    (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n)
    (faltingsZetaWeight_nonneg C hregular hdim hSmooth P A hConnected L h n)
    (fun c => faltingsZetaHeight C hregular hdim hSmooth P A hConnected L (Q.rep c))
    (fun c => faltingsZetaOrbitHeight (Q.localLog c)) hr
    (fun c q => hQ.height c q)
    (fun c => faltingsZetaH0 C hregular hdim (Q.rep c)) N hQ.h0_pos hnN ⟨c₀, rfl⟩ hpole
    env henv δ hδ (fun c s hs hsδ => by
      rw [← hs₀] at hs hsδ ⊢
      exact hbound c s hs hsδ)
  rw [← hs₀] at key
  exact key

/-- **Theorem 8** (p.422), printed form: `ζ(L, n, s)` converges absolutely for `Re s > s₀`, and
`(s − s₀)·ζ(L, n, s)` tends to a positive real number as `s → s₀⁺` along the real axis. -/
theorem faltingsZeta_theorem8
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (n : ℕ)
    (hI : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L n) :
    (∀ s : ℂ, faltingsZetaAbscissa C hregular hdim L n < s.re →
      Summable (fun x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n =>
        ‖Complex.exp (-s *
          (faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1 : ℂ))‖)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun s : ℝ => ((s : ℂ) - (faltingsZetaAbscissa C hregular hdim L n : ℂ)) *
          faltingsZeta C hregular hdim hSmooth P A hConnected L n (s : ℂ))
        (𝓝[>] (faltingsZetaAbscissa C hregular hdim L n)) (𝓝 (ρ : ℂ)) := by
  obtain ⟨hsum, ρ, hρ, hlim⟩ := faltingsZeta_theorem8_real C hregular hdim hSmooth P A hConnected L h n hI
  refine ⟨fun s hs => ?_, ρ, hρ, ?_⟩
  · refine (hsum s.re hs).congr (fun x => ?_)
    rw [faltingsZeta_term_norm]
    rfl
  · have hc := (Complex.continuous_ofReal.tendsto ρ).comp hlim
    refine hc.congr (fun s => ?_)
    simp only [Function.comp_apply, faltingsZetaReal, arithmeticDivisorWeightedSeries,
      faltingsZeta, faltingsZetaWeight]
    push_cast
    rfl

/-- **The pole lower bound** consumed by the density theorems: from the conclusion of Theorem 8,
`ρ/2 ≤ (s − s₀)·ζ_ℝ(s)` on some interval `(s₀, s₀ + δ)`. -/
theorem FaltingsZetaTheorem8Conclusion.pole_lower {n : ℕ}
    (h8 : FaltingsZetaTheorem8Conclusion C hregular hdim hSmooth P A hConnected L n) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ s, faltingsZetaAbscissa C hregular hdim L n < s →
      s < faltingsZetaAbscissa C hregular hdim L n + δ →
      ρ ≤ (s - faltingsZetaAbscissa C hregular hdim L n) *
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L n s := by
  obtain ⟨-, ρ, hρ, hlim⟩ := h8
  have hev : ∀ᶠ s in 𝓝[>] (faltingsZetaAbscissa C hregular hdim L n),
      ρ / 2 < (s - faltingsZetaAbscissa C hregular hdim L n) *
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L n s :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨ρ / 2, δ, by linarith, hδ, fun s hs hsδ => (hball ⟨?_, hs⟩).le⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
  linarith

end Integral

end ArithCoh.Faltings.Zeta
