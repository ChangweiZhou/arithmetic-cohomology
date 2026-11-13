import FaltingsZetaTheorem8
import RequestProject.Faltings.Calculus.DivisorZetaReducibleConvolution
import RequestProject.Faltings.Calculus.DivisorZetaCoverDensity
import RequestProject.Faltings.Calculus.DivisorZetaCoverPushforward

/-! # M21e, rows Z14–Z15: Dirichlet densities and the Corollary to Theorem 8

Faltings 1984, §8, pp. 422–423 [p✓]:

> COROLLARY. Suppose that there exist divisors of degree `d`. If `d ≥ 2g`, the divisors `D` of
> degree `d` which are the sum of two divisors of positive degree have density zero.
>
> Proof. The corresponding sum can be majorized by `Σ_{j=1}^{d−1} ζ(L, j, s) ζ(L, d − j, s)`,
> and this converges for `Re(s) > (1/r)(d − g)`, while `ζ(L, d, s)` has its pole at
> `(1/r)(d + 1 − g)`.

## Row Z14 (the majorant), proved on the actual surface

* `faltingsZetaClassDegree_nat`: the generic degree of an effective class is a natural number
  (horizontal primes have degree the rank `[K(p) : K]` of their unit `H⁰`, vertical primes `0`).
* `faltingsZeta_reducible_le_convolution`: for real `s` at which every `ζ_ℝ(L, j, s)`, `1 ≤ j < d`,
  converges, the reducible sub-series satisfies
  `0 ≤ Σ_{D reducible} exp(−s⟨L, D⟩) ≤ Σ_{j=1}^{d−1} ζ_ℝ(L, j, s) ζ_ℝ(L, d − j, s)`.
  This instantiates the `[src]` theorem `reducible_tsum_le_degree_convolution` on the actual
  effective monoid modulo (−2)-curves, `faltingsZetaEffectiveMonoid`, with the actual degree and
  the multiplicative weight `exp(−s⟨L, ·⟩)`.

## The `h⁰` facts on `X_K` (named classical inputs, row R08 and Clifford)

`FaltingsZetaGenericCurveFacts` collects three classical facts about the generic fibre, on the
actual `h⁰`/`h¹` (`originalHRRank`):
* `h0_unit`: `h⁰(X_K, O) = 1` (geometric connectedness of `X_K`);
* `serre`: `h¹(O(D)) = 0` when `deg D > 2g − 2` (Serre duality and vanishing; row R08);
* `clifford`: `2 h⁰(D) ≤ deg D + 2` when `0 ≤ deg D ≤ 2g − 2` (Clifford's theorem; absent from the
  tree).
With the built Euler characteristic formula `RR.divisorSheaf_nativeEuler`, these give:
* `faltingsZeta_h0_eq_of_large`: `h⁰(D) = deg D + 1 − g` for `deg D > 2g − 2`;
* `faltingsZetaH0Max_eq_of_large`: `sup h⁰ = d + 1 − g` in degree `d ≥ 2g` when a degree-`d` divisor
  exists, so the abscissa is `(d + 1 − g)/r` (`faltingsZetaAbscissa_eq_basePole`);
* `faltingsZetaH0Max_le_of_proper`: `sup h⁰ ≤ d − g` in every degree `1 ≤ j < d`, `d ≥ 2g`, so
  `s₀(j) < s₀(d)` (`faltingsZetaAbscissa_lt_of_proper`).

## Row Z15 (the Corollary)

`faltingsZeta_corollary`: under d10, the curve facts, the Theorem 8 inputs in degree `d` and, for
each `1 ≤ j < d`, either the Theorem 8 inputs in degree `j` or the absence of effective divisors of
degree `j`: `s₀(d) = (d + 1 − g)/r`, and the reducible divisors of degree `d` have Dirichlet
density zero: `Σ_{reducible}/ζ_ℝ(L, d, s) → 0` as `s → s₀⁺` (in the `ε–η` form of the `[src]`
files).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology ENNReal

namespace ArithCoh.Faltings.Zeta

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

section Integral
variable [IsIntegral C.X]
variable
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-! ### Integrality of the degree -/

/-- Every prime divisor has a natural-number generic degree. -/
theorem faltingsZeta_primeGenericDegree_nat (p : RR.Prime C) :
    ∃ k : ℕ, RR.primeGenericDegree C hregular hdim p = k := by
  by_cases hp : (C.f p.1).asIdeal = ⊥
  · exact ⟨_, RR.primeGenericDegree_eq_unitRank C hregular hdim p hp⟩
  · exact ⟨0, by rw [RR.primeGenericDegree_vertical C hregular hdim p hp, Nat.cast_zero]⟩

/-- An effective finite divisor has a natural-number generic degree. -/
theorem faltingsZetaDegree_nat_of_nonneg (d : RR.Prime C →₀ ℤ) (hd : 0 ≤ d) :
    ∃ k : ℕ, faltingsZetaDegree C hregular hdim d = k := by
  unfold faltingsZetaDegree finiteGenericDegree Finsupp.sum
  refine Finset.sum_induction _ (fun t : ℝ => ∃ k : ℕ, t = k) ?_ ⟨0, by simp⟩ ?_
  · rintro a b ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by push_cast; ring⟩
  · intro p _
    obtain ⟨k, hk⟩ := faltingsZeta_primeGenericDegree_nat C hregular hdim p
    have h0 : 0 ≤ d p := hd p
    have hcast : (((d p).toNat : ℕ) : ℝ) = (d p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    refine ⟨(d p).toNat * k, ?_⟩
    show (d p : ℝ) * RR.primeGenericDegree C hregular hdim p = _
    rw [hk, Nat.cast_mul, hcast]

/-! ### The `h⁰` facts on `X_K` -/

/-- `h¹(X_K, O(D))` of a finite divisor. -/
def faltingsZetaH1 (d : RR.Prime C →₀ ℤ) : ℕ :=
  originalHRRank C (RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)) 1

/-- **Classical facts on the generic fibre** (named inputs): `h⁰(O) = 1`; Serre vanishing
`h¹(O(D)) = 0` for `deg D > 2g − 2` (row R08); Clifford `2h⁰(D) ≤ deg D + 2` for
`0 ≤ deg D ≤ 2g − 2`. -/
-- Note (Deligne session, 2026-10-31): `h0_unit` fails without geometric irreducibility of the
-- generic fibre (ℙ¹ over 𝓞_L, L ≠ K, has rank [L:K]); a discharge must take `hGI`.
structure FaltingsZetaGenericCurveFacts : Prop where
  h0_unit : originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 = 1
  serre : ∀ d : RR.Prime C →₀ ℤ,
    2 * (faltingsZetaGenus C : ℝ) - 2 < faltingsZetaDegree C hregular hdim d →
      faltingsZetaH1 C hregular hdim d = 0
  clifford : ∀ d : RR.Prime C →₀ ℤ, 0 ≤ faltingsZetaDegree C hregular hdim d →
    faltingsZetaDegree C hregular hdim d ≤ 2 * (faltingsZetaGenus C : ℝ) - 2 →
      2 * (faltingsZetaH0 C hregular hdim d : ℝ) ≤ faltingsZetaDegree C hregular hdim d + 2

/-- The built Euler characteristic: `h⁰(D) − h¹(D) = h⁰(O) − g + deg D`. -/
theorem faltingsZeta_euler (d : RR.Prime C →₀ ℤ) :
    (faltingsZetaH0 C hregular hdim d : ℝ) - faltingsZetaH1 C hregular hdim d =
      ((originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 : ℝ) - faltingsZetaGenus C) +
        faltingsZetaDegree C hregular hdim d :=
  RR.divisorSheaf_nativeEuler C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d)

/-- **Riemann–Roch on `X_K` in large degree**: `h⁰(D) = deg D + 1 − g` if `deg D > 2g − 2`. -/
theorem faltingsZeta_h0_eq_of_large (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : RR.Prime C →₀ ℤ)
    (hdeg : 2 * (faltingsZetaGenus C : ℝ) - 2 < faltingsZetaDegree C hregular hdim d) :
    (faltingsZetaH0 C hregular hdim d : ℝ) =
      faltingsZetaDegree C hregular hdim d + 1 - faltingsZetaGenus C := by
  have e := faltingsZeta_euler C hregular hdim d
  rw [hF.serre d hdeg, hF.h0_unit] at e
  push_cast at e
  linarith

/-- In degree `j` with `1 ≤ j < d` and `d ≥ 2g`, every divisor has `h⁰ ≤ d − g`. -/
theorem faltingsZeta_h0_le_of_proper (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d j : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d) (hjd : j < d)
    (e : RR.Prime C →₀ ℤ) (he : faltingsZetaDegree C hregular hdim e = j) :
    faltingsZetaH0 C hregular hdim e ≤ d - faltingsZetaGenus C := by
  have hdR : 2 * (faltingsZetaGenus C : ℝ) ≤ d := by exact_mod_cast hd
  have hjR : (j : ℝ) + 1 ≤ d := by exact_mod_cast hjd
  have hgd : faltingsZetaGenus C ≤ d := by omega
  have hsub : ((d - faltingsZetaGenus C : ℕ) : ℝ) = d - faltingsZetaGenus C := Nat.cast_sub hgd
  have hreal : (faltingsZetaH0 C hregular hdim e : ℝ) ≤ d - faltingsZetaGenus C := by
    by_cases hlarge : 2 * (faltingsZetaGenus C : ℝ) - 2 < faltingsZetaDegree C hregular hdim e
    · rw [faltingsZeta_h0_eq_of_large C hregular hdim hF e hlarge, he]
      linarith
    · push_neg at hlarge
      have hc := hF.clifford e (by rw [he]; positivity) hlarge
      rw [he] at hc hlarge
      linarith
  rw [← hsub] at hreal
  exact_mod_cast hreal

/-- `sup h⁰ ≤ d − g` in degree `1 ≤ j < d`, `d ≥ 2g`. -/
theorem faltingsZetaH0Max_le_of_proper (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d j : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d) (hjd : j < d) :
    faltingsZetaH0Max C hregular hdim j ≤ d - faltingsZetaGenus C := by
  apply csSup_le'
  rintro k ⟨e, he, rfl⟩
  exact faltingsZeta_h0_le_of_proper C hregular hdim hF d j hd hjd e he

/-- `sup h⁰ = d + 1 − g` in degree `d ≥ 2g`, if a divisor of degree `d` exists. -/
theorem faltingsZetaH0Max_eq_of_large (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d) :
    faltingsZetaH0Max C hregular hdim d = d + 1 - faltingsZetaGenus C := by
  have hdR : 2 * (faltingsZetaGenus C : ℝ) ≤ d := by exact_mod_cast hd
  have hgd : faltingsZetaGenus C ≤ d + 1 := by omega
  have hval : ∀ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d →
      faltingsZetaH0 C hregular hdim e = d + 1 - faltingsZetaGenus C := by
    intro e he
    have h := faltingsZeta_h0_eq_of_large C hregular hdim hF e (by rw [he]; linarith)
    rw [he] at h
    have hsub : ((d + 1 - faltingsZetaGenus C : ℕ) : ℝ) = d + 1 - faltingsZetaGenus C := by
      rw [Nat.cast_sub hgd]; push_cast; ring
    rw [← hsub] at h
    exact_mod_cast h
  obtain ⟨e, he⟩ := hex
  have hmem : d + 1 - faltingsZetaGenus C ∈ faltingsZetaH0Values C hregular hdim d :=
    ⟨e, he, hval e he⟩
  apply le_antisymm
  · apply csSup_le'
    rintro k ⟨e', he', rfl⟩
    exact (hval e' he').le
  · exact le_csSup ⟨d + 1 - faltingsZetaGenus C, by
      rintro k ⟨e', he', rfl⟩
      exact (hval e' he').le⟩ hmem

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsZetaCorollaryTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)

/-- The abscissa in degree `d ≥ 2g` is `(d + 1 − g)/r` (`arithmeticDivisorBasePole`). -/
theorem faltingsZetaAbscissa_eq_basePole (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) := by
  rw [faltingsZetaAbscissa, faltingsZetaH0Max_eq_of_large C hregular hdim hF d hd hex,
    arithmeticDivisorBasePole, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `s₀(j) < s₀(d)` for `1 ≤ j < d`, `d ≥ 2g`, when a divisor of degree `d` exists. -/
theorem faltingsZetaAbscissa_lt_of_proper (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d j : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d) (hjd : j < d)
    (hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d) :
    faltingsZetaAbscissa C hregular hdim L j < faltingsZetaAbscissa C hregular hdim L d := by
  have hr : 0 < faltingsZetaDegree C hregular hdim L.1 := h.deg_pos
  unfold faltingsZetaAbscissa
  apply div_lt_div_of_pos_right _ hr
  rw [faltingsZetaH0Max_eq_of_large C hregular hdim hF d hd hex]
  have := faltingsZetaH0Max_le_of_proper C hregular hdim hF d j hd hjd
  have hlt : faltingsZetaH0Max C hregular hdim j < d + 1 - faltingsZetaGenus C := by omega
  exact_mod_cast hlt

/-! ### Row Z14: the convolution majorant on the actual effective monoid -/

/-- The degree of an effective class is a natural number. -/
theorem faltingsZetaClassDegree_nat
    (x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L)
    (hx : x ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L) :
    ∃ k : ℕ, faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L x = k := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact faltingsZetaDegree_nat_of_nonneg C hregular hdim d ((mem_faltingsZetaEffectiveCone C d).mp hd)

/-- `x` is **reducible**: the sum of two effective classes of positive degree (p.422). -/
def FaltingsZetaReducible (x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) :
    Prop :=
  ∃ a ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L,
    ∃ b ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L,
      0 < faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L a ∧
      0 < faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L b ∧ a + b = x

/-- The real-axis sub-series of `ζ(L, n, s)` over the reducible divisors. -/
def faltingsZetaReducibleReal (n : ℕ) (s : ℝ) : ℝ :=
  arithmeticDivisorExceptionalSeries
    (fun x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n =>
      FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1)
    (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n) s

theorem faltingsZetaReal_nonneg (n : ℕ) (s : ℝ) :
    0 ≤ faltingsZetaReal C hregular hdim hSmooth P A hConnected L n s :=
  arithmeticDivisorWeightedSeries_nonneg _ _

/-- Convergence of `ζ_ℝ(L, n, ·)` to the right of its abscissa. -/
def FaltingsZetaConvergence (n : ℕ) : Prop :=
  ∀ s : ℝ, faltingsZetaAbscissa C hregular hdim L n < s →
    Summable (fun x => Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x))

theorem faltingsZetaConvergence_of_inputs
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (n : ℕ)
    (hI : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L n) :
    FaltingsZetaConvergence C hregular hdim hSmooth P A hConnected L n :=
  (faltingsZeta_theorem8_real C hregular hdim hSmooth P A hConnected L h n hI).1

theorem faltingsZetaConvergence_of_isEmpty (n : ℕ)
    (hE : IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n)) :
    FaltingsZetaConvergence C hregular hdim hSmooth P A hConnected L n :=
  fun _ _ => Summable.of_finite

/-- **Row Z14, the majorant** (p.422): at every real `s` at which the series of the proper degrees
converge, `0 ≤ Σ_{reducible, deg n} exp(−s⟨L, D⟩) ≤ Σ_{j=1}^{n−1} ζ_ℝ(L, j, s) ζ_ℝ(L, n − j, s)`. -/
theorem faltingsZeta_reducible_le_convolution (n : ℕ) (s : ℝ)
    (hsum : ∀ j ∈ properDegreeSplits n, Summable (fun x =>
      Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L j x))) :
    0 ≤ faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L n s ∧
    faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L n s ≤
      ∑ j ∈ properDegreeSplits n,
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s *
          faltingsZetaReal C hregular hdim hSmooth P A hConnected L (n - j) s := by
  set M := faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L with hM
  set deg := faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L with hdeg
  set ht := faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L with hht
  let natDeg : M → ℕ := fun x => ⌊deg x.1⌋₊
  have hnat : ∀ x : M, (natDeg x : ℝ) = deg x.1 := by
    intro x
    obtain ⟨k, hk⟩ := faltingsZetaClassDegree_nat C hregular hdim hSmooth P A hConnected L x.1 x.2
    simp only [natDeg]
    rw [hdeg, hk, Nat.floor_natCast]
  have hDegreeAdd : ∀ a b : M, natDeg (a + b) = natDeg a + natDeg b := by
    intro a b
    have h1 : (natDeg (a + b) : ℝ) = natDeg a + natDeg b := by
      rw [hnat, hnat, hnat, AddSubmonoid.coe_add, map_add]
    exact_mod_cast h1
  let w : M → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-s * ht x.1))
  have hWeightMul : ∀ a b : M, w (a + b) = w a * w b := by
    intro a b
    simp only [w, AddSubmonoid.coe_add, map_add]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have key := reducible_tsum_le_degree_convolution natDeg n hDegreeAdd w hWeightMul
  -- the reducible divisors of degree `n` inject into `IsReducibleAtDegree`
  let ι₁ : {x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n //
      FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1} →
      {D : M // IsReducibleAtDegree natDeg n D} := fun x =>
    ⟨⟨x.1.1, x.1.2.1⟩, by
      refine ⟨?_, ?_⟩
      · have : (natDeg ⟨x.1.1, x.1.2.1⟩ : ℝ) = n := by rw [hnat]; exact x.1.2.2
        exact_mod_cast this
      · obtain ⟨a, ha, b, hb, hpa, hpb, hab⟩ := x.2
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_, Subtype.ext hab⟩
        · have : (0 : ℝ) < natDeg ⟨a, ha⟩ := by rw [hnat]; exact hpa
          exact_mod_cast this
        · have : (0 : ℝ) < natDeg ⟨b, hb⟩ := by rw [hnat]; exact hpb
          exact_mod_cast this⟩
  have hι₁ : Function.Injective ι₁ := by
    intro x y hxy
    have h1 : (ι₁ x).1.1 = (ι₁ y).1.1 := by rw [hxy]
    exact Subtype.ext (Subtype.ext h1)
  have hstep1 := ENNReal.tsum_comp_le_tsum_of_injective hι₁ (fun D => w D.1)
  -- each degree-`j` piece injects into the index set of `ζ(L, j, ·)`
  let ι₂ : ∀ j : ℕ, {A : M // natDeg A = j} →
      faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j := fun j a =>
    ⟨a.1.1, a.1.2, by rw [← hnat, a.2]⟩
  have hι₂ : ∀ j, Function.Injective (ι₂ j) := by
    intro j a b hab
    have h1 : (ι₂ j a).1 = (ι₂ j b).1 := by rw [hab]
    exact Subtype.ext (Subtype.ext h1)
  let e : ∀ j : ℕ, faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j → ℝ :=
    fun j x => Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L j x)
  have hpiece : ∀ j ∈ properDegreeSplits n,
      ∑' a : {A : M // natDeg A = j}, w a.1 ≤
        ENNReal.ofReal (faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s) := by
    intro j hj
    have h1 := ENNReal.tsum_comp_le_tsum_of_injective (hι₂ j) (fun x => ENNReal.ofReal (e j x))
    rw [faltingsZetaReal, arithmeticDivisorWeightedSeries,
      ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos _).le) (hsum j hj)]
    exact h1
  have hsplit_mem : ∀ j ∈ properDegreeSplits n, n - j ∈ properDegreeSplits n := by
    intro j hj
    rw [mem_properDegreeSplits_iff] at hj ⊢
    omega
  have hRHS : ∑' j : {j : ℕ // j ∈ properDegreeSplits n},
        (∑' a : {A : M // natDeg A = j.val}, w a.1) *
          (∑' b : {B : M // natDeg B = n - j.val}, w b.1) ≤
      ENNReal.ofReal (∑ j ∈ properDegreeSplits n,
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s *
          faltingsZetaReal C hregular hdim hSmooth P A hConnected L (n - j) s) := by
    rw [Finset.tsum_subtype (properDegreeSplits n) (fun j =>
        (∑' a : {A : M // natDeg A = j}, w a.1) * (∑' b : {B : M // natDeg B = n - j}, w b.1))]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum (fun j hj => ?_)
      rw [ENNReal.ofReal_mul (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)]
      exact mul_le_mul' (hpiece j hj) (hpiece (n - j) (hsplit_mem j hj))
    · intro j _
      exact mul_nonneg (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)
        (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)
  -- back to real numbers
  have hLHS : ∑' x : {x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n //
        FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1},
        ENNReal.ofReal (Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x.1)) ≤
      ENNReal.ofReal (∑ j ∈ properDegreeSplits n,
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s *
          faltingsZetaReal C hregular hdim hSmooth P A hConnected L (n - j) s) :=
    hstep1.trans (key.trans hRHS)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLHS
  have hsumR : Summable (fun x : {x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n //
      FaltingsZetaReducible C hregular hdim hSmooth P A hConnected L x.1} =>
      Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L n x.1)) := by
    refine (ENNReal.summable_toReal hfin).congr (fun x => ?_)
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hnn : 0 ≤ faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L n s :=
    tsum_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨hnn, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun j _ => mul_nonneg
    (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)
    (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)))]
  rw [faltingsZetaReducibleReal, arithmeticDivisorExceptionalSeries,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsumR]
  exact hLHS

/-! ### Row Z15: the Corollary -/

/-- **Corollary to Theorem 8** (p.422–423). Under d10 and the curve facts, if `d ≥ 2g`, the
Theorem 8 inputs hold in degree `d`, and in each degree `1 ≤ j < d` either the Theorem 8 inputs
hold or there is no effective divisor: the abscissa is `s₀ = (d + 1 − g)/r`, and the divisors of
degree `d` which are the sum of two divisors of positive degree have Dirichlet density zero. -/
theorem faltingsZeta_corollary
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (hj : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L j ∨
        IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j)) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
      faltingsZetaAbscissa C hregular hdim L d < s →
      s < faltingsZetaAbscissa C hregular hdim L d + η →
      0 ≤ faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L d s /
          faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s ∧
      faltingsZetaReducibleReal C hregular hdim hSmooth P A hConnected L d s /
          faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s < ε := by
  have hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d := by
    obtain ⟨Q, hQ, -, -⟩ := h8
    obtain ⟨c, -⟩ := hQ.sup_attained
    exact ⟨Q.rep c, hQ.rep_degree c⟩
  refine ⟨faltingsZetaAbscissa_eq_basePole C hregular hdim L hF d hd hex, ?_⟩
  set σ := faltingsZetaAbscissa C hregular hdim L d with hσ
  obtain ⟨ρ, δ, hρ, hδ, hpole⟩ := (faltingsZeta_theorem8_real C hregular hdim hSmooth P A hConnected L
    h d h8).pole_lower C hregular hdim hSmooth P A hConnected L
  have hconv : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaConvergence C hregular hdim hSmooth P A hConnected L j := by
    intro j hj'
    rcases hj j hj' with hI | hE
    · exact faltingsZetaConvergence_of_inputs C hregular hdim hSmooth P A hConnected L h j hI
    · exact faltingsZetaConvergence_of_isEmpty C hregular hdim hSmooth P A hConnected L j hE
  have hlt : ∀ j ∈ properDegreeSplits d, faltingsZetaAbscissa C hregular hdim L j < σ := by
    intro j hj'
    exact faltingsZetaAbscissa_lt_of_proper C hregular hdim hSmooth P A hConnected L h hF d j hd
      ((mem_properDegreeSplits_iff d j).mp hj').2 hex
  have hsplit_mem : ∀ j ∈ properDegreeSplits d, d - j ∈ properDegreeSplits d := by
    intro j hj'
    rw [mem_properDegreeSplits_iff] at hj' ⊢
    omega
  have hw := faltingsZetaWeight_nonneg C hregular hdim hSmooth P A hConnected L h
  let Cj : ℕ → ℝ := fun j => faltingsZetaReal C hregular hdim hSmooth P A hConnected L j σ
  have hbd : ∀ j ∈ properDegreeSplits d, ∀ s, σ ≤ s →
      0 ≤ faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s ∧
      faltingsZetaReal C hregular hdim hSmooth P A hConnected L j s ≤ Cj j := by
    intro j hj' s hs
    exact ⟨arithmeticDivisorWeightedSeries_nonneg _ _,
      arithmeticDivisorWeightedSeries_antitone _ (hw j) hs (hconv j hj' σ (hlt j hj'))⟩
  apply divisorSeries_density_zero_of_pole_and_bounded _ _ σ ρ
    (∑ j ∈ properDegreeSplits d, Cj j * Cj (d - j)) δ hρ
    (Finset.sum_nonneg (fun j _ => mul_nonneg (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)
      (faltingsZetaReal_nonneg C hregular hdim hSmooth P A hConnected L _ _)))
    hδ hpole
  intro s hs hsδ
  have hsum : ∀ j ∈ properDegreeSplits d, Summable (fun x =>
      Real.exp (-s * faltingsZetaWeight C hregular hdim hSmooth P A hConnected L j x)) :=
    fun j hj' => hconv j hj' s (lt_trans (hlt j hj') hs)
  obtain ⟨h0, hle⟩ := faltingsZeta_reducible_le_convolution C hregular hdim hSmooth P A hConnected L
    d s hsum
  refine ⟨h0, hle.trans (Finset.sum_le_sum (fun j hj' => ?_))⟩
  obtain ⟨a0, a1⟩ := hbd j hj' s hs.le
  obtain ⟨b0, b1⟩ := hbd (d - j) (hsplit_mem j hj') s hs.le
  exact mul_le_mul a1 b1 b0 (a0.trans a1)

end Integral

end ArithCoh.Faltings.Zeta
