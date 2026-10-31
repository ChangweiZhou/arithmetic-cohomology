import FaltingsZetaCorollary
import FaltingsDeligneFRR3Imports
import RequestProject.Faltings.Calculus.DivisorZetaBadImageDensity
import RequestProject.Faltings.Calculus.DivisorZetaAllResidueDegrees

/-! # M21e, rows Z18–Z19: Theorem 9 on the actual surfaces

Faltings 1984, §8, p.423 [p✓]:

> Suppose we have a covering `φ : X′ → X` of curves of genus `g′`, resp. `g`, over `K`. Assume that
> `deg(φ) = m`, so that `g′ − 1 ≥ m(g − 1)`. We let `L` be a line-bundle on `X`, as before, of
> degree `r`, and `L′` its pullback on `X′`, of degree `r m`. [...]
>
> THEOREM 9. a) If `D` is a fixed divisor of degree `d′ ≥ 2g′` on `X′`, the irreducible divisors
> `E′` of degree `d′`, which are linearly equivalent to `D` and for which `[E′ : φ(E′)] > 1`, have
> density zero in all such `E′`'s.
> b) The irreducible divisors `E` of degree `d ≥ 2g` on `X`, for which there exists a divisor `E′`
> with `φ(E′) = E` and `[E′ : E] < √m`, have Dirichlet density zero.

## Theorem 9(a) (row Z18): `faltingsZeta_theorem9a`

One linear class `c` of degree `d′` on `X′` (a class of `FaltingsZetaClassData`, so its divisors are
the unit orbits `q` of nonzero sections of `H⁰(X′, O(D_c))`, with `⟨L′, D⟩ = ⟨L′, D_c⟩ + r′λ(q)`).
Inputs: the decomposition (Z04–Z05), the fundamental region of the class (Z07), and for the `bad`
orbits (the paper: those whose divisor `E′` has `[E′ : φ(E′)] > 1`) the Z08 projection data
`FaltingsZetaBadLocusProjection` in some dimension `m < n = h⁰(D_c)` (the paper: "the sections `f`
of `O(D₀ + E)` whose divisors have this property lie on a proper algebraic subset"). The
algebraic half of Z08 (Noether normalization) is closed
(`faltingsZetaSubvarietyFiniteProjection_holds`); what is assumed is the projection data of the bad
locus in the real space `Π_v H⁰ ⊗ K_v`. Conclusion: the bad sub-series of the class series has
density zero at the class pole `s₀ = n/r′`. The density is relative to the class series (all
divisors of the class), as in the paper's proof.

## Theorem 9(b) (row Z19): `faltingsZeta_theorem9b_fixedResidueDegree`, `faltingsZeta_theorem9b`

The base series is the actual `ζ_ℝ(L, d, ·)` on `X`, the cover series the actual
`ζ_ℝ(L′, μd, ·)` on `X′`. Proved here, not assumed:
* the base pole: Theorem 8 on `X` in degree `d` (inputs `FaltingsZetaTheorem8Inputs`), with
  `s₀ = (d + 1 − g)/r` from the curve facts (`faltingsZetaAbscissa_eq_basePole`);
* the convergence of the cover series at `s₀/μ`: Theorem 8's convergence half on `X′` in degree `μd`,
  plus the bound `sup h⁰ ≤ max(μd + 1 − g′, ⌊μd/2⌋ + 1)` from the curve facts on `X′`
  (`faltingsZetaH0Max_le_max`), plus the strict comparison of abscissas
  (`faltingsZeta_cover_abscissa_lt`). In the non-special range this is the paper's
  `μ(μd + 1 − g′)/(rm) < (d + 1 − g)/r` (`arithmeticDivisorCoverPole_separated`). For
  `μd ≤ 2g′ − 2`, where the paper's formula for the abscissa of `ζ(L′, μd, ·)` is not justified,
  Clifford's bound `μ(μd/2 + 1) < m(d + 1 − g)` is used instead.

Remaining inputs, under their existing names from the Z17 lane
(`theorem9b_fixedResidueDegree_of_metrizedRestrictions`, rr/FaltingsDeligneFRR3Imports.lean):
`exceptional`, `recover`, `lift`, the residue fields `kE`, `kE'`, the restrictions `restr`,
`restr'` as `MetrizedFractionalLine`s with `hbase`, `hcover`, `hpull`, the residue degree `hμdeg`,
`hImage`; and the Z17 facts `hHurwitz` (`m(g − 1) ≤ g′ − 1`) and `hdegL'` (`deg L′ = m·deg L`).

`faltingsZeta_theorem9b` takes the union over all residue degrees `1 ≤ μ < √m`
(`smallResidueDegrees m`) with one family of Z17 data for each `μ`; the union bound on the actual
index set is `faltingsZeta_exceptionalSeries_union_le`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology ENNReal

namespace ArithCoh.Faltings.Zeta

/-! ## A finite union bound for exceptional series -/

/-- `Σ_{x : ∃ μ ∈ I, P μ x} e^{−s h x} ≤ Σ_{μ ∈ I} Σ_{x : P μ x} e^{−s h x}`, when every part
converges. -/
theorem faltingsZeta_exceptionalSeries_union_le {ι : Type*} (I : Finset ℕ) (Pμ : ℕ → ι → Prop)
    (h : ι → ℝ) (s : ℝ)
    (hsum : ∀ μ ∈ I, Summable (fun x : {x // Pμ μ x} => Real.exp (-s * h x.1))) :
    0 ≤ arithmeticDivisorExceptionalSeries (fun x => ∃ μ ∈ I, Pμ μ x) h s ∧
    arithmeticDivisorExceptionalSeries (fun x => ∃ μ ∈ I, Pμ μ x) h s ≤
      ∑ μ ∈ I, arithmeticDivisorExceptionalSeries (Pμ μ) h s := by
  let f : ι → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-s * h x))
  have hU := ENNReal.tsum_biUnion_le f I (fun μ => {x | Pμ μ x})
  have hset : ∀ x, x ∈ (⋃ μ ∈ I, {x | Pμ μ x}) ↔ ∃ μ ∈ I, Pμ μ x := by
    intro x; simp
  let e : {x // ∃ μ ∈ I, Pμ μ x} ≃ (⋃ μ ∈ I, {x | Pμ μ x} : Set ι) :=
    Equiv.subtypeEquivRight (fun x => (hset x).symm)
  have hL : ∑' x : {x // ∃ μ ∈ I, Pμ μ x}, f x.1 = ∑' x : (⋃ μ ∈ I, {x | Pμ μ x} : Set ι), f x :=
    e.tsum_eq (fun y => f y.1)
  have hnn : ∀ μ, 0 ≤ arithmeticDivisorExceptionalSeries (Pμ μ) h s := fun μ =>
    tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hparts : ∑ μ ∈ I, ∑' x : ({x | Pμ μ x} : Set ι), f x =
      ENNReal.ofReal (∑ μ ∈ I, arithmeticDivisorExceptionalSeries (Pμ μ) h s) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun μ _ => hnn μ)]
    refine Finset.sum_congr rfl (fun μ hμ => ?_)
    rw [arithmeticDivisorExceptionalSeries,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (hsum μ hμ)]
    rfl
  have hle : ∑' x : {x // ∃ μ ∈ I, Pμ μ x}, f x.1 ≤
      ENNReal.ofReal (∑ μ ∈ I, arithmeticDivisorExceptionalSeries (Pμ μ) h s) := by
    rw [hL, ← hparts]; exact hU
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsumU : Summable (fun x : {x // ∃ μ ∈ I, Pμ μ x} => Real.exp (-s * h x.1)) :=
    (ENNReal.summable_toReal hfin).congr (fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine ⟨tsum_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun μ _ => hnn μ)),
    arithmeticDivisorExceptionalSeries,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsumU]
  exact hle

/-! ## Theorem 9(a) -/

section Theorem9a

/-- **The Z08 input for Theorem 9(a)**: the bad orbits `{q // bad q}` (index type `B` with heights
`lam`) have injective representatives in a set `S` of a real normed space `V` with
`κ ‖rep q‖^{[K:ℚ]} ≤ exp(lam q)`, and `S` has a Lipschitz projection `π` to a real space of
dimension `m [K:ℚ]` with separated image and fibres of size `≤ δ` (the data consumed by
`faltingsZeta_subvariety_summable`, rr/FaltingsZetaFixedClassSubvariety.lean). -/
def FaltingsZetaBadLocusProjection (d : ℕ) {B : Type*} (lam : B → ℝ) (m : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (rep : B → V) (_ : Function.Injective rep) (S : Set V) (_ : ∀ q, rep q ∈ S)
    (κ : ℝ) (_ : 0 < κ) (_ : ∀ q, κ * ‖rep q‖ ^ d ≤ Real.exp (lam q))
    (π : V → W) (Lπ : ℝ) (_ : 0 ≤ Lπ) (_ : ∀ x, ‖π x‖ ≤ Lπ * ‖x‖)
    (μs : ℝ) (_ : 0 < μs) (_ : ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → μs ≤ dist (π x) (π y))
    (δ : ℕ) (_ : ∀ y : W, ({x | x ∈ S ∧ π x = y} : Set V).Finite ∧
      ({x | x ∈ S ∧ π x = y} : Set V).ncard ≤ δ),
    Module.finrank ℝ W = m * d

/-- The Z08 input gives absolute convergence of the bad sub-series for real `s > m/r`. -/
theorem FaltingsZetaBadLocusProjection.summable {d : ℕ} (hd : 0 < d) {B : Type*} {lam : B → ℝ}
    {m : ℕ} (hm : 0 < m) (hP : FaltingsZetaBadLocusProjection d lam m) {r : ℝ} (hr : 0 < r)
    {s : ℝ} (hs : (m : ℝ) / r < s) :
    Summable (fun q => Real.exp (-(s * r) * lam q)) := by
  obtain ⟨V, i1, i2, W, i3, i4, i5, rep, hrep, S, hS, κ, hκ, hcomp, π, Lπ, hLπ, hπ, μs, hμs,
    hsep, δ, hfib, hdim⟩ := hP
  have h := faltingsZeta_subvariety_summable lam rep hrep S hS κ hκ d m hd hm hcomp π Lπ hLπ hπ
    μs hμs hsep δ hfib hdim hr (s := (s : ℂ)) (by simpa using hs)
  refine h.congr (fun q => ?_)
  rw [← faltingsZeta_ofReal_exp_term, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsZetaTheorem9aTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)

/-- The divisors of the class `c`, i.e. the unit orbits of nonzero sections of `H⁰(X, O(D_c))`,
with their weight `⟨L, D⟩`. -/
def faltingsZetaClassOrbitHeight {n : ℕ}
    (Q : FaltingsZetaClassData C hregular hdim hSmooth P A hConnected L n) (c : Q.Cl)
    (q : arithmeticSectionUnitOrbits (K := K)
      (M := FaltingsZetaH0Lattice C hregular hdim (Q.rep c))) : ℝ :=
  faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L (Q.equiv.symm ⟨c, q⟩).1

/-- **Theorem 9(a)** (p.423, row Z18), on one linear class `c` of degree `n` on the curve `C`
(the cover `X′` of the paper). The bad orbits (`bad`, the divisors `E′` with `[E′ : φ(E′)] > 1`)
satisfy the Z08 projection input in a dimension `m < h⁰(D_c)`. Then the bad sub-series has
Dirichlet density zero in the class series at the class pole `s₀ = h⁰(D_c)/r`. -/
theorem faltingsZeta_theorem9a
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) {n : ℕ}
    (Q : FaltingsZetaClassData C hregular hdim hSmooth P A hConnected L n)
    (hQ : Q.IsDecomposition) (c : Q.Cl)
    (hR : FaltingsZetaH0FundamentalRegion (Q.localLog c) (faltingsZetaH0 C hregular hdim (Q.rep c)))
    (bad : arithmeticSectionUnitOrbits (K := K)
      (M := FaltingsZetaH0Lattice C hregular hdim (Q.rep c)) → Prop)
    (m : ℕ) (hm : 0 < m) (hmn : m < faltingsZetaH0 C hregular hdim (Q.rep c))
    (hbad : FaltingsZetaBadLocusProjection (Module.finrank ℚ K)
      (fun q : {q // bad q} => faltingsZetaOrbitHeight (Q.localLog c) q.1) m) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
      (faltingsZetaH0 C hregular hdim (Q.rep c) : ℝ) / faltingsZetaDegree C hregular hdim L.1 < s →
      s < (faltingsZetaH0 C hregular hdim (Q.rep c) : ℝ) / faltingsZetaDegree C hregular hdim L.1 + η →
      0 ≤ arithmeticDivisorExceptionalSeries bad
          (faltingsZetaClassOrbitHeight C hregular hdim hSmooth P A hConnected L Q c) s /
        arithmeticDivisorWeightedSeries
          (faltingsZetaClassOrbitHeight C hregular hdim hSmooth P A hConnected L Q c) s ∧
      arithmeticDivisorExceptionalSeries bad
          (faltingsZetaClassOrbitHeight C hregular hdim hSmooth P A hConnected L Q c) s /
        arithmeticDivisorWeightedSeries
          (faltingsZetaClassOrbitHeight C hregular hdim hSmooth P A hConnected L Q c) s < ε := by
  set r := faltingsZetaDegree C hregular hdim L.1 with hrdef
  have hr : 0 < r := h.deg_pos
  set N := faltingsZetaH0 C hregular hdim (Q.rep c) with hNdef
  set base := faltingsZetaHeight C hregular hdim hSmooth P A hConnected L (Q.rep c) with hbase
  set lam := faltingsZetaOrbitHeight (Q.localLog c) with hlam
  set ht := faltingsZetaClassOrbitHeight C hregular hdim hSmooth P A hConnected L Q c with hht
  have hheight : ∀ q, ht q = base + r * lam q := fun q => hQ.height c q
  have hterm : ∀ (s : ℝ) q, Real.exp (-s * ht q) = Real.exp (-s * base) * Real.exp (-(s * r) * lam q) :=
    fun s q => by rw [hheight]; exact faltingsZeta_exp_height_split _ _ _ _
  have hpole : FaltingsZetaFixedClassPole lam r N := by
    obtain ⟨E, i1, i2, i3, i4, i5, μ, i6, ι, i7, b, S, w, hw, hdimE, hreg⟩ := hR
    exact faltingsZetaFixedClassPole_of_fundamentalRegion μ b (Q.localLog c) hreg hw
      (hQ.h0_pos c) hdimE hr
  -- the class pole on the real axis, with the base factor
  obtain ⟨A₀, hA₀, hlim⟩ := hpole.residue_real hr (hQ.h0_pos c)
  have hexp : Tendsto (fun s : ℝ => Real.exp (-s * base)) (𝓝[>] ((N : ℝ) / r))
      (𝓝 (Real.exp (-((N : ℝ) / r) * base))) :=
    ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hclass : Tendsto (fun s : ℝ => (s - (N : ℝ) / r) * arithmeticDivisorWeightedSeries ht s)
      (𝓝[>] ((N : ℝ) / r)) (𝓝 (Real.exp (-((N : ℝ) / r) * base) * A₀)) := by
    refine ((hexp.mul hlim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [arithmeticDivisorWeightedSeries, hterm, tsum_mul_left]
    ring
  set ρ := Real.exp (-((N : ℝ) / r) * base) * A₀ with hρ
  have hρpos : 0 < ρ := mul_pos (Real.exp_pos _) hA₀
  have hev : ∀ᶠ s in 𝓝[>] ((N : ℝ) / r),
      ρ / 2 < (s - (N : ℝ) / r) * arithmeticDivisorWeightedSeries ht s :=
    hclass.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hPole : ∀ s, (N : ℝ) / r < s → s < (N : ℝ) / r + δ →
      ρ / 2 ≤ (s - (N : ℝ) / r) * arithmeticDivisorWeightedSeries ht s := by
    intro s hs hsδ
    refine (hball ⟨?_, hs⟩).le
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  -- the bad sub-series converges at the pole
  have hmr : (m : ℝ) / r < (N : ℝ) / r := div_lt_div_of_pos_right (by exact_mod_cast hmn) hr
  have hbadsum := (hbad.summable Module.finrank_pos hm hr hmr).mul_left (Real.exp (-((N : ℝ) / r) * base))
  have hBadAtPole : Summable (fun q : {q // bad q} => Real.exp (-((N : ℝ) / r) * ht q.1)) :=
    hbadsum.congr (fun q => (hterm _ q.1).symm)
  have hnonneg : ∀ q, 0 ≤ ht q := fun q =>
    faltingsZetaClassHeight_nonneg C hregular hdim hSmooth P A hConnected L h _
      (Q.equiv.symm ⟨c, q⟩).2.1
  exact theorem9a_fixedClass_of_bad_locus_summable bad ht ((N : ℝ) / r) (ρ / 2) δ
    (by linarith) hδ hnonneg hBadAtPole hPole

end Theorem9a

/-! ## Theorem 9(b) -/

section Theorem9b

variable {K : Type} [Field K] [NumberField K]

local instance faltingsZetaTheorem9bTopology (C : ProjectiveFlatRelativeCurve K)
    (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

/-- In degree `k ≥ 0`, `sup h⁰ ≤ max(k + 1 − g, ⌊k/2⌋ + 1)` (curve facts). -/
theorem faltingsZetaH0Max_le_max (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim) (k : ℕ) :
    faltingsZetaH0Max C hregular hdim k ≤ max (k + 1 - faltingsZetaGenus C) ((k + 2) / 2) := by
  apply csSup_le'
  rintro j ⟨e, he, rfl⟩
  by_cases hlarge : 2 * (faltingsZetaGenus C : ℝ) - 2 < faltingsZetaDegree C hregular hdim e
  · have h1 := faltingsZeta_h0_eq_of_large C hregular hdim hF e hlarge
    rw [he] at h1
    have h2 : (faltingsZetaH0 C hregular hdim e : ℝ) + faltingsZetaGenus C = k + 1 := by linarith
    have h3 : faltingsZetaH0 C hregular hdim e + faltingsZetaGenus C = k + 1 := by exact_mod_cast h2
    exact le_max_of_le_left (by omega)
  · push_neg at hlarge
    have hc := hF.clifford e (by rw [he]; positivity) hlarge
    rw [he] at hc
    have h3 : 2 * faltingsZetaH0 C hregular hdim e ≤ k + 2 := by exact_mod_cast hc
    exact le_max_of_le_right (by omega)

/-- **The strict comparison of abscissas in Theorem 9(b)** (p.424): if `sup h⁰ ≤ max(μd + 1 − g′,
⌊μd/2⌋ + 1)` in degree `μd` on `X′`, then `sup h⁰/(r m) < ((d + 1 − g)/r)/μ`. -/
theorem faltingsZeta_cover_abscissa_lt (H : ℕ) (m μ d g gp : ℕ) (r : ℝ) (hr : 0 < r)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m) (hd : 2 * g ≤ d) (hg : 1 ≤ g)
    (hHurwitz : (m : ℝ) * ((g : ℝ) - 1) ≤ (gp : ℝ) - 1)
    (hH : H ≤ max (μ * d + 1 - gp) ((μ * d + 2) / 2)) :
    (H : ℝ) / ((m : ℝ) * r) <
      arithmeticDivisorBasePole (d : ℝ) (g : ℝ) r / (μ : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμsqR : (μ : ℝ) * μ < m := by exact_mod_cast hμsq
  have hdR : 2 * (g : ℝ) ≤ d := by exact_mod_cast hd
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hdpos : (0 : ℝ) < d := by linarith
  have hμpos : (0 : ℝ) < μ := by linarith
  -- it suffices: `μ·H < m·(d + 1 − g)`
  suffices hkey : (μ : ℝ) * H < m * ((d : ℝ) + 1 - g) by
    unfold arithmeticDivisorBasePole
    rw [div_div, div_lt_div_iff₀ (mul_pos hmR hr) (mul_pos hr hμpos)]
    nlinarith
  rcases le_max_iff.mp hH with h1 | h2
  · -- non-special range: the paper's separation
    have hsep := arithmeticDivisorCoverPole_cross_strict (m : ℝ) (μ : ℝ) (d : ℝ) (g : ℝ) (gp : ℝ)
      hmR hμR hμsqR hdpos hgR hHurwitz
    by_cases hle : gp ≤ μ * d + 1
    · have hcast : ((μ * d + 1 - gp : ℕ) : ℝ) = (μ : ℝ) * d + 1 - gp := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have hH' : (H : ℝ) ≤ (μ : ℝ) * d + 1 - gp := by rw [← hcast]; exact_mod_cast h1
      nlinarith
    · have : H = 0 := by omega
      subst this
      simp only [Nat.cast_zero, mul_zero]
      nlinarith
  · -- special range: Clifford
    have h2' : 2 * H ≤ μ * d + 2 := by omega
    have h2R : 2 * (H : ℝ) ≤ (μ : ℝ) * d + 2 := by exact_mod_cast h2'
    have hμm : (μ : ℝ) < m := by nlinarith
    nlinarith

variable (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)
  (C' : ProjectiveFlatRelativeCurve K) [IsIntegral C'.X]
  (hregular' : ∀ y : C'.X,
    ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C'.X.presheaf.stalk y))
  (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
  (hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C'))
  (P' : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C' w.embedding hSmooth'
    (SheafOfModules.unit C'.X.ringCatSheaf))
  (A' : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C' w.embedding hSmooth'
    (SheafOfModules.unit C'.X.ringCatSheaf))
  (hConnected' : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C' w.embedding))
  (L' : RR.Divisor C')

/-- **The cover series converges at `s₀/μ`** (Theorem 8 on `X′` in degree `μd`, the curve facts on
`X′`, and the abscissa comparison). -/
theorem faltingsZeta_cover_summable
    (hF' : FaltingsZetaGenericCurveFacts C' hregular' hdim')
    (m μ d : ℕ) (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 2 * faltingsZetaGenus C ≤ d) (hg : 1 ≤ faltingsZetaGenus C)
    (hHurwitz : (m : ℝ) * ((faltingsZetaGenus C : ℝ) - 1) ≤ (faltingsZetaGenus C' : ℝ) - 1)
    (hdegL' : faltingsZetaDegree C' hregular' hdim' L'.1 =
      (m : ℝ) * faltingsZetaDegree C hregular hdim L.1)
    (hr : 0 < faltingsZetaDegree C hregular hdim L.1)
    (hconv' : FaltingsZetaConvergence C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)) :
    Summable (fun E' => Real.exp (-(arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) / (μ : ℝ)) *
      faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) E')) := by
  apply hconv'
  unfold faltingsZetaAbscissa
  rw [hdegL']
  exact faltingsZeta_cover_abscissa_lt _ m μ d _ _ _ hr hm hμ hμsq hd hg hHurwitz
    (by exact_mod_cast faltingsZetaH0Max_le_max C' hregular' hdim' hF' (μ * d))

/-- **Theorem 9(b) for one residue degree `μ`** (p.423–424, row Z19) on the actual surfaces `X`
(`C`, `L`) and `X′` (`C'`, `L'`). See the module docstring for the inputs. Conclusion: the
exceptional divisors of degree `d` have Dirichlet density zero in `ζ_ℝ(L, d, ·)` at
`s₀ = (d + 1 − g)/r`. -/
theorem faltingsZeta_theorem9b_fixedResidueDegree
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (h' : FaltingsZetaSetup C' hregular' hdim' hSmooth' P' A' hConnected' L')
    (hF' : FaltingsZetaGenericCurveFacts C' hregular' hdim')
    (m μ d : ℕ) (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 2 * faltingsZetaGenus C ≤ d)
    (hHurwitz : (m : ℝ) * ((faltingsZetaGenus C : ℝ) - 1) ≤ (faltingsZetaGenus C' : ℝ) - 1)
    (hdegL' : faltingsZetaDegree C' hregular' hdim' L'.1 =
      (m : ℝ) * faltingsZetaDegree C hregular hdim L.1)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (h8' : FaltingsZetaTheorem8Inputs C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) ∨
      IsEmpty (faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)))
    -- Z17 lane inputs (existing names)
    (exceptional : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d → Prop)
    (recover : faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) →
      Option (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d))
    (lift : {E // exceptional E} →
      faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d))
    (kE : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d → Type)
    [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) → Type)
    [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (restr : ∀ E, MetrizedFractionalLine (kE E))
    (restr' : ∀ E', MetrizedFractionalLine (kE' E'))
    (hbase : ∀ E, faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d E =
      (restr E).arakelovDegree)
    (hcover : ∀ E', faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) E' =
      (restr' E').arakelovDegree)
    (hpull : ∀ E : {E // exceptional E},
      restr' (lift E) = (restr E.1).pullback (K' := kE' (lift E)))
    (hμdeg : ∀ E : {E // exceptional E}, Module.finrank (kE E.1) (kE' (lift E)) = μ)
    (hImage : ∀ E, recover (lift E) = some E.val) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
      faltingsZetaAbscissa C hregular hdim L d < s →
      s < faltingsZetaAbscissa C hregular hdim L d + η →
      0 ≤ arithmeticDivisorExceptionalSeries exceptional
          (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s /
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s ∧
      arithmeticDivisorExceptionalSeries exceptional
          (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s /
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s < ε := by
  have hr : 0 < faltingsZetaDegree C hregular hdim L.1 := h.deg_pos
  have hg := h.one_le_genus
  have hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d := by
    obtain ⟨Q, hQ, -, -⟩ := h8
    obtain ⟨c, -⟩ := hQ.sup_attained
    exact ⟨Q.rep c, hQ.rep_degree c⟩
  have hs₀ := faltingsZetaAbscissa_eq_basePole C hregular hdim L hF d hd hex
  refine ⟨hs₀, ?_⟩
  obtain ⟨ρ, δ, hρ, hδ, hpole⟩ := (faltingsZeta_theorem8_real C hregular hdim hSmooth P A
    hConnected L h d h8).pole_lower C hregular hdim hSmooth P A hConnected L
  rw [hs₀] at hpole
  have hconv' : FaltingsZetaConvergence C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) := by
    rcases h8' with hI | hE
    · exact faltingsZetaConvergence_of_inputs C' hregular' hdim' hSmooth' P' A' hConnected' L' h' _ hI
    · exact faltingsZetaConvergence_of_isEmpty C' hregular' hdim' hSmooth' P' A' hConnected' L' _ hE
  have hsum := faltingsZeta_cover_summable C hregular hdim L C' hregular' hdim' hSmooth' P' A'
    hConnected' L' hF' m μ d hm hμ hμsq hd hg hHurwitz hdegL' hr hconv'
  have hdR : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have key := theorem9b_fixedResidueDegree_of_metrizedRestrictions exceptional
    (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d)
    (faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d))
    recover lift μ (m : ℝ) (d : ℝ) (faltingsZetaGenus C : ℝ) (faltingsZetaGenus C' : ℝ)
    (faltingsZetaDegree C hregular hdim L.1) ρ δ kE kE' restr restr' hbase hcover hpull hμdeg
    (by exact_mod_cast hm) (by exact_mod_cast hμ) (by exact_mod_cast hμsq) hdR
    (by exact_mod_cast hg) hHurwitz hr hρ hδ
    (faltingsZetaWeight_nonneg C' hregular' hdim' hSmooth' P' A' hConnected' L' h' (μ * d))
    hImage hsum hpole
  rw [hs₀]
  exact key

/-- **Theorem 9(b)** (p.423–424, row Z19): the irreducible divisors `E` of degree `d ≥ 2g` on `X`
having a lift `E′` with `[E′ : E] = μ < √m` for some `μ` have Dirichlet density zero. One family of
Z17 data for each residue degree `μ ∈ smallResidueDegrees m` (`1 ≤ μ`, `μ² < m`); the exceptional
predicate is `∃ μ ∈ smallResidueDegrees m, exceptional μ E`. -/
theorem faltingsZeta_theorem9b
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (h' : FaltingsZetaSetup C' hregular' hdim' hSmooth' P' A' hConnected' L')
    (hF' : FaltingsZetaGenericCurveFacts C' hregular' hdim')
    (m d : ℕ) (hm : 0 < m)
    (hd : 2 * faltingsZetaGenus C ≤ d)
    (hHurwitz : (m : ℝ) * ((faltingsZetaGenus C : ℝ) - 1) ≤ (faltingsZetaGenus C' : ℝ) - 1)
    (hdegL' : faltingsZetaDegree C' hregular' hdim' L'.1 =
      (m : ℝ) * faltingsZetaDegree C hregular hdim L.1)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (h8' : ∀ μ ∈ smallResidueDegrees m,
      FaltingsZetaTheorem8Inputs C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) ∨
      IsEmpty (faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)))
    -- Z17 lane inputs (existing names), one family for each `μ`
    (exceptional : ℕ → faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d → Prop)
    (recover : ∀ μ : ℕ,
      faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) →
      Option (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d))
    (lift : ∀ μ : ℕ, {E // exceptional μ E} →
      faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d))
    (kE : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L d → Type)
    [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : ∀ μ : ℕ,
      faltingsZetaEffectiveClasses C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) → Type)
    [∀ μ E', Field (kE' μ E')] [∀ μ E', NumberField (kE' μ E')]
    [∀ μ (E : {E // exceptional μ E}), Algebra (kE E.1) (kE' μ (lift μ E))]
    (restr : ∀ E, MetrizedFractionalLine (kE E))
    (restr' : ∀ μ E', MetrizedFractionalLine (kE' μ E'))
    (hbase : ∀ E, faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d E =
      (restr E).arakelovDegree)
    (hcover : ∀ μ E', faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) E' =
      (restr' μ E').arakelovDegree)
    (hpull : ∀ μ (E : {E // exceptional μ E}),
      restr' μ (lift μ E) = (restr E.1).pullback (K' := kE' μ (lift μ E)))
    (hμdeg : ∀ μ (E : {E // exceptional μ E}), Module.finrank (kE E.1) (kE' μ (lift μ E)) = μ)
    (hImage : ∀ μ E, recover μ (lift μ E) = some E.val) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
      faltingsZetaAbscissa C hregular hdim L d < s →
      s < faltingsZetaAbscissa C hregular hdim L d + η →
      0 ≤ arithmeticDivisorExceptionalSeries (fun E => ∃ μ ∈ smallResidueDegrees m, exceptional μ E)
          (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s /
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s ∧
      arithmeticDivisorExceptionalSeries (fun E => ∃ μ ∈ smallResidueDegrees m, exceptional μ E)
          (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s /
        faltingsZetaReal C hregular hdim hSmooth P A hConnected L d s < ε := by
  have hr : 0 < faltingsZetaDegree C hregular hdim L.1 := h.deg_pos
  have hg := h.one_le_genus
  have hex : ∃ e : RR.Prime C →₀ ℤ, faltingsZetaDegree C hregular hdim e = d := by
    obtain ⟨Q, hQ, -, -⟩ := h8
    obtain ⟨c, -⟩ := hQ.sup_attained
    exact ⟨Q.rep c, hQ.rep_degree c⟩
  have hs₀ := faltingsZetaAbscissa_eq_basePole C hregular hdim L hF d hd hex
  refine ⟨hs₀, ?_⟩
  set σ := arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
    (faltingsZetaDegree C hregular hdim L.1) with hσ
  obtain ⟨ρ, δ, hρ, hδ, hpole⟩ := (faltingsZeta_theorem8_real C hregular hdim hSmooth P A
    hConnected L h d h8).pole_lower C hregular hdim hSmooth P A hConnected L
  rw [hs₀] at hpole
  have hdR : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hw' := faltingsZetaWeight_nonneg C' hregular' hdim' hSmooth' P' A' hConnected' L' h'
  -- convergence of each cover series at `σ/μ`
  have hsum : ∀ μ ∈ smallResidueDegrees m, Summable (fun E' => Real.exp (-(σ / (μ : ℝ)) *
      faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) E')) := by
    intro μ hμ
    obtain ⟨hμ1, hμsq⟩ := (mem_smallResidueDegrees_iff m μ).mp hμ
    have hconv' : FaltingsZetaConvergence C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d) := by
      rcases h8' μ hμ with hI | hE
      · exact faltingsZetaConvergence_of_inputs C' hregular' hdim' hSmooth' P' A' hConnected' L' h' _ hI
      · exact faltingsZetaConvergence_of_isEmpty C' hregular' hdim' hSmooth' P' A' hConnected' L' _ hE
    exact faltingsZeta_cover_summable C hregular hdim L C' hregular' hdim' hSmooth' P' A'
      hConnected' L' hF' m μ d hm hμ1 hμsq hd hg hHurwitz hdegL' hr hconv'
  -- each part is dominated by its cover series at `s/μ`
  have hpart : ∀ μ ∈ smallResidueDegrees m, ∀ s, σ < s →
      Summable (fun E : {D // exceptional μ D} => Real.exp (-s *
        faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d E.val)) ∧
      arithmeticDivisorExceptionalSeries (exceptional μ)
          (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s ≤
        arithmeticDivisorWeightedSeries
          (faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)) (s / μ) := by
    intro μ hμ s hs
    obtain ⟨hμ1, -⟩ := (mem_smallResidueDegrees_iff m μ).mp hμ
    have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ1
    have hle : σ / (μ : ℝ) ≤ s / μ := div_le_div_of_nonneg_right hs.le hμR.le
    exact arithmeticDivisorExceptionalSeries_le_cover_of_metrizedRestrictions (exceptional μ)
      (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d)
      (faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d))
      (recover μ) (lift μ) μ s hμ1 kE (kE' μ) restr (restr' μ) hbase (hcover μ) (hpull μ)
      (hμdeg μ) (hImage μ)
      (arithmeticDivisorWeightedSeries_summable_of_ge _ (hw' (μ * d)) hle (hsum μ hμ))
  have key := theorem9b_all_small_residue_degrees_conditional m (d : ℝ)
    (faltingsZetaGenus C : ℝ) (faltingsZetaGenus C' : ℝ) (faltingsZetaDegree C hregular hdim L.1)
    ρ δ (faltingsZetaReal C hregular hdim hSmooth P A hConnected L d)
    (arithmeticDivisorExceptionalSeries (fun E => ∃ μ ∈ smallResidueDegrees m, exceptional μ E)
      (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d))
    (fun μ t => arithmeticDivisorWeightedSeries
      (faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)) t)
    (fun μ s => arithmeticDivisorExceptionalSeries (exceptional μ)
      (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s)
    (fun μ => arithmeticDivisorWeightedSeries
      (faltingsZetaWeight C' hregular' hdim' hSmooth' P' A' hConnected' L' (μ * d)) (σ / μ))
    hm hdR (by exact_mod_cast hg) hHurwitz hr hρ hδ
    (fun μ _ => arithmeticDivisorWeightedSeries_nonneg _ _) hpole
    (fun μ hμ t _ ht => arithmeticDivisorWeightedSeries_antitone _ (hw' (μ * d)) ht (hsum μ hμ))
    (fun μ hμ s hs _ => ⟨tsum_nonneg (fun _ => (Real.exp_pos _).le), (hpart μ hμ s hs).2⟩)
    (fun s hs _ => faltingsZeta_exceptionalSeries_union_le (smallResidueDegrees m) exceptional
      (faltingsZetaWeight C hregular hdim hSmooth P A hConnected L d) s
      (fun μ hμ => (hpart μ hμ s hs).1))
  rw [hs₀]
  exact key

end Theorem9b

end ArithCoh.Faltings.Zeta
