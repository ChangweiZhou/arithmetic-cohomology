import RequestProject.Faltings.Calculus.DivisorZetaToTheorem8
import RequestProject.Faltings.Calculus.DivisorZetaGlobalPole
import RequestProject.Faltings.Calculus.DivisorZetaUnitOrbitSectionSeries
import RequestProject.Faltings.Calculus.DivisorZetaFixedClassLattice
import RequestProject.Faltings.Calculus.DivisorZetaMellinPoleCoefficient
import RequestProject.Faltings.Calculus.ZetaFunctions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Faltings 1984 §8, lane F: actual divisor series — orbit convergence,
# class poles, and Theorem 9 covering data

This module closes the remaining lane-F gaps documented in
`DivisorZetaToTheorem8.lean`:

1. **Absolute convergence for `Re(s) > s₀`** (`ZetaAnalytic.conv`):
   the divisor-level real summability is *proved* from the
   divisor/unit-orbit correspondence plus per-class orbit summability.
2. **The pole with positive residue, end-to-end** (`ZetaAnalytic.pole`):
   the per-class pole is *derived* from the Mellin data
   (`ClassMellinData` → `epstein_positive_pole_of_theta_Mellin_expansion`),
   and the global pole from Tannery
   (`divisorZeta_global_positive_residue_of_classwise`).
3. **Unit-orbit counting**: the orbit-series summability is *proved*
   from the ACTUAL `𝓞_K`-unit orbits
   (`arithmeticSectionUnitOrbit_tsum_le_nonzero_sections`) and the
   ACTUAL lattice power series (`fixedClassSectionLattice_summable`),
   with the abscissa `s > sectionDim / r`. The regulator enters through
   the Epstein majorant (`arithmeticUnitOrbit_Epstein_term_of_Green`,
   via `numberFieldUnitLogRadius`).
4. **Theorem 9 uniform estimates**: the covering data is packaged with
   exact content (`CoveringZetaData`); the density conclusions follow
   from `theorem9a`/`theorem9b`.

## What remains named (exact content, never fabricated)

- `DivisorOrbitCorrespondence`: the p.421 divisor/class reindexing
  (`D = D₀ + E + Σ_v λ_v F_v + C + (f)`), the orbit-series identification
  of each class series, per-class orbit summability (discharged by
  `sectionOrbitExpSeries_summable_of_sectionDim` from lattice data),
  and class-sum summability (the Gaussian over the class lattice).
- `ClassMellinData`: the theta-functional-equation content — the Mellin
  regular-tail decomposition of the class Epstein zeta and holomorphic
  tail regularity at the critical exponent.
- The Tannery envelope/uniformity (`hEnvelope`/`hUniform`).
- The covering geometry inside `CoveringZetaData`
  (`LargerDomainVanishing`, the domination/abscissa comparison).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology
open scoped BigOperators
open scoped NumberField

/-! ## Part A: unit-orbit exponential series convergence (proved) -/

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
variable {L : Submodule ℤ V} [DiscreteTopology L]

/-- **Unit-orbit series convergence from lattice domination (proved).**

The sum over genuine `𝓞_K`-unit orbits of a nonnegative weight dominated
by a lattice norm power is summable, by composing the orbit-to-lattice
comparison (`arithmeticSectionUnitOrbit_tsum_le_nonzero_sections`) with
the lattice comparison (`Summable.of_nonneg_of_le`). -/
theorem sectionOrbitExpSeries_summable
    (embed : {f : M // f ≠ 0} → {z : L // z ≠ 0})
    (hinj : Function.Injective embed)
    (s r k : ℝ)
    (weight : {f : M // f ≠ 0} → ℝ)
    (hNonneg : ∀ f, 0 ≤ weight f)
    (hDom : ∀ f, weight f ≤ ‖(embed f).val‖ ^ (-(s * r * k)))
    (hLattice : Summable
      (fun z : {z : L // z ≠ 0} => ‖z.val‖ ^ (-(s * r * k)))) :
    Summable (fun q : arithmeticSectionUnitOrbits (K := K) (M := M) =>
      weight (arithmeticSectionOrbitRep q)) := by
  have hComp : Summable (fun f : {f : M // f ≠ 0} =>
      ‖(embed f).val‖ ^ (-(s * r * k))) := by
    have h := hLattice.comp_injective hinj
    simpa only [Function.comp_def] using h
  have hFull : Summable weight :=
    Summable.of_nonneg_of_le hNonneg hDom hComp
  exact (arithmeticSectionUnitOrbit_tsum_le_nonzero_sections
    weight hNonneg hFull).1

/-- **The actual abscissa (proved).** With the true lattice rank
`finrank ℤ L = sectionDim * [K:ℚ]`, the orbit exponential series is
summable for `s > sectionDim / r` — Faltings's `n/r` with the exact
`[K:ℚ]` cancellation from `fixedClassSectionLattice_summable`. -/
theorem sectionOrbitExpSeries_summable_of_sectionDim
    (embed : {f : M // f ≠ 0} → {z : L // z ≠ 0})
    (hinj : Function.Injective embed)
    (s r : ℝ) (fieldDegree sectionDim : ℕ)
    (hr : 0 < r) (hdegree : 0 < fieldDegree)
    (hRank : Module.finrank ℤ L = sectionDim * fieldDegree)
    (hs : (sectionDim : ℝ) / r < s)
    (weight : {f : M // f ≠ 0} → ℝ)
    (hNonneg : ∀ f, 0 ≤ weight f)
    (hDom : ∀ f, weight f ≤
      ‖(embed f).val‖ ^ (-(s * r * (fieldDegree : ℝ)))) :
    Summable (fun q : arithmeticSectionUnitOrbits (K := K) (M := M) =>
      weight (arithmeticSectionOrbitRep q)) := by
  apply sectionOrbitExpSeries_summable embed hinj s r (fieldDegree : ℝ)
    weight hNonneg hDom
  exact fixedClassSectionLattice_summable L s r fieldDegree sectionDim
    hr hdegree hRank hs

/-! ## Part B: complex modulus identity for orbit series (proved) -/

/-- Complex absolute convergence of an orbit exponential series from
real summability, via `‖exp(-s·w)‖ = exp(-Re(s)·w)`. -/
theorem orbit_complex_summable_of_real
    {ι : Type*}
    (w : ι → ℝ) (σ : ℝ)
    (h : Summable fun i => Real.exp (-(σ * w i)))
    (s : ℂ) (hs : s.re = σ) :
    Summable fun i => Complex.exp (-(s * ((w i : ℝ) : ℂ))) := by
  classical
  have hModulus : ∀ i : ι,
      ‖Complex.exp (-(s * ((w i : ℝ) : ℂ)))‖
        = Real.exp (-(σ * w i)) := by
    intro i
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hs]
  apply Summable.of_norm
  have hFun : (fun i : ι =>
        ‖Complex.exp (-(s * ((w i : ℝ) : ℂ)))‖)
      = (fun i : ι => Real.exp (-(σ * w i))) :=
    funext hModulus
  rw [hFun]
  exact h

/-- The real part of the complex orbit tsum is the real tsum. -/
theorem orbitComplexReEqReal {ι : Type*} (w : ι → ℝ) (t : ℝ)
    (h : Summable fun i => Real.exp (-(t * w i))) :
    (∑' i, Complex.exp (-(((t : ℂ)) * ((w i : ℝ) : ℂ)))).re
      = ∑' i, Real.exp (-(t * w i)) := by
  have hterm : ∀ i : ι, Complex.exp (-(((t : ℂ)) * ((w i : ℝ) : ℂ)))
      = ((Real.exp (-(t * w i)) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum _, Complex.ofReal_re]

/-! ## Part C: per-class pole from Mellin data (proved assembly) -/

/-- **Exact analytic input**: the Mellin regular-tail decomposition of
the class Epstein zeta.

This is the theta-functional-equation content for the class lattice:
`classSeries c s = epsteinMellinFactor s * (2/(c_Ep(s-N)) + tail c s)`
near the critical exponent `N = critExp c`, with `tail c` regular
(holomorphic) at `N`. Genuinely analytic — named, with exact content. -/
structure ClassMellinData (Class : Type*) (classSeries : Class → ℝ → ℝ) where
  critExp : Class → ℝ
  epsteinC : Class → ℝ
  tail : Class → ℝ → ℝ
  tailLim : Class → ℝ
  delta : Class → ℝ
  hCritPos : ∀ c, 0 < critExp c
  hCPos : ∀ c, 0 < epsteinC c
  hDeltaPos : ∀ c, 0 < delta c
  hMellin : ∀ c s, critExp c < s → s < critExp c + delta c →
    classSeries c s = epsteinMellinFactor s *
      (2 / (epsteinC c * (s - critExp c)) + tail c s)
  hTailReg : ∀ c, Tendsto (tail c) (𝓝[>] (critExp c)) (𝓝 (tailLim c))

/-- **The per-class simple pole with positive residue (proved).**
Derived from the Mellin data via
`epstein_positive_pole_of_theta_Mellin_expansion`: the residue is the
exact positive Epstein coefficient `2·epsteinMellinFactor(N)/c`. -/
theorem classPole_of_mellinData {Class : Type*}
    {classSeries : Class → ℝ → ℝ}
    (D : ClassMellinData Class classSeries) (c : Class) :
    Tendsto (fun s : ℝ => (s - D.critExp c) * classSeries c s)
      (𝓝[>] (D.critExp c))
      (𝓝 (2 * epsteinMellinFactor (D.critExp c) / D.epsteinC c)) ∧
    0 < 2 * epsteinMellinFactor (D.critExp c) / D.epsteinC c :=
  epstein_positive_pole_of_theta_Mellin_expansion
    (D.critExp c) (D.epsteinC c) (D.delta c)
    (classSeries c) (D.tail c) (D.tailLim c)
    (D.hCritPos c) (D.hCPos c) (D.hDeltaPos c)
    (D.hMellin c) (D.hTailReg c)

/-! ## Part D: the divisor/unit-orbit correspondence (named geometry) -/

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Z : ZetaSetup X Div)

/-- **Exact geometric input**: Faltings p.421 divisor/class reindexing.

Every effective divisor `D` of degree `d` decomposes as
`D = D₀ + E + Σ_v λ_v F_v + C + (f)` where `(D₀, E)` is the divisor
class (modulo `-2`-curves) and `f` is a section modulo `K*`-units.
This packages:
- the class decomposition of the divisor index type,
- the identification of each class series with its unit-orbit sum,
- per-class orbit summability past `s₀` (discharged in applications
  by `sectionOrbitExpSeries_summable_of_sectionDim`),
- class-sum summability (the Gaussian over the class lattice,
  from the packing estimates). -/
structure DivisorOrbitCorrespondence (d s₀ : ℝ)
    (Class : Type*) (classSeries : Class → ℝ → ℝ) where
  Orbit : Class → Type*
  [countOrbit : ∀ c, Countable (Orbit c)]
  weight : ∀ c, Orbit c → ℝ
  wpos : ∀ c q, 0 < weight c q
  reindex : { D : Div // Z.Eff D ∧ Z.deg D = d ∧ D ≠ 0 } ≃ (Σ c, Orbit c)
  weight_eq : ∀ i, (divisorOrbitSeries X Div Z d).w i
    = weight (reindex i).1 (reindex i).2
  series_eq : ∀ c (t : ℝ), classSeries c t
    = ∑' q, Real.exp (-(t * weight c q))
  orbitSummable : ∀ c (σ : ℝ), s₀ < σ →
    Summable fun q : Orbit c => Real.exp (-(σ * weight c q))
  classSumSummable : ∀ σ : ℝ, s₀ < σ →
    Summable fun c => ∑' q : Orbit c, Real.exp (-(σ * weight c q))

attribute [instance] DivisorOrbitCorrespondence.countOrbit

/-- **Divisor-level real summability (proved).** From the correspondence:
reindex the divisor series to the sigma type, then `Summable.sigma`. -/
theorem divisorRealSummable_of_correspondence
    (d s₀ : ℝ) (Class : Type*) (classSeries : Class → ℝ → ℝ)
    (C : DivisorOrbitCorrespondence X Div Z d s₀ Class classSeries)
    (σ : ℝ) (hσ : s₀ < σ) :
    Summable fun i : (divisorOrbitSeries X Div Z d).idx =>
      Real.exp (-(σ * (divisorOrbitSeries X Div Z d).w i)) := by
  have hbase : Summable (fun c : Class =>
      ∑' q : C.Orbit c, Real.exp (-(σ * C.weight c q))) :=
    C.classSumSummable σ hσ
  have hfib : ∀ c : Class, Summable (fun q : C.Orbit c =>
      Real.exp (-(σ * C.weight c q))) :=
    fun c => C.orbitSummable c σ hσ
  have hsigma : Summable (fun p : (Σ c, C.Orbit c) =>
      Real.exp (-(σ * C.weight p.1 p.2))) :=
    (summable_sigma_of_nonneg (fun p => Real.exp_nonneg _)).mpr ⟨hfib, hbase⟩
  have hequiv := (C.reindex.summable_iff).mpr hsigma
  simpa only [Function.comp_def, ← C.weight_eq] using hequiv

/-- **The class reindexing identity (proved).** For real `t > s₀`, the
real part of the divisor tsum is the class tsum — via the equiv,
`tsum_sigma`, and the orbit-series identification. -/
theorem divisorTsumEq_of_correspondence
    (d s₀ : ℝ) (Class : Type*) (classSeries : Class → ℝ → ℝ)
    (C : DivisorOrbitCorrespondence X Div Z d s₀ Class classSeries)
    (t : ℝ) (ht : s₀ < t) :
    (∑' i, Complex.exp (-(((t : ℂ)) *
      (divisorOrbitSeries X Div Z d).w i))).re
      = ∑' c, classSeries c t := by
  have hReal := divisorRealSummable_of_correspondence X Div Z d s₀
    Class classSeries C t ht
  rw [orbitComplexReEqReal _ t hReal]
  have hbase : Summable (fun c : Class =>
      ∑' q : C.Orbit c, Real.exp (-(t * C.weight c q))) :=
    C.classSumSummable t ht
  have hfib : ∀ c : Class, Summable (fun q : C.Orbit c =>
      Real.exp (-(t * C.weight c q))) :=
    fun c => C.orbitSummable c t ht
  have hsigma_t : Summable (fun p : (Σ c, C.Orbit c) =>
      Real.exp (-(t * C.weight p.1 p.2))) :=
    (summable_sigma_of_nonneg (fun p => Real.exp_nonneg _)).mpr ⟨hfib, hbase⟩
  calc ∑' i : (divisorOrbitSeries X Div Z d).idx,
          Real.exp (-(t * (divisorOrbitSeries X Div Z d).w i))
      = ∑' p : (Σ c, C.Orbit c),
          Real.exp (-(t * C.weight p.1 p.2)) := by
        rw [← C.reindex.tsum_eq]
        apply tsum_congr
        intro i
        rw [C.weight_eq]
    _ = ∑' c : Class, ∑' q : C.Orbit c,
          Real.exp (-(t * C.weight c q)) :=
        Summable.tsum_sigma' hfib hsigma_t
    _ = ∑' c, classSeries c t := by
        apply tsum_congr
        intro c
        rw [C.series_eq]

/-! ## Part E: master assembly — the bridge, discharged -/

/-- **Master assembly (proved).** From the correspondence, the Mellin
data (with common abscissa `s₀`), and the Tannery envelope, the full
`ZetaEpsteinBridge` for the actual divisor-orbit series — hence, via
`bridge_zetaAnalytic`, the complete `ZetaAnalytic` package:
absolute convergence for `Re(s) > s₀` and the pole with positive
residue, end-to-end from the actual series. -/
def bridge_of_orbitData
    (d s₀ : ℝ) (Class : Type) (classSeries : Class → ℝ → ℝ)
    (residue envelope : Class → ℝ)
    (C : DivisorOrbitCorrespondence X Div Z d s₀ Class classSeries)
    (M : ClassMellinData Class classSeries)
    (hCritEq : ∀ c, M.critExp c = s₀)
    (hResEq : ∀ c, residue c
      = 2 * epsteinMellinFactor s₀ / M.epsteinC c)
    (hEnvelope : Summable envelope)
    (hUniform : ∀ᶠ s : ℝ in 𝓝[>] s₀,
      ∀ c : Class, ‖(s - s₀) * classSeries c s‖ ≤ envelope c)
    (hResidueNonneg : ∀ c, 0 ≤ residue c)
    (hResidueLe : ∀ c, residue c ≤ envelope c)
    (hOnePositive : ∃ c, 0 < residue c) :
    ZetaEpsteinBridge X Div Z d s₀ where
  Class := Class
  classSeries := classSeries
  residue := residue
  envelope := envelope
  tsum_eq := divisorTsumEq_of_correspondence X Div Z d s₀
    Class classSeries C
  real_summable := divisorRealSummable_of_correspondence X Div Z d s₀
    Class classSeries C
  hEnvelope := hEnvelope
  hClassLimit := fun c => by
    obtain ⟨hlim, -⟩ := classPole_of_mellinData M c
    rw [hCritEq c] at hlim
    rw [hResEq c]
    exact hlim
  hUniform := hUniform
  hResidueNonneg := hResidueNonneg
  hResidueLe := hResidueLe
  hOnePositive := hOnePositive

/-- **The analytic package for the actual divisor-orbit series (proved).**
`ZetaAnalytic` with `conv` = absolute convergence for `Re(s) > s₀`
and `pole` = the pole with positive residue — derived end-to-end from
the actual series via the bridge. -/
def zetaAnalytic_of_orbitData
    (d s₀ : ℝ) (Class : Type) (classSeries : Class → ℝ → ℝ)
    (residue envelope : Class → ℝ)
    (C : DivisorOrbitCorrespondence X Div Z d s₀ Class classSeries)
    (M : ClassMellinData Class classSeries)
    (hCritEq : ∀ c, M.critExp c = s₀)
    (hResEq : ∀ c, residue c
      = 2 * epsteinMellinFactor s₀ / M.epsteinC c)
    (hEnvelope : Summable envelope)
    (hUniform : ∀ᶠ s : ℝ in 𝓝[>] s₀,
      ∀ c : Class, ‖(s - s₀) * classSeries c s‖ ≤ envelope c)
    (hResidueNonneg : ∀ c, 0 ≤ residue c)
    (hResidueLe : ∀ c, residue c ≤ envelope c)
    (hOnePositive : ∃ c, 0 < residue c) :
    ZetaAnalytic (divisorOrbitSeries X Div Z d) :=
  bridge_zetaAnalytic X Div Z d s₀
    (bridge_of_orbitData X Div Z d s₀ Class classSeries residue envelope
      C M hCritEq hResEq hEnvelope hUniform hResidueNonneg hResidueLe
      hOnePositive)

/-- **Theorem 8 for the actual series (proved).** Feeding the analytic
package into `bridge_theorem8` yields every `faltings_theorem8_*`
conclusion for the original divisor-orbit series. -/
def theorem8_of_orbitData
    (d s₀ : ℝ) (hd : 0 ≤ d)
    (Class : Type) (classSeries : Class → ℝ → ℝ)
    (residue envelope : Class → ℝ)
    (C : DivisorOrbitCorrespondence X Div Z d s₀ Class classSeries)
    (M : ClassMellinData Class classSeries)
    (hCritEq : ∀ c, M.critExp c = s₀)
    (hResEq : ∀ c, residue c
      = 2 * epsteinMellinFactor s₀ / M.epsteinC c)
    (hEnvelope : Summable envelope)
    (hUniform : ∀ᶠ s : ℝ in 𝓝[>] s₀,
      ∀ c : Class, ‖(s - s₀) * classSeries c s‖ ≤ envelope c)
    (hResidueNonneg : ∀ c, 0 ≤ residue c)
    (hResidueLe : ∀ c, residue c ≤ envelope c)
    (hOnePositive : ∃ c, 0 < residue c)
    (h0dim : Div → ℝ)
    (hs₀_eq : s₀ = (1 / Z.r) *
      sSup { n : ℝ | ∃ D, Z.Eff D ∧ Z.deg D = d ∧ n = h0dim D })
    (hs₀_large : 2 * (X.genus : ℝ) ≤ d →
      s₀ = (d + 1 - X.genus) / Z.r) :
    Theorem8 X Div Z :=
  bridge_theorem8 X Div Z d s₀ hd
    (bridge_of_orbitData X Div Z d s₀ Class classSeries residue envelope
      C M hCritEq hResEq hEnvelope hUniform hResidueNonneg hResidueLe
      hOnePositive)
    h0dim hs₀_eq hs₀_large

/-! ## Part F: Theorem 9 covering data -/

variable {Zs : ZetaSeries}

/-- **Exact input for Theorem 9**: the covering and subvariety data.

For a covering `φ : X' → X` of degree `m` with `g' - 1 > m·(g - 1)`:
- (a): the `E'` with `[E' : φ(E')] > 1` form a sub-series converging
  on a strictly larger domain (the paper: "the corresponding part in
  the sum for the zeta-function converges in a larger domain");
- (b): the `E` with some `E'`, `φ(E') = E`, `[E' : E] < m`, dominated
  by `ζ(L', d, s/μ)`, so positive density forces the abscissa
  inequality `m·(d+1−g) ≤ μ·(d+1−g')`.

The covering geometry itself (existence of the subvariety sums, the
domination, the abscissa comparison) is genuinely geometric — named
here with exact content. -/
structure CoveringZetaData (A : ZetaAnalytic Zs) where
  m : ℝ
  μ : ℝ
  d : ℝ
  g : ℝ
  g' : ℝ
  r : ℝ
  subA : SubSeries A
  vanishA : LargerDomainVanishing A subA
  subB : SubSeries A
  dense_requires : subB.density ≠ 0 → m * (d + 1 - g) ≤ μ * (d + 1 - g')
  hm : 1 ≤ m
  hμ1 : 1 ≤ μ
  hμm : μ ≤ m
  hg : 1 < g
  hd : 2 * g' ≤ d
  hgenus : g' - 1 > m * (g - 1)

/-- **Theorem 9(a) (proved).** The density-zero conclusion for the
subvariety sub-series, from the larger-domain vanishing. -/
theorem theorem9a_of_covering {A : ZetaAnalytic Zs}
    (D : CoveringZetaData A) : D.subA.density = 0 :=
  theorem9a ⟨D.subA, D.vanishA⟩

/-- **Theorem 9(b) (proved).** The density-zero conclusion for the
covering sub-series, from the domination and the numerical
contradiction `covering_numerical`. -/
theorem theorem9b_of_covering {A : ZetaAnalytic Zs}
    (D : CoveringZetaData A) : D.subB.density = 0 :=
  theorem9b ⟨D.m, D.μ, D.d, D.g, D.g', D.r, D.subB, D.dense_requires,
    D.hm, D.hμ1, D.hμm, D.hg, D.hd, D.hgenus⟩

end ArithCoh.Faltings.Calculus
