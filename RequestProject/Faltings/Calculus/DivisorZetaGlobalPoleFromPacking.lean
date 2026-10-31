module

public import RequestProject.Faltings.Calculus.DivisorZetaUniformSectionPacking
public import RequestProject.Faltings.Calculus.DivisorZetaGlobalPole
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 Theorem 8, p.422: Tannery WITHOUT a global hUniform

DivisorZetaGlobalPole.lean assumed one summable envelope uniform in
divisor class and right-hand pole parameter. This module instead DERIVES
that hypothesis by reusing the Jensen/packing/shell geometric-series
theorems in DivisorZetaUniformSectionPacking.

No global fixed-class zeta majorant is assumed. The remaining inputs
are lower-level and mathematically distinct:
  1. source classwise right-hand pole limits (p.421), with one
     positive residue;
  2. actual finite dyadic section shells, with a proof that they
     partition the section/unit orbits in each divisor class;
  3. a class-independent lattice packing count for each shell
     (sphere packing from the shortest nonzero vector);
  4. the individual Green-product / unit-balanced Epstein bound
     at the original archimedean normalizations;
  5. the class-independent Gaussian minimum-log-norm estimate
     from Hodge, adjunction and Jensen;
  6. summability of the resulting Gaussian over the actual
     finite-rank Mordell–Weil/arithmetic class lattice.

These are deliberately NOT hidden behind an arbitrary hUniform;
the proof derives hUniform and the residue domination from them.
The argument is conditional on ORIGINAL geometry and cannot yet be
counted as the fully instantiated Theorem 8.

This is a narrow WIP source. It has not been Lean-compiled.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Replace the global Z13 uniform-envelope input with actual section
shell counting and the already proved geometric-series pole factor.

The source-fixed critical exponent is sigma = N/rk where
N is the MAXIMUM real section-lattice rank over arithmetic classes
and rk=r*[K:Q]. We parameterize by t=s-sigma.

The finite-shell bound comes from *pointwise* Epstein comparison +
norm separation and a *finite* packing count. There is no hypothesis
of an upper bound on the class zeta series or on the whole sum
of class residues. -/
theorem global_positive_divisor_pole_of_uniform_section_packing
    {Class : Type*} {Section : Class → Type*}
    (size : Class → ℝ)
    (shell : ∀ c : Class, ℕ → Finset (Section c))
    (weight : ∀ c : Class, ℝ → Section c → ℝ)
    (logNorm : ∀ c : Class, Section c → ℝ)
    (classSeries : Class → ℝ → ℝ)
    (residue : Class → ℝ)
    (sigma N rk delta alpha beta A B : ℝ)
    (hN : 0 ≤ N) (hrk : 0 < rk)
    (hdelta : 0 < delta)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδsmall : rk*delta*Real.log 2 ≤ 1)
    (hClassRank : sigma * rk = N)
    (hWeightsNonneg : ∀ c t f, 0 ≤ weight c t f)
    (hShellCount : ∀ c n,
      ((shell c n).card : ℝ) ≤
        A * Real.exp ((n : ℝ)*N*Real.log 2))
    (hShellLogNorm : ∀ c n f, f ∈ shell c n →
      alpha*(size c)^2-beta+(n : ℝ)*Real.log 2 ≤
        logNorm c f)
    (hEpstein : ∀ c t n f, 0 < t → f ∈ shell c n →
      weight c t f ≤ B * Real.exp (-((sigma+t)*rk)*logNorm c f))
    (hClassByShells : ∀ c s, sigma < s → s < sigma+delta →
      classSeries c s = ∑' n : ℕ, ∑ f ∈ shell c n,
        weight c (s-sigma) f)
    (hClassLimit : ∀ c,
      Tendsto (fun s : ℝ => (s-sigma)*classSeries c s)
        (𝓝[>] sigma) (𝓝 (residue c)))
    (hResidueNonneg : ∀ c, 0 ≤ residue c)
    (hOnePositive : ∃ c, 0 < residue c)
    (hClassGaussian : Summable (fun c : Class =>
      Real.exp (-N*alpha*(size c)^2))) :
    Tendsto (fun s : ℝ =>
      (s-sigma) * (∑' c : Class, classSeries c s))
      (𝓝[>] sigma) (𝓝 (∑' c : Class, residue c)) ∧
      0 < ∑' c : Class, residue c := by
  let C : ℝ := (2*A*B/(rk*Real.log 2)) *
    Real.exp ((N+rk*delta)*beta)
  let envelope : Class → ℝ :=
    fun c => C * Real.exp (-N*alpha*(size c)^2)
  have hEnvelope : Summable envelope :=
    hClassGaussian.mul_left C
  have hLocal : ∀ c s, sigma < s → s < sigma+delta →
      ‖(s-sigma)*classSeries c s‖ ≤ envelope c := by
    intro c s hs hsδ
    let t : ℝ := s-sigma
    have ht : 0 < t := by dsimp [t]; linarith
    have htdelta : t ≤ delta := by dsimp [t]; linarith
    have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hSmall : rk*t*Real.log 2 ≤ 1 := by
      have hle := mul_le_mul_of_nonneg_left htdelta
        (mul_pos hrk hlog).le
      nlinarith [hle, hδsmall]
    let shellMass : ℕ → ℝ := fun n =>
      ∑ f ∈ shell c n, weight c t f
    have hNonneg (n : ℕ) : 0 ≤ shellMass n := by
      dsimp [shellMass]
      exact Finset.sum_nonneg (fun f _ => hWeightsNonneg c t f)
    have hBound (n : ℕ) :
        shellMass n ≤ (A*B) *
          Real.exp (-(N+rk*t)*(alpha*(size c)^2-beta)) *
          Real.exp (-(n : ℝ)*rk*t*Real.log 2) := by
      exact class_dyadic_shell_bound_of_count_and_norm
        (shell c n) (weight c t) (logNorm c)
        n N rk t alpha beta (size c) A B hN hrk ht hA hB
        (hShellCount c n)
        (fun f hf => hShellLogNorm c n f hf)
        (fun f hf => by
          have hq : (sigma+t)*rk = N+rk*t := by
            nlinarith [hClassRank]
          simpa only [hq] using hEpstein c t n f ht hf)
    obtain ⟨hSummable, hPoleBound⟩ :=
      class_series_uniform_gaussian_of_shell_bounds
        shellMass N rk t delta alpha beta (size c) A B
        hN hrk ht htdelta halpha hbeta hA hB hSmall
        hNonneg hBound
    have hClassNonneg : 0 ≤ classSeries c s := by
      rw [hClassByShells c s hs hsδ]
      exact tsum_nonneg (fun n => hNonneg n)
    have hTarget : (s-sigma)*classSeries c s ≤ envelope c := by
      rw [hClassByShells c s hs hsδ]
      simpa only [t, shellMass, envelope, C] using hPoleBound
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) hClassNonneg)]
      using hTarget
  have hUniform : ∀ᶠ s : ℝ in (𝓝[>] sigma),
      ∀ c : Class,
        ‖(s-sigma)*classSeries c s‖ ≤ envelope c := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : sigma < sigma+delta)]
      with s hs
    intro c
    exact hLocal c s hs.1 hs.2
  have hResidueLe : ∀ c : Class, residue c ≤ envelope c := by
    intro c
    have hNormLimit := (hClassLimit c).norm
    have hBound : ‖residue c‖ ≤ envelope c :=
      le_of_tendsto hNormLimit
        (hUniform.mono (fun s hs => hs c))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hResidueNonneg c)]
      using hBound
  exact divisorZeta_global_positive_residue_of_classwise
    classSeries residue envelope sigma
    hEnvelope hClassLimit hUniform hResidueNonneg hResidueLe
    hOnePositive

end ArithCoh.Faltings.Calculus
