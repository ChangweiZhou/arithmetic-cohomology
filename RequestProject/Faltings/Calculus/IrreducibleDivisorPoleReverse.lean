module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Faltings 1984, printed p.423: recover irreducible divisor pole

Following Theorem 8, the paper notes a product decomposition of the
full degree-d positive-divisor series into a degree-zero vertical factor
and a flat divisor series. The reducible flat part contributes no
leading singularity; hence the irreducible flat series has the same
positive simple pole and infinitely many irreducibles.

We isolate the nontrivial analytic consequence exactly. The theorem
does NOT assume an irreducible pole. Inputs:
 (1) Theorem 8's full zeta positive residue rho;
 (2) a finite, positive limit of the degree-zero vertical factor;
 (3) the reducible series has zero *renormalized* limit, proved
     earlier from a strict convergence abscissa;
 (4) the genuine Euler-product-like decomposition of effective
     arithmetic divisors.

The latter two are original geometric/analytic obligations, not
hypotheses about the desired irreducible pole itself.

Additionally a second theorem proves that a positive simple pole of
a series of positive exponential weights forces its indexing set to
be infinite; this is NOT assumed and uses genuine continuity of a
finite sum. All of these remain unverified Lean WIP until compiled.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- From full zeta positive residue, its vertical factor and a
negligible reducible series, derive (rather than assume) the positive
residue of the irreducible divisor series.

The factorization is kept as the source's specific combinatorial
input; its construction on Finsupp effective arithmetic divisors is
the still-open previous §8 step. -/
theorem irreducible_series_positive_pole_of_factorization
    (Z Zzero Zirreducible Zreducible : ℝ → ℝ)
    (sigma rho zzero : ℝ)
    (hrho : 0 < rho) (hzzero : 0 < zzero)
    (hTotal : Tendsto (fun s => (s - sigma) * Z s)
      (𝓝[>] sigma) (𝓝 rho))
    (hZeroFactor : Tendsto Zzero (𝓝[>] sigma) (𝓝 zzero))
    (hReducible : Tendsto (fun s =>
      (s - sigma) * Zreducible s) (𝓝[>] sigma) (𝓝 0))
    (hDecomposition : ∀ᶠ s in (𝓝[>] sigma),
      Z s = Zzero s * (Zirreducible s + Zreducible s)) :
    Tendsto (fun s => (s - sigma) * Zirreducible s)
      (𝓝[>] sigma) (𝓝 (rho / zzero)) ∧ 0 < rho / zzero := by
  have hZeroPositive : ∀ᶠ s in (𝓝[>] sigma), 0 < Zzero s :=
    hZeroFactor.eventually (isOpen_Ioi.mem_nhds hzzero)
  have hQuotient :
      Tendsto (fun s => (s - sigma) * Z s / Zzero s)
        (𝓝[>] sigma) (𝓝 (rho / zzero)) :=
    hTotal.div hZeroFactor (ne_of_gt hzzero)
  have hDifference :
      Tendsto (fun s =>
        (s - sigma) * Z s / Zzero s -
          (s - sigma) * Zreducible s)
        (𝓝[>] sigma) (𝓝 (rho / zzero)) := by
    convert hQuotient.sub hReducible using 1 <;> simp
  have hComparison : (fun s =>
      (s - sigma) * Zirreducible s) =ᶠ[𝓝[>] sigma]
      (fun s => (s - sigma) * Z s / Zzero s -
          (s - sigma) * Zreducible s) := by
    filter_upwards [hZeroPositive, hDecomposition] with s hPos hFactor
    rw [hFactor]
    field_simp [ne_of_gt hPos] <;> ring
  exact ⟨hDifference.congr' hComparison.symm, div_pos hrho hzzero⟩

/-- A positive residue at a finite pole is incompatible with a finite
set of irreducible divisors. If the divisor set were finite, its
exponential series would be a continuous finite sum, and multiplication
by (s-sigma) would force a zero residue. -/
theorem infinitely_many_irreducibles_of_positive_pole
    {Irred : Type*} (height : Irred → ℝ) (sigma rho : ℝ)
    (hrho : 0 < rho)
    (hPole : Tendsto (fun s : ℝ =>
      (s - sigma) * (∑' E : Irred,
        Real.exp (-s * height E)))
      (𝓝[>] sigma) (𝓝 rho)) :
    Infinite Irred := by
  classical
  by_contra hNotInfinite
  haveI : Finite Irred := Finite.of_not_infinite hNotInfinite
  letI : Fintype Irred := Fintype.ofFinite Irred
  have hSeriesContinuous : Continuous
      (fun s : ℝ => ∑ E : Irred, Real.exp (-s * height E)) := by
    fun_prop
  have hId : Tendsto (fun s : ℝ => s)
      (𝓝[>] sigma) (𝓝 sigma) :=
    (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 sigma) (𝓝 sigma)).mono_left
      nhdsWithin_le_nhds
  have hShift : Tendsto (fun s : ℝ => s - sigma)
      (𝓝[>] sigma) (𝓝 0) := by
    convert hId.sub tendsto_const_nhds using 1 <;> simp
  have hFiniteSeries : Tendsto
      (fun s : ℝ => ∑ E : Irred, Real.exp (-s * height E))
      (𝓝[>] sigma)
      (𝓝 (∑ E : Irred, Real.exp (-sigma * height E))) :=
    hSeriesContinuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hZero :
      Tendsto (fun s : ℝ => (s - sigma) *
        (∑ E : Irred, Real.exp (-s * height E)))
        (𝓝[>] sigma) (𝓝 0) := by
    convert hShift.mul hFiniteSeries using 1 <;> simp
  have hPoleFinite :
      Tendsto (fun s : ℝ => (s - sigma) *
        (∑ E : Irred, Real.exp (-s * height E)))
        (𝓝[>] sigma) (𝓝 rho) := by
    simpa only [tsum_fintype] using hPole
  have hContradiction : rho = 0 :=
    tendsto_nhds_unique hPoleFinite hZero
  exact (ne_of_gt hrho) hContradiction

end ArithCoh.Faltings.Calculus
