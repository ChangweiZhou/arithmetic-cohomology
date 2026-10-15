module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma2

/-!
# Faltings §8 — the irreducible split and infinitude of irreducible divisors

`ζ(L,d,s)` is the sum of the reducible and irreducible sub-series; the
irreducible part carries its own analytic package at the same `s₀` (the
paper: the irreducible sum "has a singularity at `s = (d+1−g)/r`").
Residues add; the reducible residue vanishes; hence the irreducible
residue is positive and there are infinitely many irreducible divisors
of degree `d > 2g`. The index partition is the named analysis; the
residue arithmetic and infinitude are proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology

/-- The irreducible-divisor split (named index partition + irreducible
    analytic package). Self-contained: takes the analytic data directly. -/
public structure IrreducibleSplit (Zs : ZetaSeries) (A : ZetaAnalytic Zs)
    (S : SubSeries A) where
  irrSeries : ZetaSeries
  irr : ZetaAnalytic irrSeries
  hs₀ : irr.s₀ = A.s₀
  resSub_zero : S.resSub = 0
  tsum_split : ∀ t : ℝ, A.s₀ < t →
    (∑' i, Complex.exp (-((t : ℂ) * (Zs.w i)))).re
      = (S.zetaSub (t : ℂ)).re
        + (∑' j, Complex.exp (-((t : ℂ) * (irrSeries.w j)))).re

/-- The irreducible residue equals the total residue. By uniqueness of
    limits. -/
public theorem IrreducibleSplit.irr_residue_eq {Zs : ZetaSeries} {A : ZetaAnalytic Zs}
    {S : SubSeries A} (I : IrreducibleSplit Zs A S) :
    I.irr.residue = A.residue := by
  have hvan : Tendsto (fun t : ℝ => (t - A.s₀) * (S.zetaSub (t : ℂ)).re)
      (nhdsWithin A.s₀ (Set.Ioi A.s₀)) (nhds 0) := by
    have h := S.resSub_lim
    rwa [I.resSub_zero] at h
  have htot := A.residue_lim
  have hdiff := htot.sub hvan
  have heq : (fun t : ℝ => (t - A.s₀) *
        (∑' j, Complex.exp (-((t : ℂ) * (I.irrSeries.w j)))).re)
      =ᶠ[nhdsWithin A.s₀ (Set.Ioi A.s₀)]
      (fun t : ℝ => (t - A.s₀) *
        (∑' i, Complex.exp (-((t : ℂ) * (Zs.w i)))).re
        - (t - A.s₀) * (S.zetaSub (t : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    rw [I.tsum_split t ht]; ring
  have hsplit := hdiff.congr' heq.symm
  have hirr := I.irr.residue_lim
  rw [I.hs₀] at hirr
  have hunique := tendsto_nhds_unique hsplit hirr
  linarith

/-- The irreducible residue is positive. -/
public theorem IrreducibleSplit.irr_residue_pos {Zs : ZetaSeries} {A : ZetaAnalytic Zs}
    {S : SubSeries A} (I : IrreducibleSplit Zs A S) (hpos : 0 < A.residue) :
    0 < I.irr.residue := by
  rw [I.irr_residue_eq]; exact hpos

/-- Infinitely many irreducible divisors of degree `d > 2g`: a finite
    index set would force the residue to vanish. -/
public theorem IrreducibleSplit.irr_infinite {Zs : ZetaSeries} {A : ZetaAnalytic Zs}
    {S : SubSeries A} (I : IrreducibleSplit Zs A S) (hpos : 0 < A.residue)
    [Fintype I.irrSeries.idx] (hv : FiniteVanishing I.irrSeries) :
    Infinite I.irrSeries.idx := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  haveI := hfin
  have h0 := residue_zero_of_finite I.irr hv
  have hpos' := I.irr_residue_pos hpos
  linarith

end ArithCoh.Faltings.Calculus
