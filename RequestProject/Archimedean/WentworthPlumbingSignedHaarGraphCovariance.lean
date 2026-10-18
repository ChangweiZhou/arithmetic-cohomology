module

public import RequestProject.Archimedean.WentworthCircleAbsDRealProjection
public import RequestProject.Archimedean.WentworthCircleAbsDPartialOperator
public import RequestProject.Archimedean.WentworthPlumbingHaarSewingIsometry

set_option autoImplicit false

/-!
# Full original complex Haar H¹ graph covariance under signed mode reversal

The original Fourier |D| is defined on the COMPLETE two-sided
complex probability-Haar L² circle with maximal weighted H¹
domain. The finite Fourier basis is a GRAPH core, not just L² dense.

For any BOUNDED complex-linear boundary map U which sends the
ACTUAL basis vector e_n to a scalar multiple of e_{-n},
we prove from the original full signed Fourier graph expansion
that U preserves the ENTIRE maximal |D| graph and COMMUTES
with |D|, not merely on finite Fourier polynomials.

The conclusion needs no independently assumed H¹ continuity,
Sobolev-domain equivalence, self-adjointness or elliptic theorem.
The one precise remaining sewing-specific input is the basis law
for the ALREADY CONSTRUCTED concrete plumbing Haar isometry
S_phi = composition with theta -> phi-theta, namely
S_phi(e_n) = e_n(phi) e_{-n}. That law holds on the underlying
continuous Fourier functions; lifting it to the L² classes is
the next narrow source step.

This is a graph-theoretic producer, not a construction of the
global two-cap jump. No Lean/lake compilation or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open Filter
open scoped Topology

/-- A bounded operator sending each ORIGINAL signed complex Haar
mode n to an amplitude times the OPPOSITE physical frequency
preserves the full maximal |D| graph in the joint H x H topology.

We use the actual graph Fourier series of the input and its
|D| derivative jointly, so no invalid L²-density-to-H¹
argument is made. The scalar amplitudes need not even be
unitary for this graph-invariance assertion. -/
theorem signedModeReversal_preserves_absDGraph
    (U : H →L[ℂ] H) (phase : ℤ → ℂ)
    (hMode : ∀ n : ℤ,
      U (mode n) = phase n • mode (-n))
    (f : absDDomain) :
    (U f.val, U (absD f)) ∈ absDGraph := by
  let g : ℤ → H × H := fun n =>
    (U (coeff f.val n • mode n),
     U (coeff f.val n • ((frequency n : ℂ) • mode n)))
  have hTerm (n : ℤ) : g n ∈ absDGraphSubmodule := by
    let c : ℂ := coeff f.val n * phase n
    let v : absDDomain := c • ⟨mode (-n), mode_mem_domain (-n)⟩
    have hVal : (v : H) = U (coeff f.val n • mode n) := by
      change c • mode (-n) = U (coeff f.val n • mode n)
      rw [map_smul, hMode n, smul_smul]
      rfl
    have hNormal :
        absD v =
          U (coeff f.val n • ((frequency n : ℂ) • mode n)) := by
      change absD (c • ⟨mode (-n), mode_mem_domain (-n)⟩) = _
      rw [absD_smul, absD_mode, frequency_neg]
      rw [map_smul, map_smul, hMode]
      simp only [smul_smul]
      ring
    change (U (coeff f.val n • mode n),
      U (coeff f.val n • ((frequency n : ℂ) • mode n))) ∈ absDGraph
    exact (absDGraph_iff _).mpr
      ⟨v, Prod.ext hVal.symm hNormal.symm⟩
  have hValue :
      HasSum (fun n : ℤ => U (coeff f.val n • mode n))
        (U f.val) :=
    U.hasSum (hasSum_boundary_modes f.val)
  have hDerivativeSum :
      HasSum (fun n : ℤ =>
        coeff f.val n • ((frequency n : ℂ) • mode n))
        (absD f) := by
    convert hasSum_boundary_modes (absD f) using 1
    funext n
    rw [coeff_absD, smul_smul, mul_comm]
  have hNormal :
      HasSum (fun n : ℤ =>
        U (coeff f.val n • ((frequency n : ℂ) • mode n)))
        (U (absD f)) :=
    U.hasSum hDerivativeSum
  have hBoth : HasSum g (U f.val, U (absD f)) :=
    hValue.prodMk hNormal
  have hFinite (s : Finset ℤ) :
      (∑ n ∈ s, g n) ∈ absDGraphSubmodule :=
    absDGraphSubmodule.sum_mem (fun n _ => hTerm n)
  exact absDGraph_closed.mem_of_tendsto
    (show Tendsto (fun s : Finset ℤ => ∑ n ∈ s, g n)
      atTop (nhds (U f.val, U (absD f))) from hBoth)
    (Filter.Eventually.of_forall hFinite)

/-- In particular mode reversal preserves the ORIGINAL complex
maximal signed-Fourier H¹ domain, with no assumed domain bridge. -/
theorem signedModeReversal_mem_absDDomain
    (U : H →L[ℂ] H) (phase : ℤ → ℂ)
    (hMode : ∀ n : ℤ,
      U (mode n) = phase n • mode (-n))
    (f : absDDomain) :
    U f.val ∈ absDDomain := by
  obtain ⟨v, hv⟩ := (absDGraph_iff _).mp
    (signedModeReversal_preserves_absDGraph U phase hMode f)
  have hx : U f.val = v.val := congrArg Prod.fst hv
  rw [hx]
  exact v.property

/-- Strong unbounded operator covariance:
 the SAME mode-reversal map commutes with the genuine maximal
 |D| on the ENTIRE complex H¹ domain. No model replacement. -/
theorem signedModeReversal_absD_commute
    (U : H →L[ℂ] H) (phase : ℤ → ℂ)
    (hMode : ∀ n : ℤ,
      U (mode n) = phase n • mode (-n))
    (f : absDDomain) :
    absD ⟨U f.val,
      signedModeReversal_mem_absDDomain U phase hMode f⟩ =
    U (absD f) := by
  obtain ⟨v, hv⟩ := (absDGraph_iff _).mp
    (signedModeReversal_preserves_absDGraph U phase hMode f)
  have hx : U f.val = v.val := congrArg Prod.fst hv
  have hy : U (absD f) = absD v := congrArg Prod.snd hv
  have hsub :
      v = ⟨U f.val,
        signedModeReversal_mem_absDDomain U phase hMode f⟩ :=
    Subtype.ext hx.symm
  rw [← hsub]
  exact hy.symm

end ArithCoh.Archimedean.WentworthCircle
end
