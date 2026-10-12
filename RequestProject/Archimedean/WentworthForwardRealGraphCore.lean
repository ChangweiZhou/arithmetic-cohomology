module

public import RequestProject.Archimedean.WentworthCircleAbsDRealProjection

set_option autoImplicit false

/-!
# Wentworth §3 — true real-Haar finite Fourier graph core for |D|

This is a FORWARD proof slice on the merged branch. The original geometric
exterior operator has already been embedded in the bounded perturbation of
the complete signed Haar Fourier |D|, but the reverse graph inclusion remains.

We prove, using the actual signed Haar Fourier Hilbert basis and its REAL
projection, that real finite Fourier combinations are a graph core for
|D| restricted to genuine real-valued boundary inputs.

This is not an unjustified L²-density-to-H¹ step: the value and
|D|-image Fourier series are summed JOINTLY in H × H.

To transfer this to the ORIGINAL compact-exterior DtN, it is still
necessary to construct harmonic exterior lifts of all real cosine/sine
modes in its ORIGINAL smooth domain; those lifts are not assumed here
and the theorem does not claim geometric essential self-adjointness.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open Filter
open scoped Topology

/-- A real-valued TRUE signed Fourier mode graph pair.
The projected coefficient c is complex; the resulting pair is
real because the real-part map is the genuine real Haar projection. -/
def realFourierGraphPair (n : ℤ) (c : ℂ) : H × H :=
  (realPartH (c • mode n),
    realPartH (c • ((frequency n : ℂ) • mode n)))

/-- The real-linear span of finite REAL Fourier graph terms.
It is a subset of the original COMPLEX Fourier graph, viewed over R. -/
def realFourierGraphSpan : Submodule ℝ (H × H) :=
  Submodule.span ℝ (Set.range (fun nc : ℤ × ℂ =>
    realFourierGraphPair nc.1 nc.2))

/-- Each generator is an actual pair of the closed maximal |D| graph. -/
theorem realFourierGraphPair_mem_absDGraph (n : ℤ) (c : ℂ) :
    realFourierGraphPair n c ∈ absDGraph :=
  realPartH_signedFourierTerm_mem_absDGraph c n

/-- The real span of projected signed Fourier mode pairs is dense
in the maximal real domain graph, in the **joint H×H norm**.

The graph density follows from simultaneous convergence of the true
two-sided boundary Fourier expansion and its |D| transform. -/
theorem realFourierGraphSpan_closure_contains_projected_absD
    (f : absDDomain) :
    (realPartH f.val, realPartH (absD f)) ∈
      closure (realFourierGraphSpan : Set (H × H)) := by
  let g : ℤ → H × H := fun n =>
    realFourierGraphPair n (coeff f.val n)
  have hValue :
      HasSum (fun n : ℤ => realPartH (coeff f.val n • mode n))
        (realPartH f.val) :=
    realPartH.hasSum (hasSum_boundary_modes f.val)
  have hNormalBase :
      HasSum (fun n : ℤ =>
        coeff f.val n • ((frequency n : ℂ) • mode n))
        (absD f) := by
    convert hasSum_boundary_modes (absD f) using 1
    funext n
    rw [coeff_absD, smul_smul, mul_comm]
  have hNormal :
      HasSum (fun n : ℤ =>
        realPartH (coeff f.val n • ((frequency n : ℂ) • mode n)))
        (realPartH (absD f)) :=
    realPartH.hasSum hNormalBase
  have hSum :
      HasSum g (realPartH f.val, realPartH (absD f)) := by
    change HasSum (fun n : ℤ =>
      (realPartH (coeff f.val n • mode n),
       realPartH (coeff f.val n • ((frequency n : ℂ) • mode n))))
      (realPartH f.val, realPartH (absD f))
    exact hValue.prodMk hNormal
  have hTerm (n : ℤ) : g n ∈ realFourierGraphSpan := by
    apply Submodule.subset_span
    exact ⟨(n, coeff f.val n), rfl⟩
  have hFinite (s : Finset ℤ) :
      (∑ n ∈ s, g n) ∈ realFourierGraphSpan :=
    realFourierGraphSpan.sum_mem (fun n _ => hTerm n)
  have hNear : ∀ᶠ s : Finset ℤ in atTop,
      (∑ n ∈ s, g n) ∈
        closure (realFourierGraphSpan : Set (H × H)) :=
    Filter.Eventually.of_forall (fun s =>
      subset_closure (hFinite s))
  exact isClosed_closure.mem_of_tendsto
    (show Tendsto (fun s : Finset ℤ => ∑ n ∈ s, g n)
      atTop (nhds (realPartH f.val, realPartH (absD f))) from hSum)
    hNear

/-- In particular, the exact real-valued maximal |D| graph lies
in the closure of the TRUE projected Fourier-polynomial graph.

This is the finite graph core the geometric DtN agent needs to lift;
it uses the original real-valued Haar subspace, not a fabricated
real-only Fourier basis. -/
theorem realFourierGraphSpan_closure_contains_real_absD
    (f : absDDomain) (hf : f.val ∈ realBoundarySubspace) :
    (f.val, absD f) ∈
      closure (realFourierGraphSpan : Set (H × H)) := by
  have hInput : realPartH f.val = f.val :=
    (mem_realBoundarySubspace_iff f.val).mp hf
  have hOutput : realPartH (absD f) = absD f :=
    (mem_realBoundarySubspace_iff (absD f)).mp
      (absD_mem_realBoundarySubspace f hf)
  simpa only [hInput, hOutput] using
    realFourierGraphSpan_closure_contains_projected_absD f

end ArithCoh.Archimedean.WentworthCircle
end
