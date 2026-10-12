module

public import RequestProject.Archimedean.WentworthForwardRealGraphCore
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

set_option autoImplicit false

/-!
# The real signed Fourier H¹ graph core needs only TWO mode lifts per frequency

For a closed real-linear target graph G and a continuous real-linear
map Φ out of the genuine signed Haar value/|D| graph, it suffices
to check Φ on the original cosine and sine graph pairs.  The full
H¹ graph claim follows by *joint* Fourier-value/|D| convergence.

The target can be the minimal closed graph of an ORIGINAL geometric
Dirichlet-to-Neumann operator; this theorem does not assert that the
individual geometric cosine/sine lifts exist.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open ArithCoh.Archimedean.WentworthCollar
open Set
open scoped Topology

/-- Genuine real cosine-mode graph pair of the complete signed Haar |D|. -/
def realCosGraphPair (n : ℤ) : H × H :=
  (modePartH Complex.reCLM n,
   (frequency n : ℂ) • modePartH Complex.reCLM n)

/-- Genuine real sine-mode graph pair of the complete signed Haar |D|. -/
def realSinGraphPair (n : ℤ) : H × H :=
  (modePartH Complex.imCLM n,
   (frequency n : ℂ) • modePartH Complex.imCLM n)

/-- Every projected signed mode graph pair is a REAL combination of
exactly the cosine and sine graph pairs. The same combination holds
in both slots, including the actual |n| in the second slot. -/
theorem realFourierGraphPair_eq_cos_sub_sin (n : ℤ) (c : ℂ) :
    realFourierGraphPair n c =
      c.re • realCosGraphPair n - c.im • realSinGraphPair n := by
  apply Prod.ext
  · change realPartH (c • mode n) =
      c.re • modePartH Complex.reCLM n -
        c.im • modePartH Complex.imCLM n
    exact realPartH_smul_mode c n
  · change realPartH (c • ((frequency n : ℂ) • mode n)) =
      c.re • ((frequency n : ℂ) • modePartH Complex.reCLM n) -
        c.im • ((frequency n : ℂ) • modePartH Complex.imCLM n)
    calc
      _ = (frequency n : ℂ) • realPartH (c • mode n) :=
        realPartH_smul_absD_mode c n
      _ = _ := by
        rw [realPartH_smul_mode, smul_sub,
          smul_comm (frequency n : ℂ) c.re,
          smul_comm (frequency n : ℂ) c.im]

/-- GENERAL closed-graph core criterion. It converts two physical
real-mode lifts at each signed integer frequency into the *entire*
real maximal Fourier H¹ graph, with joint convergence of both slots.

The proof uses the actual two-sided Fourier Hilbert basis and its
previously proved real graph-density theorem; no L²-to-H¹ shortcut. -/
theorem two_mode_lifts_imply_full_real_absD_graph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Submodule ℝ W) (hG : IsClosed (G : Set W))
    (Φ : (H × H) →L[ℝ] W)
    (hCos : ∀ n : ℤ, Φ (realCosGraphPair n) ∈ G)
    (hSin : ∀ n : ℤ, Φ (realSinGraphPair n) ∈ G)
    (v : absDDomain) (hv : v.val ∈ realBoundarySubspace) :
    Φ (v.val, absD v) ∈ G := by
  let R : Submodule ℝ (H × H) := G.comap Φ.toLinearMap
  have hSpan : realFourierGraphSpan ≤ R := by
    apply Submodule.span_le.mpr
    rintro p ⟨⟨n, c⟩, rfl⟩
    change Φ (realFourierGraphPair n c) ∈ G
    rw [realFourierGraphPair_eq_cos_sub_sin, map_sub, map_smul, map_smul]
    exact G.sub_mem
      (G.smul_mem c.re (hCos n)) (G.smul_mem c.im (hSin n))
  have hRClosed : IsClosed (R : Set (H × H)) :=
    hG.preimage Φ.continuous
  have hClosure :
      closure (realFourierGraphSpan : Set (H × H)) ⊆ (R : Set (H × H)) :=
    closure_minimal (fun p hp => hSpan hp) hRClosed
  exact hClosure (realFourierGraphSpan_closure_contains_real_absD v hv)

end ArithCoh.Archimedean.WentworthCircle
end
