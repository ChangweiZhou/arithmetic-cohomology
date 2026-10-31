module

public import RequestProject.Faltings.Calculus.DivisorZetaMellinPoleCoefficient
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: convert Epstein pole to the ORIGINAL s-variable

For a genuine nonzero real section lattice of Z-rank N over a
number field K of degree k, Faltings's full-vector comparison has
exponent p=s*r*k, where r=deg L. The critical abscissa is
sigma=N/(r*k). When N=k*h⁰, this is h⁰/r.

A TRUE Epstein pole with normalized residue
  2*pi^(N/2)/(c*Gamma(N/2))
in p therefore becomes, in Faltings's parameter s,
  2*pi^(N/2)/(r*k*c*Gamma(N/2)),
i.e. DIVISION by r*k is required. Forgetting that factor would
corrupt the original source constants.

This module DERIVES the right-hand limit after the positive
change of variables; no new zeta pole or residue is assumed.
The input `hEpsteinPole` is supplied by the separately derived
theta-Mellin producer, once its actual Mellin-integral predecessors
are proved. The original O_K-unit quotient still requires its
own orbit/covolume normalization; a full-lattice residue must
NOT be used as the Green divisor-series residue without the
explicit quotient/error comparison.

WIP, uncompiled.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- Source field-degree cancellation in the critical abscissa,
proved without assuming the desired equality as an external field. -/
theorem arithmetic_class_critical_abscissa
    (n r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (n*k)/(r*k) = n/r := by
  field_simp [ne_of_gt hr, ne_of_gt hk]
  ring

/-- A true positive Epstein simple right-hand pole gives its
exact reparametrized pole, including the factor 1/(r*k).
This DOES NOT identify Green weights with Epstein weights. -/
theorem epstein_pole_rescaled_to_arithmetic_parameter
    (N r k rho : ℝ) (hr : 0 < r) (hk : 0 < k)
    (hrho : 0 < rho) (Z : ℝ → ℝ)
    (hPole : Tendsto (fun p : ℝ => (p-N)*Z p)
      (𝓝[>] N) (𝓝 rho)) :
    Tendsto (fun s : ℝ =>
      (s-N/(r*k))*Z ((r*k)*s))
      (𝓝[>] (N/(r*k))) (𝓝 (rho/(r*k))) ∧
      0 < rho/(r*k) := by
  have hRk : 0 < r*k := mul_pos hr hk
  have hAt : (r*k)*(N/(r*k)) = N := by
    field_simp [ne_of_gt hRk]
  have hMap : Tendsto (fun s : ℝ => (r*k)*s)
      (𝓝[>] (N/(r*k))) (𝓝[>] N) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh :=
        (tendsto_id : Tendsto (fun s : ℝ => s)
          (𝓝 (N/(r*k))) (𝓝 (N/(r*k)))).const_mul (r*k)
      simpa only [hAt] using hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change N/(r*k) < s at hs
      change N < (r*k)*s
      nlinarith [mul_lt_mul_of_pos_left hs hRk]
  have hComposed := hPole.comp hMap
  have hDiv : Tendsto (fun s : ℝ =>
      ((r*k)*s-N)*Z ((r*k)*s)/(r*k))
      (𝓝[>] (N/(r*k))) (𝓝 (rho/(r*k))) := by
    simpa only [Function.comp_def] using hComposed.div_const (r*k)
  have hEq (s : ℝ) :
      (s-N/(r*k))*Z ((r*k)*s) =
        ((r*k)*s-N)*Z ((r*k)*s)/(r*k) := by
    field_simp [ne_of_gt hRk]
    ring
  exact ⟨by simpa only [hEq] using hDiv,
    div_pos hrho hRk⟩

end ArithCoh.Faltings.Calculus
