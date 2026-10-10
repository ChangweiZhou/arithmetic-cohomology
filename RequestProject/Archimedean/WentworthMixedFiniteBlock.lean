module

public import RequestProject.Archimedean.WentworthInfiniteFourierDomain
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# A genuinely frequency-mixing positive two-mode exterior boundary operator

This is the finite block used to produce an honest INFINITE but
non-Fourier-diagonal harmonic propagation, with the remaining infinitely
many modes retained from the checked disk domain model on main.

The radial Fourier frequencies remain exactly 1 and 2, and the radial
equation is the already kernel-checked harmonic equation for each
frequency. Only the exterior Neumann boundary condition P couples them.

We choose P = [[2, 1], [1, 3]], a concrete positive matrix
  diag(1,2) + [[1,1],[1,1]].
Green positivity is derived by expanding its quadratic form, not assumed.
The finite harmonic inverse is the EXISTING checked Galerkin inverse.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthMixed

open ArithCoh.Archimedean.WentworthHarmonic
open ArithCoh.Archimedean.WentworthFourierDomain

/-- Actual radial frequencies for Fourier modes n=1,2. -/
def blockOmega : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

theorem blockOmega_pos (i : Fin 2) : 0 < blockOmega i := by
  fin_cases i <;> norm_num [blockOmega]

theorem blockOmega_ne (i : Fin 2) : blockOmega i ≠ 0 :=
  ne_of_gt (blockOmega_pos i)

/-- Positive but NONDIAGONAL exterior normal map on two Fourier modes. -/
def coupledP : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun f i := if i = 0 then 2 * f 0 + f 1 else f 0 + 3 * f 1
  map_add' := by
    intro f g
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' := by
    intro c f
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

/-- Cross-frequency coupling is real, not a disguised diagonal operator. -/
theorem coupledP_cross_frequency :
    coupledP (fun i : Fin 2 => if i = 0 then 1 else 0) 1 = 1 := by
  norm_num [coupledP]

/-- Derived Green positivity: <f,Pf> = (f0+f1)^2 + f0^2 + 2*f1^2. -/
theorem coupledP_green :
    GreenPositive (fun f => coupledP f) := by
  intro f
  simp only [GreenPositive, Fin.sum_univ_two] at *
  change 0 ≤ f 0 * (2 * f 0 + f 1) + f 1 * (f 0 + 3 * f 1)
  nlinarith [sq_nonneg (f 0 + f 1), sq_nonneg (f 0), sq_nonneg (f 1)]

/-- Concrete finite mixed-mode harmonic continuation:
all existence/invertibility work reuses the checked finite Galerkin theorem. -/
def blockEquiv (t : ℝ) (ht : 0 ≤ t) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  finiteHarmonicExtensionEquiv blockOmega blockOmega_ne coupledP coupledP_green t ht

def blockForward (t : ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  finiteHarmonicExtensionLinear blockOmega coupledP t

/-- The concrete map underlying the equivalence is the actual finite
harmonic solution, not an unspecified isomorphism. -/
theorem blockEquiv_apply (t : ℝ) (ht : 0 ≤ t)
    (f : Fin 2 → ℝ) :
    blockEquiv t ht f = blockForward t f := rfl

theorem blockForward_blockInverse (t : ℝ) (ht : 0 ≤ t)
    (g : Fin 2 → ℝ) :
    blockForward t ((blockEquiv t ht).symm g) = g := by
  rw [← blockEquiv_apply t ht, (blockEquiv t ht).apply_symm_apply]

theorem blockInverse_blockForward (t : ℝ) (ht : 0 ≤ t)
    (f : Fin 2 → ℝ) :
    (blockEquiv t ht).symm (blockForward t f) = f := by
  rw [← blockEquiv_apply t ht, (blockEquiv t ht).symm_apply_apply]

/-- The block inverse is contractive in actual squared Fourier energy. -/
theorem blockInverse_energy_le (t : ℝ) (ht : 0 ≤ t)
    (g : Fin 2 → ℝ) :
    (∑ i : Fin 2, ((blockEquiv t ht).symm g i)^2) ≤
      ∑ i : Fin 2, (g i)^2 :=
  finiteHarmonicExtensionEquiv_inverse_energy_le
    blockOmega blockOmega_ne coupledP coupledP_green t ht g

end ArithCoh.Archimedean.WentworthMixed

end
