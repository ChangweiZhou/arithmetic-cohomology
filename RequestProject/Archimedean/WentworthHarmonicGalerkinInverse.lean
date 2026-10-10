module

public import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: actual finite-dimensional inverse of the Galerkin map

This is not just a norm-bound premise: when the initial Dirichlet-to-Neumann
map P is linear with Green-positive quadratic form, the explicitly constructed
finite Fourier evolution is a linear self-map E_t. The preceding Green-energy
theorem proves it injective. Finite-dimensional rank-nullity then constructs
an *actual inverse*, and its inverse is contractive in the unweighted Fourier
square-sum norm.

The source's infinite-dimensional L² inverse additionally requires completion
and the real geometric harmonic-extension operator, neither addressed here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- Exact finite Fourier harmonic continuation as a real linear endomorphism. -/
def finiteHarmonicExtensionLinear (omega : ι → ℝ)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := fun f i => finiteHarmonicExtension omega (fun x => P x) f i t
  map_add' := by
    intro f g
    ext i
    simp only [finiteHarmonicExtension, finiteHarmonicPosition,
      harmonicModePosition, Pi.add_apply, map_add]
    ring
  map_smul' := by
    intro c f
    ext i
    simp only [finiteHarmonicExtension, finiteHarmonicPosition,
      harmonicModePosition, Pi.smul_apply, smul_eq_mul, map_smul,
      RingHom.id_apply]
    ring

/-- Kernel triviality follows from the proved boundary energy inequality. -/
theorem finiteHarmonicExtensionLinear_injective
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) :
    Function.Injective (finiteHarmonicExtensionLinear omega P t) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf0 : (finiteHarmonicExtensionLinear omega P t) f = 0 :=
    LinearMap.mem_ker.mp hf
  have hfZero : ∀ i : ι,
      finiteHarmonicExtension omega (fun x => P x) f i t = 0 := by
    intro i
    exact congrFun hf0 i
  have hh : Finset.univ.sum (fun i : ι => (f i)^2) ≤
      Finset.univ.sum (fun i : ι => (finiteHarmonicExtension omega (fun x => P x) f i t)^2) :=
    finiteHarmonicExtension_energy_ge omega hω
      (fun x => P x) hGreen f t ht
  have hsum : Finset.univ.sum (fun i : ι => (f i)^2) = 0 := by
    have hRight : Finset.univ.sum (fun i : ι =>
        (finiteHarmonicExtension omega (fun x => P x) f i t)^2) = 0 := by
      simp [hfZero]
    rw [hRight] at hh
    exact le_antisymm hh (Finset.sum_nonneg (by intro i hi; positivity))
  have hz : f = 0 := by
    funext i
    have hsq : (f i)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
        sq_nonneg (f j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  exact hz

/-- The real finite Fourier continuation has an actual algebraic inverse. -/
noncomputable def finiteHarmonicExtensionEquiv
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofInjectiveEndo (finiteHarmonicExtensionLinear omega P t)
    (finiteHarmonicExtensionLinear_injective omega hω P hGreen t ht)

/-- The inverse is contractive in the finite Fourier squared L² norm:
an unconditional conclusion from the inverse plus the actual Green estimate. -/
theorem finiteHarmonicExtensionEquiv_inverse_energy_le
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) (g : ι → ℝ) :
    Finset.univ.sum (fun i : ι =>
      ((finiteHarmonicExtensionEquiv omega hω P hGreen t ht).symm g i)^2)
      ≤ Finset.univ.sum (fun i : ι => (g i)^2) := by
  let E := finiteHarmonicExtensionEquiv omega hω P hGreen t ht
  have h := finiteHarmonicExtension_energy_ge omega hω
    (fun x => P x) hGreen (E.symm g) t ht
  have hE : (finiteHarmonicExtensionLinear omega P t) (E.symm g) = g :=
    E.apply_symm_apply g
  have hh : ∀ i : ι,
      finiteHarmonicExtension omega (fun x => P x) (E.symm g) i t = g i :=
    fun i => congrFun hE i
  simpa only [hh] using h

end ArithCoh.Archimedean.WentworthHarmonic

end
