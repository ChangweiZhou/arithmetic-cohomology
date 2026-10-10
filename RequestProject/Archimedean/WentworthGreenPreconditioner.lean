module

public import RequestProject.Archimedean.WentworthHarmonicQScalar
public import RequestProject.Archimedean.WentworthHarmonicGalerkinInverse

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: positive Green forms remove finite-mode smallness

The accepted infinite harmonic-Q theorem constructs an inverse from
norm (K_t) < 1, currently requiring norm (Q) < 2 or a short collar.
Here we derive an independent **Green-positive** finite Galerkin route,
with no bound on norm (Q), no diagonalization of Q, and no assumed inverse.

Let S be diagonal with s_i^2 = (1-exp(-2 omega_i t))/(2 omega_i).
Then omega_i s_i^2 <= 1/2. If the exterior normal quadratic form
P = diag(omega_i)+Q is nonnegative, the symmetrized map
U=I+S Q S is coercive: <x,Ux> >= (1/2) sum_i x_i^2.
An elementary swap-composition argument transfers its injectivity to
A=I+S^2 Q = I+K_t Q; finite-dimensionality supplies A^{-1}.

This file only proves the FINITE Galerkin theorem. Passing to the complete
Fourier Hilbert space needs a bounded symmetric-conjugate operator and
surjectivity, and the geometric Green identity is not asserted.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthGreenPreconditioner

open ArithCoh.Archimedean.WentworthHarmonicQ

variable {ι : Type*} [Fintype ι]

/-- A weighted finite Fourier coefficient vector. -/
def weightedTrace (s f : ι → ℝ) : ι → ℝ := fun i => s i * f i

/-- Finite-dimensional Green positivity gives a uniform coercivity constant,
without any smallness condition on the size of Q. -/
theorem finiteSymmetrizedGreen_coercive
    (ω s : ι → ℝ) (Q : (ι → ℝ) → (ι → ℝ))
    (hweight : ∀ i, ω i * (s i)^2 ≤ (1 / 2 : ℝ))
    (hGreen : ∀ y : ι → ℝ,
      0 ≤ ∑ i : ι, y i * (ω i * y i + Q y i))
    (f : ι → ℝ) :
    (1 / 2 : ℝ) * (∑ i : ι, (f i)^2) ≤
      ∑ i : ι, f i * (f i + s i * Q (weightedTrace s f) i) := by
  let y : ι → ℝ := weightedTrace s f
  have hBound :
      (∑ i : ι, ω i * (y i)^2) ≤
      (1 / 2 : ℝ) * (∑ i : ι, (f i)^2) := by
    calc
      (∑ i : ι, ω i * (y i)^2) ≤
          ∑ i : ι, (1 / 2 : ℝ) * (f i)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        change ω i * (s i * f i)^2 ≤ (1 / 2 : ℝ) * (f i)^2
        calc
          ω i * (s i * f i)^2 = (ω i * (s i)^2) * (f i)^2 := by ring
          _ ≤ (1 / 2 : ℝ) * (f i)^2 :=
            mul_le_mul_of_nonneg_right (hweight i) (sq_nonneg (f i))
      _ = (1 / 2 : ℝ) * (∑ i : ι, (f i)^2) := by
        rw [Finset.mul_sum]
  have hGreenEq :
      (∑ i : ι, y i * (ω i * y i + Q y i)) =
      (∑ i : ι, ω i * (y i)^2) +
      (∑ i : ι, y i * Q y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hGreenY :
      0 ≤ (∑ i : ι, ω i * (y i)^2) +
        (∑ i : ι, y i * Q y i) := by
    rw [← hGreenEq]
    exact hGreen y
  have hTraceEq :
      (∑ i : ι, f i * (f i + s i * Q (weightedTrace s f) i)) =
      (∑ i : ι, (f i)^2) + (∑ i : ι, y i * Q y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [y, weightedTrace]
    ring
  rw [hTraceEq]
  linarith

/-- The symmetrized map has no nonzero kernel: a coercivity conclusion,
not a kernel assumption. -/
theorem finiteSymmetrizedGreen_kernel_zero
    (ω s : ι → ℝ) (Q : (ι → ℝ) → (ι → ℝ))
    (hweight : ∀ i, ω i * (s i)^2 ≤ (1 / 2 : ℝ))
    (hGreen : ∀ y : ι → ℝ,
      0 ≤ ∑ i : ι, y i * (ω i * y i + Q y i))
    (f : ι → ℝ)
    (hf : ∀ i, f i + s i * Q (weightedTrace s f) i = 0) :
    f = 0 := by
  have hc := finiteSymmetrizedGreen_coercive ω s Q hweight hGreen f
  have hz :
      (∑ i : ι, f i * (f i + s i * Q (weightedTrace s f) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hf i]
    ring
  rw [hz] at hc
  have hsNonneg : 0 ≤ (∑ i : ι, (f i)^2) :=
    Finset.sum_nonneg (by intro i hi; positivity)
  have hs : (∑ i : ι, (f i)^2) = 0 := by linarith
  funext i
  have hi : (f i)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg (f j))).mp
        hs i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- The finite diagonal S, on the same (unweighted) coefficient space. -/
def diagonalLinear (s : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := fun f i => s i * f i
  map_add' := by
    intro f g
    funext i
    change s i * (f i + g i) = s i * f i + s i * g i
    ring
  map_smul' := by
    intro c f
    funext i
    change s i * (c * f i) = c * (s i * f i)
    ring

/-- The symmetric conjugate I+SQS, not the generally noncommuting I+S²Q. -/
def symmetrizedLinear (s : ι → ℝ)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.id + (diagonalLinear s).comp (Q.comp (diagonalLinear s))

@[simp] theorem symmetrizedLinear_apply (s : ι → ℝ)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f : ι → ℝ) (i : ι) :
    symmetrizedLinear s Q f i =
      f i + s i * Q (weightedTrace s f) i := by
  rfl

theorem symmetrizedLinear_injective
    (ω s : ι → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hweight : ∀ i, ω i * (s i)^2 ≤ (1 / 2 : ℝ))
    (hGreen : ∀ y : ι → ℝ,
      0 ≤ ∑ i : ι, y i * (ω i * y i + Q y i)) :
    Function.Injective (symmetrizedLinear s Q) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hzero : symmetrizedLinear s Q f = 0 := LinearMap.mem_ker.mp hf
  apply finiteSymmetrizedGreen_kernel_zero ω s (fun y => Q y) hweight hGreen f
  intro i
  have hi := congrFun hzero i
  simpa only [symmetrizedLinear_apply, Pi.zero_apply] using hi

/-- Algebraic swap of the two factors: injectivity of I+TS implies
injectivity of I+ST, even when S and T do not commute. -/
theorem swappedComposition_injective
    (S T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (h : Function.Injective
      ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + T.comp S)) :
    Function.Injective
      ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + S.comp T) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hAf :
      ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + S.comp T) f = 0 :=
    LinearMap.mem_ker.mp hf
  have hUT :
      ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + T.comp S) (T f) = 0 := by
    calc
      _ = T (((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) + S.comp T) f) := by
        simp only [LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_add]
      _ = T 0 := by rw [hAf]
      _ = 0 := map_zero T
  have hTf : T f = 0 := h (by simpa using hUT)
  simpa only [LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hTf, map_zero, add_zero] using hAf

/-- Original nonsymmetric normalized harmonic operator A = I+S²Q. -/
def preconditionedLinear (s : ι → ℝ)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.id + (diagonalLinear s).comp ((diagonalLinear s).comp Q)

@[simp] theorem preconditionedLinear_apply (s : ι → ℝ)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (f : ι → ℝ) (i : ι) :
    preconditionedLinear s Q f i =
      f i + (s i)^2 * Q f i := by
  simp only [preconditionedLinear, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
  dsimp [diagonalLinear]
  ring

/-- No norm-Q smallness: Green positivity alone proves the normalized
preconditioner is injective, via the symmetrized coercive map. -/
theorem preconditionedLinear_injective
    (ω s : ι → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hweight : ∀ i, ω i * (s i)^2 ≤ (1 / 2 : ℝ))
    (hGreen : ∀ y : ι → ℝ,
      0 ≤ ∑ i : ι, y i * (ω i * y i + Q y i)) :
    Function.Injective (preconditionedLinear s Q) := by
  have hSymm :
      Function.Injective
        ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) +
          ((diagonalLinear s).comp Q).comp (diagonalLinear s)) := by
    change Function.Injective (symmetrizedLinear s Q)
    exact symmetrizedLinear_injective ω s Q hweight hGreen
  change Function.Injective
    ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) +
      (diagonalLinear s).comp ((diagonalLinear s).comp Q))
  exact swappedComposition_injective
    (diagonalLinear s) ((diagonalLinear s).comp Q) hSymm

/-- Actual finite inverse of I+KQ, with no operator-norm smallness assumption.
The only non-algebraic input is Green positivity of P=diag(ω)+Q. -/
noncomputable def finitePreconditionedEquiv
    (ω s : ι → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hweight : ∀ i, ω i * (s i)^2 ≤ (1 / 2 : ℝ))
    (hGreen : ∀ y : ι → ℝ,
      0 ≤ ∑ i : ι, y i * (ω i * y i + Q y i)) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofInjectiveEndo (preconditionedLinear s Q)
    (preconditionedLinear_injective ω s Q hweight hGreen)

/-- Explicit harmonic factor k_t(n) satisfies n*k_t(n) <= 1/2.
This estimate is sharper than the already formalized k_t(n) <= 1/2. -/
theorem frequency_mul_normalizedWeight_le_half
    (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * normalizedWeight t n ≤ 1 / 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he : 0 ≤ Real.exp (-(2 * (n : ℝ) * t)) := (Real.exp_pos _).le
  rw [normalizedWeight, if_neg hn]
  have heq :
      (n : ℝ) * ((1 - Real.exp (-(2 * (n : ℝ) * t))) / (2 * (n : ℝ))) =
      (1 - Real.exp (-(2 * (n : ℝ) * t))) / 2 := by
    field_simp [hnR]
    ring
  rw [heq]
  linarith

theorem frequency_sqrt_normalizedWeight_le_half
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * (Real.sqrt (normalizedWeight t n))^2 ≤ 1 / 2 := by
  rw [Real.sq_sqrt (normalizedWeight_nonneg t ht n)]
  exact frequency_mul_normalizedWeight_le_half t n hn

/-- Specialization to the literal positive integer Fourier frequencies.
For all t >= 0, and ANY real-linear Q with nonnegative initial Green form,
the finite normalized harmonic operator I+diag(k_t)Q is an isomorphism.
No bound on the size of Q enters this statement. -/
noncomputable def finiteHarmonicGreenEquiv (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Q : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hGreen : ∀ y : Fin N → ℝ,
      0 ≤ ∑ i : Fin N,
        y i * ((i.val.succ : ℝ) * y i + Q y i)) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  finitePreconditionedEquiv
    (fun i : Fin N => (i.val.succ : ℝ))
    (fun i : Fin N => Real.sqrt (normalizedWeight t i.val.succ))
    Q
    (by
      intro i
      exact frequency_sqrt_normalizedWeight_le_half t ht i.val.succ
        (Nat.succ_ne_zero _))
    hGreen

end ArithCoh.Archimedean.WentworthGreenPreconditioner

end
