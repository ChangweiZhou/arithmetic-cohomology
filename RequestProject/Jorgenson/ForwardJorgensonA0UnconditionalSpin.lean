module

public import RequestProject.Jorgenson.ForwardJorgensonA0UnconditionalCore

/-!
# The spectral zeta of the actual spin Laplacian Δ_S on S = O(-1) over (P¹, µ_d)

On sections `P w^{-(k+1)}` of `S = O(-1)` (`P ∈ V_k`), the d-Laplacian of `µ_ah` is `Lop (k+1)`.
`ForwardSphereSpinGeometric.Lop_spec` identifies it with `-w ∂_z w ∂_{z̄}`. For `µ_d = e^d µ_ah`
it is `e^{-d} Lop`, the rescaling used by `metricScaledZeta`.

* `spinEigensections d λ ⊂ L²(S)`: the polynomial sections `P w^{-(k+1)}`, at any level `k`, with
  `e^{-d} Lop (k+1) P = λ P`. `spinEigenspace d λ` is their span.
* `spinEigenspace_spinEig`: the eigenspace of `e^{-d}(k+1)²` is `Esp k`.
  `spinEigenspace_eq_bot`: every other eigenspace is `0`. These come from `Vk_spectrum`,
  `Vk_inf_eigenspace` and the reweighting `secLp_reweight`.
* `isHilbertSum_spinEigenspace`: these eigenspaces form a Hilbert sum of `L²(S)`
  (`isHilbertSum_Esp`). So there is no further `L²` spectrum.
* `spinOpZeta d = opZeta (spinEigenspace d)` satisfies
  `spinOpZeta d s = e^{sd} ∑_k 2(k+1)((k+1)²)^{-s}`.
  `spinOpZeta_continuation`: `metricScaledZeta d sphereSpinorZeta` is its continuation.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set MeasureTheory MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.A0Unconditional

open SpinL2 SpinGeometric SpinMult SpinComplete

/-- Polynomial eigen-sections of `Δ_{S,µ_d} = e^{-d} Lop` with eigenvalue `λ`, at any level. -/
def spinEigensections (d l : ℝ) : Set L2S :=
  {f | ∃ k : ℕ, ∃ P : R2, ∃ hP : P ∈ Vk k,
    (Real.exp (-d) : ℂ) • Lop (k + 1) P = (l : ℂ) • P ∧ f = secLp k ⟨P, hP⟩}

/-- The eigenspace of `Δ_{S,µ_d}` for the eigenvalue `λ`. -/
def spinEigenspace (d l : ℝ) : Submodule ℂ L2S := Submodule.span ℂ (spinEigensections d l)

/-- The positive eigenvalues `e^{-d}(k+1)²`. -/
def spinEig (d : ℝ) (k : ℕ) : ℝ := Real.exp (-d) * ((k : ℝ) + 1) ^ 2

theorem spinEig_pos (d : ℝ) (k : ℕ) : 0 < spinEig d k := by unfold spinEig; positivity

theorem spinEig_injective (d : ℝ) : Function.Injective (spinEig d) := by
  intro m n h
  unfold spinEig at h
  have h' := mul_left_cancel₀ (Real.exp_pos (-d)).ne' h
  have : (m : ℝ) + 1 = n + 1 := by
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    nlinarith [sq_nonneg ((m : ℝ) - n)]
  exact_mod_cast (add_right_cancel this)

theorem Lop_eigen_iff (d l : ℝ) (k : ℕ) (P : R2) :
    (Real.exp (-d) : ℂ) • Lop (k + 1) P = (l : ℂ) • P ↔
      Lop (k + 1) P = ((Real.exp d * l : ℝ) : ℂ) • P := by
  have he : (Real.exp d : ℂ) * (Real.exp (-d) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have he' : (Real.exp (-d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  constructor
  · intro h
    calc Lop (k + 1) P = (Real.exp d : ℂ) • ((Real.exp (-d) : ℂ) • Lop (k + 1) P) := by
          rw [smul_smul, he, one_smul]
      _ = _ := by rw [h, smul_smul]; push_cast; rfl
  · intro h
    rw [h, smul_smul, Complex.ofReal_mul, ← mul_assoc, mul_comm (Real.exp (-d) : ℂ), he,
      one_mul]

/-- Every eigen-section is `0` or lies in some `Esp j` with `e^d λ = (j+1)²`. -/
theorem spinEigensections_classify {d l : ℝ} {f : L2S} (hf : f ∈ spinEigensections d l) :
    f = 0 ∨ ∃ j : ℕ, ((Real.exp d * l : ℝ) : ℂ) = ((j : ℂ) + 1) ^ 2 ∧ f ∈ Esp j := by
  obtain ⟨k, P, hP, heq, rfl⟩ := hf
  rw [Lop_eigen_iff] at heq
  by_cases hP0 : P = 0
  · left
    subst hP0
    have : (⟨0, hP⟩ : Vk k) = 0 := rfl
    rw [this, map_zero]
  right
  obtain ⟨j, hj, hμ⟩ := (Vk_spectrum k _).mp ⟨P, hP, hP0, heq⟩
  refine ⟨j, hμ, ?_⟩
  have hmem : P ∈ Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) (((j : ℂ) + 1) ^ 2) := by
    refine ⟨hP, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [LopL_apply, heq, hμ]
  rw [Vk_inf_eigenspace hj] at hmem
  obtain ⟨Q, hQ, hQP⟩ := hmem
  have hQP' : wt ^ (k - j) * Q = P := hQP
  subst hQP'
  rw [← secLp_reweight hj (E_le_Vk j hQ)]
  exact secLp_mem_Esp hQ

theorem Esp_subset_spinEigensections (d : ℝ) (j : ℕ) :
    (Esp j : Set L2S) ⊆ spinEigensections d (spinEig d j) := by
  rintro _ ⟨⟨P, hPV⟩, hP, rfl⟩
  have hPE : P ∈ E j := hP
  refine ⟨j, P, hPV, ?_, rfl⟩
  have hL : Lop (j + 1) P = (((j : ℂ) + 1) ^ 2) • P := by
    simpa [LopL_apply] using Module.End.mem_eigenspace_iff.mp (E_le_eigenspace j hPE)
  rw [hL, smul_smul, spinEig]
  push_cast
  rfl

/-- **The eigenspace of `e^{-d}(k+1)²` is `Esp k`.** -/
theorem spinEigenspace_spinEig (d : ℝ) (k : ℕ) : spinEigenspace d (spinEig d k) = Esp k := by
  refine le_antisymm ?_ (fun f hf => Submodule.subset_span (Esp_subset_spinEigensections d k hf))
  rw [spinEigenspace, Submodule.span_le]
  intro f hf
  rcases spinEigensections_classify hf with h | ⟨j, hj, hfj⟩
  · rw [h]; exact Submodule.zero_mem _
  · have hkj : ((k : ℂ) + 1) ^ 2 = ((j : ℂ) + 1) ^ 2 := by
      rw [← hj, spinEig, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      push_cast; rfl
    rwa [sq_succ_injective hkj]

/-- **Every other eigenspace is `0`.** -/
theorem spinEigenspace_eq_bot (d l : ℝ)
    (hl : ∀ j : ℕ, ((Real.exp d * l : ℝ) : ℂ) ≠ ((j : ℂ) + 1) ^ 2) : spinEigenspace d l = ⊥ := by
  rw [spinEigenspace, Submodule.span_eq_bot]
  intro f hf
  rcases spinEigensections_classify hf with h | ⟨j, hj, -⟩
  · exact h
  · exact absurd hj (hl j)

theorem spinEigenspace_eq_bot_of_pos (d l : ℝ) (hne : ∀ k, l ≠ spinEig d k) :
    spinEigenspace d l = ⊥ := by
  refine spinEigenspace_eq_bot d l fun j hj => hne j ?_
  have hr : Real.exp d * l = ((j : ℝ) + 1) ^ 2 := by exact_mod_cast hj
  rw [spinEig, ← hr, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem spinEigenspace_spinEig_ne_bot (d : ℝ) (k : ℕ) : spinEigenspace d (spinEig d k) ≠ ⊥ := by
  rw [spinEigenspace_spinEig]
  intro h
  have := finrank_Esp k
  rw [h, finrank_bot] at this
  omega

instance (d : ℝ) (k : ℕ) : FiniteDimensional ℂ (spinEigenspace d (spinEig d k)) := by
  rw [spinEigenspace_spinEig]; infer_instance

/-- **`L²(S) = ⊕̂_k (e^{-d}(k+1)²-eigenspace)`**: the eigenspaces exhaust `L²(S)`. -/
theorem isHilbertSum_spinEigenspace (d : ℝ) :
    IsHilbertSum ℂ (fun k => spinEigenspace d (spinEig d k))
      fun k => (spinEigenspace d (spinEig d k)).subtypeₗᵢ := by
  have key : ∀ F : ℕ → Submodule ℂ L2S, [∀ k, CompleteSpace (F k)] → F = Esp →
      IsHilbertSum ℂ (fun k => F k) fun k => (F k).subtypeₗᵢ := by
    rintro F _ rfl; exact isHilbertSum_Esp
  exact key _ (funext (spinEigenspace_spinEig d))

/-! ### The spectral zeta of `Δ_{S,µ_d}` -/

/-- **Spectral zeta of the spin Laplacian of `µ_d`**, from its eigenspaces. -/
def spinOpZeta (d : ℝ) : ℂ → ℂ := opZeta (spinEigenspace d)

theorem spinOp_mode (d : ℝ) (s : ℂ) (k : ℕ) :
    (Module.finrank ℂ (spinEigenspace d (spinEig d k)) : ℂ) * (((spinEig d k : ℝ) : ℂ) ^ (-s)) =
      Complex.exp (s * d) * sphereSpinorModeTerm s k := by
  rw [spinEigenspace_spinEig, finrank_Esp, ofReal_cpow_neg _ (spinEig_pos d k),
    sphereSpinorModeTerm_multiplicity]
  have hlog : Real.log (spinEig d k) = -d + Real.log (sphereDiracSqEigenvalue k) := by
    unfold spinEig sphereDiracSqEigenvalue
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [hlog, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **The operator zeta is the spinor Dirichlet series**, rescaled, for every `s`. -/
theorem spinOpZeta_eq (d : ℝ) (s : ℂ) :
    spinOpZeta d s = Complex.exp (s * d) * ∑' k : ℕ, sphereSpinorModeTerm s k := by
  rw [spinOpZeta, opZeta_eq_tsum_enum _ (spinEig d) (spinEig_injective d) (spinEig_pos d)
    (spinEigenspace_spinEig_ne_bot d) (fun l _ hne => spinEigenspace_eq_bot_of_pos d l hne)]
  simp_rw [spinOp_mode]
  rw [tsum_mul_left]

theorem spinOpZeta_eq_metricScaled (d : ℝ) (s : ℂ) (hs : 1 < s.re) :
    spinOpZeta d s = metricScaledZeta d sphereSpinorZeta s := by
  rw [spinOpZeta_eq, (sphereSpinor_hasSum s hs).tsum_eq, metricScaledZeta]

/-- `metricScaledZeta d sphereSpinorZeta` is the analytic continuation of the operator zeta. -/
theorem spinOpZeta_continuation (d : ℝ) :
    IsZetaContinuation (spinOpZeta d) (metricScaledZeta d sphereSpinorZeta) := by
  refine ⟨?_, fun s hs => (spinOpZeta_eq_metricScaled d s hs).symm⟩
  have h1 : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (s * d)) contDomain :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => Complex.exp (s * d))).differentiableOn
  have h2 : DifferentiableOn ℂ sphereSpinorZeta contDomain :=
    ((sphereDiracZetaContinued_differentiableOn.mono contDomain_subset_ne_one).div_const 2)
  exact h1.mul h2

end ArithCoh.Jorgenson.ForwardSphere.A0Unconditional
