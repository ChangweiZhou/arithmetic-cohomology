module

public import RequestProject.Jorgenson.ForwardJorgensonA0UnconditionalCore

/-!
# The spectral zeta of the actual scalar Laplacian Δ_O on (P¹, µ_d)

For the metric `µ_d = e^d µ_ah` the positive Laplace–Beltrami operator is `e^{-d} (-Δ_S)`.
In the stereographic chart this is `p1Laplacian d` (`ForwardSphereStereographic.p1Laplacian_stereoInv`;
here `scalarEigenfunctions_chart`).

* `scalarEigenfunctions d λ`: the `C²` functions `f` on `S²` with `e^{-d}(-Δ_S f) = λ f`.
  `scalarEigenspace d λ` is their span. These are defined from the operator alone.
* `scalarEigenspace_eigenvalue`: the eigenspace of `e^{-d} n(n+1)` is `H_n|_{S²}`.
  `scalarEigenspace_eq_bot`: every other eigenspace is `0`. Both follow from
  `sphere_eigenspace_eq` and `sphere_spectrum_eq`.
* `isHilbertSum_harmonicL2`: the eigenspaces `H_n|_{S²}` form a Hilbert sum of `L²(S²)`. So the
  `C²` eigenfunctions exhaust `L²`, and there is no further `L²` spectrum.
* `scalarOpZeta d = opZeta (scalarEigenspace d)`: the spectral zeta of the operator.
  `scalarOpZeta_eq`: it is `e^{sd} ∑_{n ≥ 1} (2n+1)(n(n+1))^{-s}` for every `s`.
  `scalarOpZeta_continuation`: `metricScaledZeta d sphereZetaContinued` is its continuation.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardSphere.A0Unconditional

open Spectrum

/-! ### Eigenspaces of `Δ_{µ_d}` -/

/-- `C²` eigenfunctions of the Laplacian `Δ_{µ_d} = e^{-d}(-Δ_S)` of `µ_d = e^d µ_ah` with
eigenvalue `λ`. -/
def scalarEigenfunctions (d l : ℝ) : Set C(S2, ℝ) :=
  {f | SphereSmooth f ∧ ∀ x, Real.exp (-d) * -sphericalLaplacian f x = l * f x}

/-- The eigenspace of `Δ_{µ_d}` for the eigenvalue `λ`. -/
def scalarEigenspace (d l : ℝ) : Submodule ℝ C(S2, ℝ) :=
  Submodule.span ℝ (scalarEigenfunctions d l)

/-- In the stereographic chart the eigen-equation is the one for the P¹ Laplacian of `µ_d`. -/
theorem scalarEigenfunctions_chart {d l : ℝ} {f : C(S2, ℝ)} (hf : f ∈ scalarEigenfunctions d l)
    (z : ℂ) : p1Laplacian d (fun w => f (stereoInv w)) z = l * f (stereoInv z) := by
  rw [p1Laplacian_stereoInv hf.1, hf.2]

theorem mem_scalarEigenfunctions_iff (d l : ℝ) (f : C(S2, ℝ)) :
    f ∈ scalarEigenfunctions d l ↔
      SphereSmooth f ∧ ∀ x, -sphericalLaplacian f x = (Real.exp d * l) * f x := by
  have he : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
  have he' : Real.exp d ≠ 0 := (Real.exp_pos d).ne'
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  constructor
  · intro h
    calc -sphericalLaplacian f x = Real.exp d * (Real.exp (-d) * -sphericalLaplacian f x) := by
          rw [← mul_assoc, mul_comm (Real.exp d), he, one_mul]
      _ = _ := by rw [h]; ring
  · intro h
    rw [h, ← mul_assoc, ← mul_assoc, he, one_mul]

/-- The eigenvalue `e^{-d} n(n+1)` has eigenspace `H_n|_{S²}`. -/
theorem scalarEigenspace_eigenvalue (d : ℝ) (n : ℕ) :
    scalarEigenspace d (Real.exp (-d) * ((n : ℝ) * (n + 1))) = sphericalHarmonics n := by
  have hset : scalarEigenfunctions d (Real.exp (-d) * ((n : ℝ) * (n + 1))) =
      (sphericalHarmonics n : Set C(S2, ℝ)) := by
    ext f
    rw [mem_scalarEigenfunctions_iff, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    exact sphere_eigenspace_eq n f
  rw [scalarEigenspace, hset, Submodule.span_eq]

/-- Every other eigenspace is `0`. -/
theorem scalarEigenspace_eq_bot (d l : ℝ)
    (hl : ∀ n : ℕ, Real.exp d * l ≠ (n : ℝ) * (n + 1)) : scalarEigenspace d l = ⊥ := by
  rw [scalarEigenspace, Submodule.span_eq_bot]
  intro f hf
  rw [mem_scalarEigenfunctions_iff] at hf
  by_contra hne
  have hx : ∃ x, f x ≠ 0 := by
    by_contra h; push_neg at h; exact hne (ContinuousMap.ext h)
  obtain ⟨n, hn⟩ := (sphere_spectrum_eq (Real.exp d * l)).mp ⟨f, hf.1, hx, hf.2⟩
  exact hl n hn

/-! ### The eigenspaces form a Hilbert sum of `L²(S²)` -/

/-- `H_n|_{S²}` inside `L²(S², σ)`. -/
def harmonicL2 (n : ℕ) : Submodule ℝ (Lp ℝ 2 sphereMeasure) :=
  (sphericalHarmonics n).map (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ).toLinearMap

theorem finrank_harmonicL2 (n : ℕ) : Module.finrank ℝ (harmonicL2 n) = 2 * n + 1 := by
  rw [harmonicL2, ← (Submodule.equivMapOfInjective _
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (E := ℝ) sphereMeasure) _).finrank_eq,
    finrank_sphericalHarmonics]

instance (n : ℕ) : FiniteDimensional ℝ (harmonicL2 n) :=
  Module.finite_of_finrank_pos (by rw [finrank_harmonicL2]; omega)

theorem harmonicL2_orthogonalFamily :
    OrthogonalFamily ℝ (fun n => harmonicL2 n) fun n => (harmonicL2 n).subtypeₗᵢ := by
  rw [orthogonalFamily_iff_pairwise]
  intro m n hmn
  show harmonicL2 m ⟂ harmonicL2 n
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact inner_toLp_harmonic_eq_zero hmn hh hg

theorem harmonicL2_dense : ⊤ ≤ (⨆ n, harmonicL2 n).topologicalClosure := by
  have h := harmonicSpan_dense_L2
  rw [harmonicSpan_eq_iSup, Submodule.map_iSup] at h
  rw [top_le_iff]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp h

/-- **`L²(S²) = ⊕̂_n H_n|_{S²}`**: the `C²` eigenspaces of `-Δ_S` form a Hilbert sum of `L²`. -/
theorem isHilbertSum_harmonicL2 :
    IsHilbertSum ℝ (fun n => harmonicL2 n) fun n => (harmonicL2 n).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ harmonicL2_orthogonalFamily harmonicL2_dense


/-! ### The spectral zeta of `Δ_{µ_d}` -/

/-- **Spectral zeta of the scalar Laplacian of `µ_d`**, from its eigenspaces. -/
def scalarOpZeta (d : ℝ) : ℂ → ℂ := opZeta (scalarEigenspace d)

/-- The positive eigenvalues `e^{-d} l(l+1)`, `l = n+1`. -/
def scalarEig (d : ℝ) (n : ℕ) : ℝ := Real.exp (-d) * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1))

theorem scalarEig_pos (d : ℝ) (n : ℕ) : 0 < scalarEig d n := by
  unfold scalarEig; positivity

theorem scalarEig_injective (d : ℝ) : Function.Injective (scalarEig d) := by
  intro m n h
  unfold scalarEig at h
  have h' := mul_left_cancel₀ (Real.exp_pos (-d)).ne' h
  have := natEigen_injective h'
  omega

theorem scalarEigenspace_scalarEig (d : ℝ) (n : ℕ) :
    scalarEigenspace d (scalarEig d n) = sphericalHarmonics (n + 1) :=
  scalarEigenspace_eigenvalue d (n + 1)

theorem scalarEigenspace_scalarEig_ne_bot (d : ℝ) (n : ℕ) :
    scalarEigenspace d (scalarEig d n) ≠ ⊥ := by
  rw [scalarEigenspace_scalarEig]
  intro h
  have := finrank_sphericalHarmonics (n + 1)
  rw [h, finrank_bot] at this
  omega

theorem scalarEigenspace_eq_bot_of_pos (d l : ℝ) (hl : 0 < l) (hne : ∀ n, l ≠ scalarEig d n) :
    scalarEigenspace d l = ⊥ := by
  refine scalarEigenspace_eq_bot d l fun m hm => ?_
  have hel : l = Real.exp (-d) * ((m : ℝ) * (m + 1)) := by
    rw [← hm, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rcases m with _ | n
  · rw [hel] at hl; simp at hl
  · exact hne n (by rw [hel, scalarEig])

/-- Each mode of the operator zeta is `e^{sd}` times the sphere mode `(2l+1)(l(l+1))^{-s}`. -/
theorem scalarOp_mode (d : ℝ) (s : ℂ) (n : ℕ) :
    (Module.finrank ℝ (scalarEigenspace d (scalarEig d n)) : ℂ) *
        (((scalarEig d n : ℝ) : ℂ) ^ (-s)) =
      Complex.exp (s * d) * sphereModeTerm s n := by
  rw [scalarEigenspace_scalarEig, finrank_sphericalHarmonics,
    ofReal_cpow_neg _ (scalarEig_pos d n)]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : Real.log (scalarEig d n) = -d + (sphereLogLower n + sphereLogUpper n) := by
    unfold scalarEig sphereLogLower sphereLogUpper
    push_cast
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      show (n : ℝ) + 1 + 1 = n + 2 by ring, Real.log_mul h1.ne' h2.ne']
  rw [hlog, sphereModeTerm, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **The operator zeta is the sphere Dirichlet series**, rescaled: for every `s`,
`ζ_{Δ_{µ_d}}(s) = e^{sd} ∑_{l ≥ 1} (2l+1)(l(l+1))^{-s}`. -/
theorem scalarOpZeta_eq (d : ℝ) (s : ℂ) :
    scalarOpZeta d s = Complex.exp (s * d) * sphereSpectralZeta s := by
  rw [scalarOpZeta, opZeta_eq_tsum_enum _ (scalarEig d) (scalarEig_injective d)
    (scalarEig_pos d) (scalarEigenspace_scalarEig_ne_bot d)
    (fun l hl hne => scalarEigenspace_eq_bot_of_pos d l hl hne)]
  simp_rw [scalarOp_mode]
  rw [tsum_mul_left, sphereSpectralZeta]

theorem scalarOpZeta_eq_metricScaled (d : ℝ) (s : ℂ) (hs : 1 < s.re) :
    scalarOpZeta d s = metricScaledZeta d sphereZetaContinued s := by
  rw [scalarOpZeta_eq, sphereSpectralZeta_eq_continued s hs, metricScaledZeta]

/-- `metricScaledZeta d sphereZetaContinued` is the analytic continuation of the operator zeta. -/
theorem scalarOpZeta_continuation (d : ℝ) :
    IsZetaContinuation (scalarOpZeta d) (metricScaledZeta d sphereZetaContinued) := by
  refine ⟨?_, fun s hs => (scalarOpZeta_eq_metricScaled d s hs).symm⟩
  have h1 : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (s * d)) contDomain :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => Complex.exp (s * d))).differentiableOn
  have h2 := sphereZetaContinued_differentiableOn.mono contDomain_subset_sphere
  exact h1.mul h2

end ArithCoh.Jorgenson.ForwardSphere.A0Unconditional
