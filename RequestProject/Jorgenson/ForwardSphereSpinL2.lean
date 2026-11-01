module

public import RequestProject.Jorgenson.ForwardSphereSpinL2Integrals
public import RequestProject.Jorgenson.ForwardSphereStereographic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The full `L²` spin spectrum on `P¹`: `L²(S) = ⊕̂_k E_k`, eigenvalue `(k+1)²`, dim `2(k+1)`

`S = O(-1)` on `P¹` with the round metric `µ_ah = 4|dz|²/w²`, `w = 1 + |z|²`, and the line
metric `|√dz|² = w`. A section `f √dz` has `‖·‖²_{L²} = ∫_ℂ |f|² · 4/w dA`; so
`L²(S) = L2S = L²(ℂ, muS)`, `muS = (4/w) dA` (the point at infinity is null).

* `secLp k : V_k → L2S`, `P ↦ P(z,z̄) w^{-(k+1)}` (`memLp_sec`), injective (`secLp_injective`);
  `inner_secLp`: `⟪secLp P, secLp Q⟫ = 4 ∫ P̄ Q w^{-(2k+3)} dA`.
* **Symmetry** (open item 1): `inner_secLp_LopVk`:
  `⟪Δ f, g⟫ = ⟪f, Δ g⟫` on polynomial sections, `Δ = Lop (k+1) = -w ∂_z w ∂_{z̄}`
  (`Lop_spec`), from `Lop_symm_poly` (ForwardSphereSpinL2Integrals).
* `Esp k = E_k w^{-(k+1)} ⊂ L2S`: `Esp_eigen` (eigenvalue `(k+1)²`), `finrank_Esp`
  (`dim = 2(k+1)`), `Esp_orthogonalFamily` (orthogonality via symmetry and `Vk_spectrum`).
* **Density** (open item 2): `eq_zero_of_orthogonal_sections`. Polynomials on `S²` pulled back
  by `σ⁻¹` and divided by `w` are polynomial sections (`restr_div_w_eq_sec`); Stone–Weierstrass on
  `S²` (as in ForwardSphereSpectrum) plus `ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
* **Conclusion**: `isHilbertSum_Esp`, `spin_L2_spectrum`, and the Hilbert basis
  `spinBasis : HilbertBasis (Σ k, Fin (2(k+1))) ℂ L2S` with `spinBasis_mem : spinBasis (k,i) ∈ Esp k`.
-/

@[expose] public noncomputable section

open MvPolynomial MeasureTheory Filter Topology ComplexConjugate Set
open scoped NNReal ENNReal InnerProductSpace

namespace ArithCoh.Jorgenson.ForwardSphere.SpinL2

open SpinGeometric SpinMult SpinComplete

/-! ### The Hilbert space `L²(S)` -/

/-- Density of `|s|² dµ_ah` against `|f|² dA` for a section `s = f √dz`:
line metric `|√dz|² = w`, area `µ_ah = 4 w^{-2} dA`. -/
def dens (z : ℂ) : ℝ≥0 := Real.toNNReal (4 / wr z)

theorem dens_coe (z : ℂ) : (dens z : ℝ) = 4 / wr z :=
  Real.coe_toNNReal _ (div_nonneg (by norm_num) (wr_pos z).le)

theorem continuous_dens : Continuous dens :=
  continuous_real_toNNReal.comp (continuous_const.div continuous_wr fun z => (wr_pos z).ne')

theorem measurable_dens : Measurable dens := continuous_dens.measurable

/-- The measure on the chart `ℂ ⊂ P¹` computing `‖s‖²_{L²}` for sections of `S = O(-1)`
(the point at infinity is a null set). -/
def muS : Measure ℂ := volume.withDensity fun z => (dens z : ℝ≥0∞)

/-- `L²(S)`. -/
abbrev L2S := Lp ℂ 2 muS

theorem integral_muS (f : ℂ → ℂ) : ∫ z, f z ∂muS = ∫ z, ((4 / wr z : ℝ) : ℂ) * f z := by
  rw [muS, integral_withDensity_eq_integral_smul measurable_dens]
  congr 1; funext z
  rw [NNReal.smul_def, dens_coe, Complex.real_smul]

theorem integrable_muS_iff (f : ℂ → ℂ) :
    Integrable f muS ↔ Integrable (fun z => ((4 / wr z : ℝ) : ℂ) * f z) := by
  rw [muS, integrable_withDensity_iff_integrable_smul measurable_dens]
  refine integrable_congr (ae_of_all _ fun z => ?_)
  simp only [NNReal.smul_def, dens_coe, Complex.real_smul]

theorem ae_muS_iff {f g : ℂ → ℂ} : f =ᵐ[muS] g ↔ f =ᵐ[volume] g :=
  withDensity_ae_eq measurable_dens.coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun z => by
      simp only [ne_eq, ENNReal.coe_eq_zero]
      rw [← NNReal.coe_eq_zero, dens_coe]; exact (div_pos (by norm_num) (wr_pos z)).ne')

/-! ### Polynomial sections `P w^{-n}` -/

/-- The section `P(z, z̄) w^{-n}` of `S` (in the frame `√dz`). -/
def sec (n : ℕ) (P : R2) (z : ℂ) : ℂ := ev2 P z / (wr z : ℂ) ^ n

theorem continuous_sec (n : ℕ) (P : R2) : Continuous (sec n P) :=
  (continuous_ev2 P).div ((Complex.continuous_ofReal.comp continuous_wr).pow n)
    fun z => pow_ne_zero _ (wr_ne_zero z)

theorem sec_add (n : ℕ) (P Q : R2) : sec n (P + Q) = sec n P + sec n Q := by
  funext z; simp [sec, ev2, add_div]

theorem sec_smul (n : ℕ) (c : ℂ) (P : R2) : sec n (c • P) = c • sec n P := by
  funext z; simp [sec, ev2, smul_eq_C_mul, mul_div_assoc]

theorem sec_reweight {j k : ℕ} (hj : j ≤ k) (P : R2) :
    sec (k + 1) (wt ^ (k - j) * P) = sec (j + 1) P := by
  funext z
  have hw := wr_ne_zero z
  simp only [sec, ev2] at *
  rw [map_mul, map_pow, show eval ![z, conj z] wt = ev2 wt z from rfl, ev2_wt,
    show k + 1 = (k - j) + (j + 1) by omega, pow_add]
  field_simp

/-- Pointwise: `(4/w) conj(sec P) sec Q = 4 · (P̄ Q)(z,z̄) w^{-(2n+1)}`. -/
theorem dens_mul_sec (n : ℕ) (P Q : R2) (z : ℂ) :
    ((4 / wr z : ℝ) : ℂ) * (conj (sec n P z) * sec n Q z) = 4 * kern (2 * n + 1) (starP P * Q) z := by
  have hw := wr_ne_zero z
  simp only [sec, kern, map_div₀, map_pow, Complex.conj_ofReal]
  rw [show ev2 (starP P * Q) z = ev2 (starP P) z * ev2 Q z by simp [ev2], ev2_starP]
  push_cast
  field_simp
  ring

theorem memLp_sec {k : ℕ} {P : R2} (hP : P ∈ Vk k) : MemLp (sec (k + 1) P) 2 muS := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_sec _ _).aestronglyMeasurable, muS,
    integrable_withDensity_iff_integrable_smul measurable_dens]
  have hdeg : (starP P * P).totalDegree + 3 ≤ 2 * (2 * (k + 1) + 1) := by
    have := totalDegree_mul (starP P) P
    have := (totalDegree_starP P).trans (totalDegree_le_of_mem_Vk hP)
    have := totalDegree_le_of_mem_Vk hP
    omega
  have hi := ((integrable_kern_of_totalDegree hdeg).const_mul 4).norm
  refine hi.congr (ae_of_all _ fun z => ?_)
  simp only
  rw [← dens_mul_sec, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    NNReal.smul_def, dens_coe, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := wr_pos z; positivity)]

/-- The polynomial sections of level `k`, `P ∈ V_k ↦ P w^{-(k+1)} ∈ L²(S)`. -/
def secLp (k : ℕ) : Vk k →ₗ[ℂ] L2S where
  toFun P := (memLp_sec P.2).toLp _
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => by
      simp [sec_add])
  map_smul' c P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => by
      simp [sec_smul])

theorem secLp_apply (k : ℕ) (P : Vk k) : secLp k P = (memLp_sec P.2).toLp _ := rfl

theorem inner_toLp {f g : ℂ → ℂ} (hf : MemLp f 2 muS) (hg : MemLp g 2 muS) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z, conj (f z) * g z ∂muS := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2]; simp [mul_comm]

/-- **The `L²` pairing of polynomial sections** is `4 ∫ P̄ Q w^{-(2k+3)} dA`. -/
theorem inner_secLp (k : ℕ) (P Q : Vk k) :
    ⟪secLp k P, secLp k Q⟫_ℂ = 4 * Iw (2 * k + 3) (starP (P : R2) * Q) := by
  rw [secLp_apply, secLp_apply, inner_toLp, integral_muS]
  simp only [dens_mul_sec]
  rw [integral_const_mul]; rfl

/-- **Symmetry of the d-Laplacian on polynomial sections** (open item 1):
`⟪Δ_∂̄ f, g⟫_{L²(S)} = ⟪f, Δ_∂̄ g⟫_{L²(S)}` for `f, g ∈ V_k w^{-(k+1)}`. -/
theorem inner_secLp_LopVk (k : ℕ) (P Q : Vk k) :
    ⟪secLp k (LopVk k P), secLp k Q⟫_ℂ = ⟪secLp k P, secLp k (LopVk k Q)⟫_ℂ := by
  rw [inner_secLp, inner_secLp]
  have h := Lop_symm_poly Q.2 P.2
  have e1 : ((LopVk k P : Vk k) : R2) = Lop (k + 1) P := rfl
  have e2 : ((LopVk k Q : Vk k) : R2) = Lop (k + 1) Q := rfl
  rw [e1, e2, mul_comm (starP _), mul_comm (starP (P : R2)), h]

/-! ### Orthogonality of the eigenspaces -/

theorem inner_secLp_eq_zero_of_eigen {k : ℕ} (P Q : Vk k) {i j : ℕ}
    (hP : Lop (k + 1) P = (((i : ℂ) + 1) ^ 2) • (P : R2))
    (hQ : Lop (k + 1) Q = (((j : ℂ) + 1) ^ 2) • (Q : R2)) (hij : i ≠ j) :
    ⟪secLp k P, secLp k Q⟫_ℂ = 0 := by
  have h := inner_secLp_LopVk k P Q
  have e1 : LopVk k P = (((i : ℂ) + 1) ^ 2) • P := Subtype.ext hP
  have e2 : LopVk k Q = (((j : ℂ) + 1) ^ 2) • Q := Subtype.ext hQ
  rw [e1, e2, map_smul, map_smul, inner_smul_left, inner_smul_right] at h
  have hc : conj (((i : ℂ) + 1) ^ 2) = ((i : ℂ) + 1) ^ 2 := by simp
  rw [hc] at h
  have hne : ((i : ℂ) + 1) ^ 2 ≠ ((j : ℂ) + 1) ^ 2 := fun h => hij (sq_succ_injective h)
  exact (mul_eq_mul_right_iff.mp h).resolve_left hne

/-- The `L²` eigenspace `E_k w^{-(k+1)}` (eigenvalue `(k+1)²`). -/
def Esp (k : ℕ) : Submodule ℂ L2S := ((E k).comap (Vk k).subtype).map (secLp k)

theorem secLp_reweight {j k : ℕ} (hj : j ≤ k) {R : R2} (hR : R ∈ Vk j) :
    secLp j ⟨R, hR⟩ = secLp k ⟨wt ^ (k - j) * R, wt_pow_mul_mem_Vk hj hR⟩ :=
  MemLp.toLp_congr (memLp_sec hR) (memLp_sec (wt_pow_mul_mem_Vk hj hR))
    (Filter.EventuallyEq.of_eq (sec_reweight hj R).symm)

theorem secLp_mem_Esp {k : ℕ} {R : R2} (hR : R ∈ E k) : secLp k ⟨R, E_le_Vk k hR⟩ ∈ Esp k :=
  ⟨⟨R, E_le_Vk k hR⟩, hR, rfl⟩

theorem Esp_ortho {j k : ℕ} (hjk : j < k) : Esp j ⟂ Esp k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨⟨R, hRV⟩, hR, rfl⟩ _ ⟨⟨S, hSV⟩, hS, rfl⟩
  try simp only [Submodule.mem_comap, Submodule.subtype_apply] at hR hS
  rw [secLp_reweight hjk.le]
  refine inner_secLp_eq_zero_of_eigen (i := j) (j := k) _ _ ?_ ?_ hjk.ne
  · have := Module.End.mem_eigenspace_iff.mp (wE_le_eigenspace hjk.le ⟨R, hR, rfl⟩)
    simpa [LopL_apply] using this
  · have := Module.End.mem_eigenspace_iff.mp (E_le_eigenspace k hS)
    simpa [LopL_apply] using this

theorem Esp_orthogonalFamily :
    OrthogonalFamily ℂ (fun k => Esp k) fun k => (Esp k).subtypeₗᵢ := by
  rw [orthogonalFamily_iff_pairwise]
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Esp_ortho h
  · exact (Esp_ortho h).symm

/-! ### Injectivity and dimension -/

theorem ev2_eq_zero_imp {P : R2} (h : ∀ z, ev2 P z = 0) : P = 0 := by
  set φ : R2 →ₐ[ℂ] R2 := aeval ![X 0 + C Complex.I * X 1, X 0 - C Complex.I * X 1]
  set ψ : R2 →ₐ[ℂ] R2 := aeval ![C (1 / 2 : ℂ) * (X 0 + X 1), C (-Complex.I / 2) * (X 0 - X 1)]
  have hI : (C Complex.I * C (-Complex.I / 2) : R2) = C 2⁻¹ := by
    rw [← map_mul]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have h2 : (C (2⁻¹ : ℂ) + C 2⁻¹ : R2) = 1 := by rw [← map_add]; norm_num
  have hψφ : ψ.comp φ = AlgHom.id ℂ R2 := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i
    · simp [φ, ψ]
      linear_combination (X 0 - X 1) * hI + X 0 * h2
    · simp [φ, ψ]
      linear_combination -(X 0 - X 1) * hI + X 1 * h2
  have hev : ∀ a b : ℝ, ∀ Q : R2, eval ![(a : ℂ), b] (φ Q) = ev2 Q (a + b * Complex.I) := by
    intro a b Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [φ, ev2]
    | add p q hp hq => simp only [map_add, hp, hq, ev2]
    | mul_X p i hp =>
      simp only [map_mul, hp, ev2]
      congr 1
      fin_cases i
      · simp [φ]; ring
      · simp [φ, Complex.conj_ofReal]; ring
  have hφ : φ P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, forall_const] at hx
    obtain ⟨a, ha⟩ := hx 0
    obtain ⟨b, hb⟩ := hx 1
    have hx' : x = ![(a : ℂ), b] := by
      funext i; fin_cases i <;> simp [ha, hb]
    rw [hx', hev, h, map_zero]
  have := congrArg (fun f : R2 →ₐ[ℂ] R2 => f P) hψφ
  simp only [AlgHom.comp_apply, hφ, map_zero, AlgHom.id_apply] at this
  exact this.symm

theorem secLp_injective (k : ℕ) : Function.Injective (secLp k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  rw [secLp_apply, Lp.eq_zero_iff_ae_eq_zero] at hP
  have h1 : sec (k + 1) P =ᵐ[muS] 0 := (memLp_sec P.2).coeFn_toLp.symm.trans hP
  rw [ae_muS_iff] at h1
  have h2 : sec (k + 1) P = 0 :=
    ((continuous_sec _ _).ae_eq_iff_eq volume continuous_const).mp h1
  apply Subtype.ext
  apply ev2_eq_zero_imp
  intro z
  have := congrFun h2 z
  simp only [sec, Pi.zero_apply, div_eq_zero_iff, pow_eq_zero_iff', wr_ne_zero, false_and,
    or_false] at this
  exact this

theorem finrank_Esp (k : ℕ) : Module.finrank ℂ (Esp k) = 2 * (k + 1) := by
  rw [Esp, ← (Submodule.equivMapOfInjective _ (secLp_injective k) _).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe (E_le_Vk k)).finrank_eq, finrank_E]

instance (k : ℕ) : FiniteDimensional ℂ (Esp k) :=
  Module.finite_of_finrank_pos (by rw [finrank_Esp]; omega)

/-- Every element of `Esp k` is an eigen-section with eigenvalue `(k+1)²`: it is
`P w^{-(k+1)}` with `P ∈ E k`, `Lop (k+1) P = (k+1)² P`. -/
theorem Esp_eigen {k : ℕ} {f : L2S} (hf : f ∈ Esp k) :
    ∃ P : R2, ∃ hP : P ∈ E k, Lop (k + 1) P = (((k : ℂ) + 1) ^ 2) • P ∧
      f = (memLp_sec (E_le_Vk k hP)).toLp _ := by
  obtain ⟨⟨P, hPV⟩, hP, rfl⟩ := hf
  refine ⟨P, hP, ?_, rfl⟩
  simpa [LopL_apply] using Module.End.mem_eigenspace_iff.mp (E_le_eigenspace k hP)

/-! ### Density, step 1: restrictions of polynomials on `S²` are polynomial sections -/

theorem continuous_stereoInv : Continuous Spectrum.stereoInv := by
  have hN : ∀ z, Spectrum.Nz z ≠ 0 := fun z => (Spectrum.Nz_pos z).ne'
  have hc : Continuous Spectrum.Nz := by unfold Spectrum.Nz; fun_prop
  have h : Continuous fun z => (Spectrum.stereoInv z : Spectrum.E3) := by
    simp only [Spectrum.stereoInv_coe]
    unfold Spectrum.vec3
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (by fun_prop : Continuous fun z : ℂ => 2 * z.re).div hc hN
    · exact (by fun_prop : Continuous fun z : ℂ => 2 * z.im).div hc hN
    · exact (by fun_prop : Continuous fun z : ℂ => z.re ^ 2 + z.im ^ 2 - 1).div hc hN
  exact continuous_induced_rng.2 h

/-- The coordinate numerators: `x_i ∘ σ⁻¹ = N_i(z, z̄)/w`. -/
def Ncoord : Fin 3 → R2 := ![X 0 + X 1, C (-Complex.I) * (X 0 - X 1), X 0 * X 1 - 1]

theorem coord_stereoInv (i : Fin 3) (z : ℂ) :
    (((Spectrum.stereoInv z : Spectrum.E3) i : ℝ) : ℂ) = ev2 (Ncoord i) z / (wr z : ℂ) := by
  have hNz : (Spectrum.Nz z : ℂ) = (wr z : ℂ) := by rw [Spectrum.Nz_eq]; rfl
  rw [Spectrum.stereoInv_coe, ← hNz]
  fin_cases i
  · simp [Ncoord, ev2, Complex.add_conj]
  · simp [Ncoord, ev2, Complex.sub_conj]
    try (ring_nf; rw [Complex.I_sq]; ring)
  · simp [Ncoord, ev2, Complex.mul_conj, Complex.normSq_apply]
    try ring

theorem degreeOf_Ncoord (i : Fin 3) (j : Fin 2) : degreeOf j (Ncoord i) ≤ 1 := by
  have hX : ∀ a : Fin 2, degreeOf j (X a : R2) ≤ 1 := fun a => by
    rw [degreeOf_X]; split_ifs <;> omega
  fin_cases i
  · exact (degreeOf_add_le _ _ _).trans (max_le (hX 0) (hX 1))
  · exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans (max_le (hX 0) (hX 1)))
  · refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [← C_1, degreeOf_C]; omega))
    refine (degreeOf_mul_le _ _ _).trans ?_
    fin_cases j <;> simp [degreeOf_X]

/-- `φ = P(z,z̄) w^{-m}` with `deg_Z P, deg_{Z̄} P ≤ m`. -/
def Good (φ : ℂ → ℂ) : Prop :=
  ∃ m : ℕ, ∃ P : R2, degreeOf 0 P ≤ m ∧ degreeOf 1 P ≤ m ∧ ∀ z, φ z = ev2 P z / (wr z : ℂ) ^ m

theorem degreeOf_wt_pow_mul_le (j : Fin 2) (m : ℕ) (P : R2) :
    degreeOf j (wt ^ m * P) ≤ m + degreeOf j P :=
  (degreeOf_mul_le j _ _).trans (Nat.add_le_add_right ((degreeOf_pow_le j _ _).trans
    (by simpa using Nat.mul_le_mul_left m (degreeOf_wt j))) _)

theorem Good.add {φ ψ : ℂ → ℂ} (hφ : Good φ) (hψ : Good ψ) : Good (φ + ψ) := by
  obtain ⟨m, P, hP0, hP1, hP⟩ := hφ
  obtain ⟨n, Q, hQ0, hQ1, hQ⟩ := hψ
  refine ⟨m + n, wt ^ n * P + wt ^ m * Q, ?_, ?_, fun z => ?_⟩
  · exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_wt_pow_mul_le _ _ _).trans (by omega))
      ((degreeOf_wt_pow_mul_le _ _ _).trans (by omega)))
  · exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_wt_pow_mul_le _ _ _).trans (by omega))
      ((degreeOf_wt_pow_mul_le _ _ _).trans (by omega)))
  · have hw := wr_ne_zero z
    have e : ev2 (wt ^ n * P + wt ^ m * Q) z = (wr z : ℂ) ^ n * ev2 P z + (wr z : ℂ) ^ m * ev2 Q z := by
      simp only [ev2, map_add, map_mul, map_pow]
      rw [show eval ![z, conj z] wt = ev2 wt z from rfl, ev2_wt]
    rw [Pi.add_apply, hP, hQ, e, pow_add]
    field_simp

theorem Good.mul_coord {φ : ℂ → ℂ} (hφ : Good φ) (i : Fin 3) :
    Good (fun z => φ z * (((Spectrum.stereoInv z : Spectrum.E3) i : ℝ) : ℂ)) := by
  obtain ⟨m, P, hP0, hP1, hP⟩ := hφ
  refine ⟨m + 1, P * Ncoord i, ?_, ?_, fun z => ?_⟩
  · exact (degreeOf_mul_le _ _ _).trans (by have := degreeOf_Ncoord i 0; omega)
  · exact (degreeOf_mul_le _ _ _).trans (by have := degreeOf_Ncoord i 1; omega)
  · dsimp only
    rw [hP, coord_stereoInv, pow_succ]
    simp only [ev2, map_mul]
    rw [div_mul_div_comm]

theorem good_restr (p : Spectrum.Poly3) : Good (fun z => ((Spectrum.restr p (Spectrum.stereoInv z) : ℝ) : ℂ)) := by
  simp only [Spectrum.restr_apply]
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C (a : ℂ), by simp, by simp, fun z => by simp [ev2]⟩
  | add p q hp hq =>
    have := hp.add hq
    simpa only [map_add, Complex.ofReal_add] using this
  | mul_X p i hp =>
    have := hp.mul_coord i
    simpa only [map_mul, eval_X, Complex.ofReal_mul] using this

/-- Every polynomial on `S²`, divided by `w`, is a polynomial section. -/
theorem restr_div_w_eq_sec (p : Spectrum.Poly3) :
    ∃ m : ℕ, ∃ P : R2, ∃ _ : P ∈ Vk m,
      ∀ z, sec (m + 1) P z = ((Spectrum.restr p (Spectrum.stereoInv z) : ℝ) : ℂ) / (wr z : ℂ) := by
  obtain ⟨m, P, h0, h1, hP⟩ := good_restr p
  refine ⟨m, P, ⟨h0, h1.trans (Nat.le_succ m)⟩, fun z => ?_⟩
  have := hP z
  dsimp only at this
  rw [this, sec, pow_succ, div_div]

/-! ### Density, step 2: compactly supported functions on `ℂ` as continuous functions on `S²` -/

/-- `g ∘ stereo`, extended by `0` at the north pole. -/
def patch (g : ℂ → ℝ) (ω : Spectrum.S2) : ℝ :=
  if (ω : Spectrum.E3) 2 = 1 then 0 else g (Spectrum.stereo ω)

theorem stereoInv_two_ne_one (z : ℂ) : (Spectrum.stereoInv z : Spectrum.E3) 2 ≠ 1 := by
  rw [Spectrum.stereoInv_coe, Spectrum.vec3_apply2]
  have h := Spectrum.Nz_pos z
  intro h1
  rw [div_eq_one_iff_eq h.ne'] at h1
  unfold Spectrum.Nz at h1; linarith

theorem patch_stereoInv (g : ℂ → ℝ) (z : ℂ) : patch g (Spectrum.stereoInv z) = g z := by
  rw [patch, if_neg (stereoInv_two_ne_one z), Spectrum.stereo_stereoInv]

theorem coord_cont (i : Fin 3) : Continuous fun ω : Spectrum.S2 => (ω : Spectrum.E3) i :=
  (Spectrum.coord i).continuous

theorem continuousAt_stereo {ω : Spectrum.S2} (hω : (ω : Spectrum.E3) 2 ≠ 1) :
    ContinuousAt Spectrum.stereo ω := by
  have e : Spectrum.stereo = fun ω : Spectrum.S2 =>
      ((((ω : Spectrum.E3) 0 / (1 - (ω : Spectrum.E3) 2) : ℝ) : ℂ) +
        (((ω : Spectrum.E3) 1 / (1 - (ω : Spectrum.E3) 2) : ℝ) : ℂ) * Complex.I) := by
    funext ω; apply Complex.ext <;> simp [Spectrum.stereo, -Complex.ofReal_div]
  rw [e]
  have hd : (1 - (ω : Spectrum.E3) 2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  have c2 := ((continuous_const : Continuous fun _ : Spectrum.S2 => (1 : ℝ)).sub
    (coord_cont 2)).continuousAt (x := ω)
  have a := ((coord_cont 0).continuousAt.div c2 hd)
  have b := ((coord_cont 1).continuousAt.div c2 hd)
  exact (Complex.continuous_ofReal.continuousAt.comp a).add
    ((Complex.continuous_ofReal.continuousAt.comp b).mul continuousAt_const)

theorem sum_sq_three (ω : Spectrum.S2) :
    (ω : Spectrum.E3) 0 ^ 2 + (ω : Spectrum.E3) 1 ^ 2 + (ω : Spectrum.E3) 2 ^ 2 = 1 := by
  have := Spectrum.sum_sq_coord ω
  rwa [Fin.sum_univ_three] at this

theorem continuous_patch {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (patch g) := by
  rw [continuous_iff_continuousAt]
  intro ω
  by_cases hω : (ω : Spectrum.E3) 2 = 1
  · obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
    set R' : ℝ := |R| + 1
    have hR'pos : 0 < R' := by positivity
    have hzero : ∀ z : ℂ, R' < ‖z‖ → g z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hmem => by
        have := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_abs_self R]
    set δ : ℝ := 1 / (R' ^ 2 + 1)
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg R']
    have hev : ∀ᶠ ω' : Spectrum.S2 in 𝓝 ω, 1 - δ < ((ω' : Spectrum.S2) : Spectrum.E3) 2 :=
      (coord_cont 2).continuousAt.eventually
        (lt_mem_nhds (show 1 - δ < (ω : Spectrum.E3) 2 by rw [hω]; linarith))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hev] with ω' h'
    rw [patch]
    split_ifs with h2
    · rfl
    · have hs := sum_sq_three ω'
      have hle : (ω' : Spectrum.E3) 2 < 1 := by
        rcases lt_or_gt_of_ne h2 with h | h
        · exact h
        · nlinarith [sq_nonneg ((ω' : Spectrum.E3) 0), sq_nonneg ((ω' : Spectrum.E3) 1)]
      set t := 1 - (ω' : Spectrum.E3) 2
      have ht : 0 < t := by simp only [t]; linarith
      have htδ : t < δ := by simp only [t]; linarith
      have hnorm : ‖Spectrum.stereo ω'‖ ^ 2 =
          ((ω' : Spectrum.E3) 0 ^ 2 + (ω' : Spectrum.E3) 1 ^ 2) / t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Spectrum.stereo, t]
        field_simp
      have hbig : R' ^ 2 < ‖Spectrum.stereo ω'‖ ^ 2 := by
        rw [hnorm, lt_div_iff₀ (by positivity)]
        have h1 : (R' ^ 2 + 1) * t < 1 := by
          have := htδ; simp only [δ] at this
          rwa [lt_div_iff₀ (by positivity), mul_comm] at this
        have h2' : (ω' : Spectrum.E3) 0 ^ 2 + (ω' : Spectrum.E3) 1 ^ 2 = t * (2 - t) := by
          simp only [t]; nlinarith
        rw [h2']
        nlinarith
      exact (hzero _ (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hbig)).symm
  · have hev : ∀ᶠ ω' : Spectrum.S2 in 𝓝 ω, ((ω' : Spectrum.S2) : Spectrum.E3) 2 ≠ 1 :=
      (coord_cont 2).continuousAt.eventually_ne hω
    refine (hg.continuousAt.comp (continuousAt_stereo hω)).congr ?_
    filter_upwards [hev] with ω' h'
    rw [patch, if_neg h']; rfl

/-- `patch g` as an element of `C(S², ℝ)`. -/
def patchC {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) : C(Spectrum.S2, ℝ) :=
  ⟨patch g, continuous_patch hg hgc⟩

/-! ### Density, step 3: the polynomial sections are dense in `L²(S)` (open item 2) -/

theorem inner_toLp_left {f : ℂ → ℂ} (hf : MemLp f 2 muS) (g : L2S) :
    ⟪hf.toLp f, g⟫_ℂ = ∫ z, conj (f z) * g z ∂muS := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z h1
  rw [h1]; simp [mul_comm]

theorem one_mem_Vk0 : (1 : R2) ∈ Vk 0 := by
  rw [mem_Vk, ← C_1, degreeOf_C, degreeOf_C]; omega

/-- **Density**: an element of `L²(S)` orthogonal to all polynomial sections vanishes.
Proof: `F = h/w` is `µ`-integrable and annihilates all `p|_{S²} ∘ σ⁻¹` (`restr_div_w_eq_sec`);
by Stone–Weierstrass on `S²` it annihilates every `c ∘ σ⁻¹`, `c ∈ C(S²)`, in particular every
smooth compactly supported `g` on `ℂ` (`patchC`); hence `F = 0` a.e. -/
theorem eq_zero_of_orthogonal_sections (h : L2S)
    (horth : ∀ k (P : Vk k), ⟪secLp k P, h⟫_ℂ = 0) : h = 0 := by
  set F : ℂ → ℂ := fun z => h z / (wr z : ℂ)
  have hF : Integrable F muS := by
    have := L2.integrable_inner (𝕜 := ℂ) (secLp 0 ⟨1, one_mem_Vk0⟩) h
    refine this.congr ?_
    filter_upwards [(memLp_sec one_mem_Vk0).coeFn_toLp] with z hz
    rw [secLp_apply, hz]
    simp [sec, ev2, F, div_eq_inv_mul, mul_comm]
  have hpoly : ∀ p : Spectrum.Poly3,
      ∫ z, ((Spectrum.restr p (Spectrum.stereoInv z) : ℝ) : ℂ) * F z ∂muS = 0 := by
    intro p
    obtain ⟨m, P, hP, hsec⟩ := restr_div_w_eq_sec p
    have := horth m ⟨P, hP⟩
    rw [secLp_apply, inner_toLp_left] at this
    rw [← this]
    congr 1; funext z
    rw [hsec z]
    simp only [F, map_div₀, Complex.conj_ofReal]
    ring
  have hcont : ∀ c : C(Spectrum.S2, ℝ),
      Continuous fun z => ((c (Spectrum.stereoInv z) : ℝ) : ℂ) :=
    fun c => Complex.continuous_ofReal.comp (c.continuous.comp continuous_stereoInv)
  have hint : ∀ c : C(Spectrum.S2, ℝ),
      Integrable (fun z => ((c (Spectrum.stereoInv z) : ℝ) : ℂ) * F z) muS := fun c =>
    hF.bdd_mul (c := ‖c‖) (hcont c).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Complex.norm_real]; exact c.norm_coe_le_norm _)
  let Λ : C(Spectrum.S2, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun c => ∫ z, ((c (Spectrum.stereoInv z) : ℝ) : ℂ) * F z ∂muS
      map_add' := fun c d => by
        rw [← integral_add (hint c) (hint d)]
        congr 1; funext z; simp [add_mul]
      map_smul' := fun r c => by
        rw [RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
        congr 1; funext z; simp [mul_assoc] }
  have hbound : ∀ c, ‖Λ c‖ ≤ (∫ z, ‖F z‖ ∂muS) * ‖c‖ := fun c => by
    refine (norm_integral_le_of_norm_le (hF.norm.const_mul ‖c‖)
      (ae_of_all _ fun z => ?_)).trans (by rw [integral_const_mul, mul_comm])
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm _) (norm_nonneg _)
  let Λc := Λ.mkContinuous _ hbound
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    Spectrum.restr_separatesPoints
  have hd : Dense (Spectrum.restr.range : Set C(Spectrum.S2, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, hA]
    rfl
  have hall : ∀ c, Λc c = 0 := by
    have := Continuous.ext_on hd Λc.continuous continuous_const (fun c hc => by
      obtain ⟨p, rfl⟩ := hc
      exact hpoly p)
    exact fun c => congrFun this c
  set G : ℂ → ℂ := fun z => ((4 / wr z : ℝ) : ℂ) * F z
  have hG : Integrable G := (integrable_muS_iff F).mp hF
  have hG0 : ∀ᵐ z ∂volume, G z = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable fun g hg hgc => ?_
    have h1 := hall (patchC hg.continuous hgc)
    have h2 : Λc (patchC hg.continuous hgc) = ∫ z, ((g z : ℝ) : ℂ) * F z ∂muS := by
      change Λ (patchC hg.continuous hgc) = _
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, patchC, ContinuousMap.coe_mk,
        patch_stereoInv]
    rw [h2, integral_muS] at h1
    rw [← h1]
    congr 1; funext z
    simp only [G, Complex.real_smul]; ring
  have hh : (h : ℂ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hG0] with z hz
    simp only [G, F, mul_eq_zero, div_eq_zero_iff, Complex.ofReal_eq_zero] at hz
    have hw := (wr_pos z).ne'
    rcases hz with (h4 | h4) | (hz | h4)
    · norm_num at h4
    · exact absurd h4 hw
    · exact hz
    · exact absurd h4 hw
  rw [Lp.eq_zero_iff_ae_eq_zero, ae_muS_iff]
  exact hh

/-! ### The Hilbert sum decomposition -/

theorem secLp_mem_iSup (k : ℕ) (P : Vk k) : secLp k P ∈ ⨆ j, Esp j := by
  obtain ⟨P, hP⟩ := P
  have hP' : P ∈ ⨆ j : Fin (k + 1), wE k j := by rw [iSup_wE_eq_Vk]; exact hP
  suffices H : ∃ h : P ∈ Vk k, secLp k ⟨P, h⟩ ∈ ⨆ j, Esp j by
    obtain ⟨_, h⟩ := H; exact h
  refine Submodule.iSup_induction (fun j : Fin (k + 1) => wE k j)
    (motive := fun x => ∃ h : x ∈ Vk k, secLp k ⟨x, h⟩ ∈ ⨆ j, Esp j) hP' ?_ ?_ ?_
  · intro j x hx
    obtain ⟨R, hR, rfl⟩ := hx
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
    refine ⟨wt_pow_mul_mem_Vk hj (E_le_Vk j hR), ?_⟩
    have e := secLp_reweight hj (E_le_Vk j hR)
    simp only [LinearMap.mulLeft_apply]
    rw [← e]
    exact Submodule.mem_iSup_of_mem (j : ℕ) (secLp_mem_Esp hR)
  · refine ⟨Submodule.zero_mem _, ?_⟩
    have : (⟨0, Submodule.zero_mem _⟩ : Vk k) = 0 := rfl
    rw [this, map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨Submodule.add_mem _ hx1 hy1, ?_⟩
    have : (⟨x + y, Submodule.add_mem _ hx1 hy1⟩ : Vk k) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [this, map_add]; exact Submodule.add_mem _ hx2 hy2

theorem iSup_Esp_orthogonal : (⨆ k, Esp k)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro h hh
  exact eq_zero_of_orthogonal_sections h fun k P =>
    Submodule.inner_right_of_mem_orthogonal (secLp_mem_iSup k P) hh

theorem iSup_Esp_dense : ⊤ ≤ (⨆ k, Esp k).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff]; exact iSup_Esp_orthogonal

/-- **The `L²` spin spectrum on `P¹`**: `L²(S)` is the Hilbert sum of the eigenspaces
`Esp k = E_k w^{-(k+1)}`. -/
theorem isHilbertSum_Esp : IsHilbertSum ℂ (fun k => Esp k) fun k => (Esp k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ Esp_orthogonalFamily iSup_Esp_dense

/-- **Summary**: `L²(S) = ⊕̂_{k ≥ 0} Esp k` (orthogonal Hilbert sum), `dim Esp k = 2(k+1)`, and
`Esp k` consists of the eigen-sections `P w^{-(k+1)}`, `Lop (k+1) P = (k+1)² P`. -/
theorem spin_L2_spectrum :
    IsHilbertSum ℂ (fun k => Esp k) (fun k => (Esp k).subtypeₗᵢ) ∧
      (∀ k, Module.finrank ℂ (Esp k) = 2 * (k + 1)) ∧
      (∀ k, ∀ f ∈ Esp k, ∃ P : R2, ∃ hP : P ∈ E k,
        Lop (k + 1) P = (((k : ℂ) + 1) ^ 2) • P ∧ f = (memLp_sec (E_le_Vk k hP)).toLp _) :=
  ⟨isHilbertSum_Esp, finrank_Esp, fun _ _ hf => Esp_eigen hf⟩

/-- An orthonormal basis of each `Esp k`, indexed by `Fin (2(k+1))`. -/
def espBasis (k : ℕ) : OrthonormalBasis (Fin (2 * (k + 1))) ℂ (Esp k) :=
  (stdOrthonormalBasis ℂ (Esp k)).reindex (finCongr (finrank_Esp k))

/-- The collected family `(k, i) ↦ espBasis k i`. -/
def spinFamily (x : Σ k : ℕ, Fin (2 * (k + 1))) : L2S := (espBasis x.1 x.2 : L2S)

theorem spinFamily_orthonormal : Orthonormal ℂ spinFamily :=
  Esp_orthogonalFamily.orthonormal_sigma_orthonormal (v_family := fun k => espBasis k)
    fun k => (espBasis k).orthonormal

theorem Esp_le_span (k : ℕ) : Esp k ≤ Submodule.span ℂ (Set.range spinFamily) := by
  intro x hx
  have hx' : (⟨x, hx⟩ : Esp k) ∈ Submodule.span ℂ (Set.range (espBasis k)) := by
    rw [← OrthonormalBasis.coe_toBasis, (espBasis k).toBasis.span_eq]; trivial
  have := Submodule.mem_map_of_mem (f := (Esp k).subtype) hx'
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨k, i⟩, rfl⟩

/-- **Hilbert basis of `L²(S)` made of eigen-sections**: `spinBasis (k, i) ∈ Esp k`,
eigenvalue `(k+1)²`, `i < 2(k+1)`. -/
def spinBasis : HilbertBasis (Σ k : ℕ, Fin (2 * (k + 1))) ℂ L2S :=
  HilbertBasis.mk spinFamily_orthonormal
    (iSup_Esp_dense.trans (Submodule.topologicalClosure_mono (iSup_le Esp_le_span)))

theorem spinBasis_mem (x : Σ k : ℕ, Fin (2 * (k + 1))) : spinBasis x ∈ Esp x.1 := by
  rw [spinBasis, HilbertBasis.coe_mk]
  exact (espBasis x.1 x.2).2

end ArithCoh.Jorgenson.ForwardSphere.SpinL2
