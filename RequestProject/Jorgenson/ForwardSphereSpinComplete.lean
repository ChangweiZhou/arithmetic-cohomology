module

public import RequestProject.Jorgenson.ForwardSphereSpinMult

/-!
# Completeness of the polynomial spin spectrum on `S = O(-1)` (polynomial sections)

`V_k` = polynomials of bidegree `≤ (k, k+1)` in `(Z, Z̄)`, i.e. the polynomial sections
`P w^{-(k+1)}`; `wE k j = w^{k-j} E_j` (`P w^{-(j+1)} = (w^{k-j} P) w^{-(k+1)}`).

* `Lop_wt_pow_mul`: `Lop (n+m) (w^m P) = w^m Lop n P` (same section, other weight);
* `wE_le_eigenspace`: `w^{k-j}E_j` is in the `(j+1)²`-eigenspace of `Lop (k+1)`;
* `vfam_linearIndependent`: the `(k+1)(k+2)` vectors `w^{k-j} c^{(j)}_i` are joint
  eigenvectors of `Lop (k+1) + i·Eu` with distinct eigenvalues;
* `finrank_Vk`: `dim V_k = (k+1)(k+2) = Σ_{j≤k} 2(j+1)` (`sum_finrank_wE`);
* `iSup_wE_eq_Vk`, `wE_iSupIndep`: `V_k = ⊕_{j≤k} w^{k-j} E_j`;
* `Vk_eigen_classification`, `Vk_spectrum`, `Vk_inf_eigenspace`,
  `finrank_Vk_inf_eigenspace`: every nonzero eigen-section in `V_k` has eigenvalue `(j+1)²`,
  `j ≤ k`, and the `(j+1)²`-eigenspace in `V_k` is `w^{k-j}E_j`, of dimension `2(j+1)`;
* `Lop_mem_Vk`: `V_k` is `Lop (k+1)`-stable;
* `Lop_reweight`: `Lop (k+1) (w^{k-j} P) = w^{k-j} Lop (j+1) P`;
* `Vk_directSum`, `directSumEquivVk`: `⊕_{j≤k} w^{k-j}E_j → R2` is injective with range `V_k`;
* `Vk_inf_eigenspace_top`, `finrank_Vk_inf_eigenspace_top`: the `(k+1)²`-eigenspace on `V_k`
  is `E_k`, of dimension `2(k+1)`.

Not done here: density of the polynomial sections in `L²(S)` and symmetry of the
d-Laplacian on smooth sections (the analogue of ForwardSphereSpectrumComplete), which would
upgrade this to the full `L²` spectrum.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.SpinComplete

open SpinGeometric SpinMult

/-! ### Reweighting: `(w P) w^{-(n+1)} = P w^{-n}` -/

theorem Lop_wt_mul (n : ℕ) (P : R2) : Lop (n + 1) (wt * P) = wt * Lop n P := by
  simp only [Lop, Q1, wt, Derivation.leibniz, map_add, map_sub, pderiv_X, pderiv_C,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, smul_eq_mul, pderiv_one,
    mul_zero, add_zero, zero_add, mul_one, Nat.cast_add, Nat.cast_one, map_one]
  ring

theorem Lop_wt_pow_mul (m n : ℕ) (P : R2) : Lop (n + m) (wt ^ m * P) = wt ^ m * Lop n P := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', mul_assoc, Lop_wt_mul, ih, mul_assoc]

theorem Eu_wt_pow_mul (m : ℕ) (P : R2) : Eu (wt ^ m * P) = wt ^ m * Eu P := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Eu_wt]; simp [smul_eq_mul]

theorem wt_ne_zero : wt ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h
  simp [wt] at this

/-! ### Polynomial sections of weight level `k`: bidegree `≤ (k, k+1)` -/

/-- `V_k`: polynomials `P` with `deg_Z P ≤ k`, `deg_{Z̄} P ≤ k + 1`; these are the polynomial
sections `P w^{-(k+1)}` of `S = O(-1)` that are smooth at `∞` (and contain all `Φ_{k,a}`). -/
def Vk (k : ℕ) : Submodule ℂ R2 where
  carrier := {P | degreeOf 0 P ≤ k ∧ degreeOf 1 P ≤ k + 1}
  add_mem' {P Q} hP hQ :=
    ⟨(degreeOf_add_le 0 P Q).trans (max_le hP.1 hQ.1),
      (degreeOf_add_le 1 P Q).trans (max_le hP.2 hQ.2)⟩
  zero_mem' := by simp
  smul_mem' c P hP := by
    rw [smul_eq_C_mul]
    exact ⟨(degreeOf_C_mul_le P 0 c).trans hP.1, (degreeOf_C_mul_le P 1 c).trans hP.2⟩

theorem mem_Vk {k : ℕ} {P : R2} : P ∈ Vk k ↔ degreeOf 0 P ≤ k ∧ degreeOf 1 P ≤ k + 1 :=
  Iff.rfl

theorem degreeOf_wt (i : Fin 2) : degreeOf i wt ≤ 1 := by
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · rw [← C_1, degreeOf_C]; omega
  · refine (degreeOf_mul_le i _ _).trans ?_
    fin_cases i <;> simp [degreeOf_X]

theorem wt_pow_mul_mem_Vk {j k : ℕ} (hjk : j ≤ k) {P : R2} (hP : P ∈ Vk j) :
    wt ^ (k - j) * P ∈ Vk k := by
  have h : ∀ i : Fin 2, degreeOf i (wt ^ (k - j) * P) ≤ (k - j) + degreeOf i P := fun i =>
    (degreeOf_mul_le i _ _).trans (Nat.add_le_add_right ((degreeOf_pow_le i _ _).trans
      (by simpa using Nat.mul_le_mul_left (k - j) (degreeOf_wt i))) _)
  exact ⟨(h 0).trans (by have := hP.1; omega), (h 1).trans (by have := hP.2; omega)⟩

theorem Phi_mem_Vk (k : ℕ) (a : ℂ) : Phi k a ∈ Vk k := by
  have h1 : ∀ i : Fin 2, degreeOf i (C a * X 1 + 1 : R2) ≤ if i = 1 then 1 else 0 := by
    intro i
    refine (degreeOf_add_le i _ _).trans (max_le ((degreeOf_C_mul_le _ i a).trans ?_) ?_)
    · fin_cases i <;> simp [degreeOf_X]
    · rw [← C_1, degreeOf_C]; omega
  have h2 : ∀ i : Fin 2, degreeOf i (C a - X 0 : R2) ≤ if i = 0 then 1 else 0 := by
    intro i
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]; omega
    · fin_cases i <;> simp [degreeOf_X]
  have h : ∀ i : Fin 2, degreeOf i (Phi k a) ≤
      (k + 1) * (if i = 1 then 1 else 0) + k * (if i = 0 then 1 else 0) := fun i =>
    (degreeOf_mul_le i _ _).trans (add_le_add ((degreeOf_pow_le i _ _).trans
      (Nat.mul_le_mul_left _ (h1 i))) ((degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left _ (h2 i))))
  exact ⟨(h 0).trans (by simp), (h 1).trans (by simp)⟩

theorem E_le_Vk (k : ℕ) : E k ≤ Vk k := by
  rw [E, Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact Phi_mem_Vk k a


/-- The monomials `Z^a Z̄^b`, `a ≤ k`, `b ≤ k + 1`. -/
def monoSet (k : ℕ) : Finset R2 :=
  ((Finset.range (k + 1) ×ˢ Finset.range (k + 2)).image
    (fun x : ℕ × ℕ => Finsupp.single (0 : Fin 2) x.1 + Finsupp.single 1 x.2)).image
    (fun d => monomial d (1 : ℂ))

theorem card_monoSet_le (k : ℕ) : (monoSet k).card ≤ (k + 1) * (k + 2) :=
  Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))

theorem Vk_le_span (k : ℕ) : Vk k ≤ Submodule.span ℂ (monoSet k : Set R2) := by
  intro P hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have e : monomial d (coeff d P) = coeff d P • monomial d (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have h0 := (monomial_le_degreeOf 0 hd).trans hP.1
  have h1 := (monomial_le_degreeOf 1 hd).trans hP.2
  refine Finset.mem_image.mpr ⟨d, Finset.mem_image.mpr ⟨(d 0, d 1), ?_, ?_⟩, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_range]; omega
  · ext i; fin_cases i <;> simp

instance (k : ℕ) : FiniteDimensional ℂ (Vk k) :=
  Submodule.finiteDimensional_of_le (Vk_le_span k)

theorem finrank_Vk_le (k : ℕ) : Module.finrank ℂ (Vk k) ≤ (k + 1) * (k + 2) :=
  (Submodule.finrank_mono (Vk_le_span k)).trans
    ((finrank_span_finset_le_card _).trans (card_monoSet_le k))


/-! ### The reweighted multiplicity spaces `w^{k-j} E_j` -/

theorem mulLeft_wt_pow_injective (m : ℕ) :
    Function.Injective (LinearMap.mulLeft ℂ (wt ^ m : R2)) :=
  mul_right_injective₀ (pow_ne_zero _ wt_ne_zero)

/-- `w^{k-j} E_j`: the sections `Φ_{j,a} w^{-(j+1)} = (w^{k-j} Φ_{j,a}) w^{-(k+1)}`. -/
def wE (k j : ℕ) : Submodule ℂ R2 := (E j).map (LinearMap.mulLeft ℂ (wt ^ (k - j)))

theorem finrank_wE (k j : ℕ) : Module.finrank ℂ (wE k j) = 2 * (j + 1) := by
  rw [wE, ← (Submodule.equivMapOfInjective _ (mulLeft_wt_pow_injective (k - j)) (E j)).finrank_eq,
    finrank_E]

theorem wE_le_eigenspace {k j : ℕ} (hj : j ≤ k) :
    wE k j ≤ Module.End.eigenspace (LopL (k + 1)) (((j : ℂ) + 1) ^ 2) := by
  rintro _ ⟨P, hP, rfl⟩
  have hP' := Module.End.mem_eigenspace_iff.mp (E_le_eigenspace j hP)
  rw [LopL_apply] at hP'
  rw [Module.End.mem_eigenspace_iff, LopL_apply, LinearMap.mulLeft_apply,
    show k + 1 = (j + 1) + (k - j) by omega, Lop_wt_pow_mul, hP', mul_smul_comm]

theorem wE_le_Vk {k j : ℕ} (hj : j ≤ k) : wE k j ≤ Vk k := by
  rintro _ ⟨P, hP, rfl⟩
  exact wt_pow_mul_mem_Vk hj (E_le_Vk j hP)

/-! ### A joint eigenbasis of `V_k` -/

/-- Index set `{(j, i) | j ≤ k, i < 2(j+1)}`. -/
abbrev Idx (k : ℕ) := Σ j : Fin (k + 1), Fin (2 * (j : ℕ) + 2)

theorem card_Idx (k : ℕ) : Fintype.card (Idx k) = (k + 1) * (k + 2) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * j + 2) (k + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- `v_{j,i} = w^{k-j} c^{(j)}_i`. -/
def vfam (k : ℕ) (x : Idx k) : R2 := wt ^ (k - x.1) * cf x.1 x.2

theorem vfam_mem_wE (k : ℕ) (x : Idx k) : vfam k x ∈ wE k x.1 :=
  ⟨cf x.1 x.2, cf_mem_E _ _, rfl⟩

/-- `Lop (k+1) + i·Eu`, whose eigenvalues separate the pairs `(j, i)`. -/
def Tk (k : ℕ) : Module.End ℂ R2 := LopL (k + 1) + Complex.I • (Eu : R2 →ₗ[ℂ] R2)

def muT (k : ℕ) (x : Idx k) : ℂ := ((x.1 : ℂ) + 1) ^ 2 + Complex.I * ((x.1 : ℂ) - (x.2 : ℕ))

theorem muT_injective (k : ℕ) : Function.Injective (muT k) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  simp only [muT, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, sq] at h
  simp at h
  obtain ⟨h1, h2⟩ := h
  have hj : (j : ℕ) = j' := by
    have : ((j : ℝ) + 1) * ((j : ℝ) + 1) = ((j' : ℝ) + 1) * ((j' : ℝ) + 1) := by linarith
    have h3 : (j : ℝ) = j' := by nlinarith
    exact_mod_cast h3
  obtain rfl : j = j' := Fin.ext hj
  have hi : (i : ℕ) = i' := by
    have : ((i : ℕ) : ℝ) = (i' : ℕ) := by linarith
    exact_mod_cast this
  obtain rfl : i = i' := Fin.ext hi
  rfl

theorem vfam_hasEigenvector (k : ℕ) (x : Idx k) : (Tk k).HasEigenvector (muT k x) (vfam k x) := by
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have hL := Module.End.mem_eigenspace_iff.mp
      (wE_le_eigenspace (Nat.lt_succ_iff.mp x.1.2) (vfam_mem_wE k x))
    have hE : Eu (vfam k x) = (((x.1 : ℕ) : ℂ) - (x.2 : ℕ)) • vfam k x := by
      rw [vfam, Eu_wt_pow_mul, Eu_cf, mul_smul_comm]
    simp only [Tk, muT, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe, hL, hE,
      add_smul, mul_smul]
  · exact mul_ne_zero (pow_ne_zero _ wt_ne_zero) (cf_ne_zero _ _ (by omega))

theorem vfam_linearIndependent (k : ℕ) : LinearIndependent ℂ (vfam k) :=
  Module.End.eigenvectors_linearIndependent' (Tk k) (muT k) (muT_injective k) (vfam k)
    (vfam_hasEigenvector k)


/-! ### The decomposition `V_k = ⊕_{j ≤ k} w^{k-j} E_j` -/

theorem span_vfam_le_iSup (k : ℕ) :
    Submodule.span ℂ (Set.range (vfam k)) ≤ ⨆ j : Fin (k + 1), wE k j := by
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_iSup_of_mem x.1 (vfam_mem_wE k x)

theorem iSup_wE_le_Vk (k : ℕ) : (⨆ j : Fin (k + 1), wE k j) ≤ Vk k :=
  iSup_le fun j => wE_le_Vk (Nat.lt_succ_iff.mp j.2)

theorem span_vfam_eq_Vk (k : ℕ) : Submodule.span ℂ (Set.range (vfam k)) = Vk k := by
  refine Submodule.eq_of_le_of_finrank_le ((span_vfam_le_iSup k).trans (iSup_wE_le_Vk k)) ?_
  rw [finrank_span_eq_card (vfam_linearIndependent k), card_Idx]
  exact finrank_Vk_le k

/-- **Dimension of `V_k`**: `(k+1)(k+2) = Σ_{j ≤ k} 2(j+1)`. -/
theorem finrank_Vk (k : ℕ) : Module.finrank ℂ (Vk k) = (k + 1) * (k + 2) := by
  rw [← span_vfam_eq_Vk, finrank_span_eq_card (vfam_linearIndependent k), card_Idx]

theorem sum_finrank_wE (k : ℕ) :
    ∑ j : Fin (k + 1), Module.finrank ℂ (wE k j) = Module.finrank ℂ (Vk k) := by
  simp only [finrank_wE, finrank_Vk]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (j + 1)) (k + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Decomposition**: `V_k = ⨆_{j ≤ k} w^{k-j} E_j`. -/
theorem iSup_wE_eq_Vk (k : ℕ) : (⨆ j : Fin (k + 1), wE k j) = Vk k :=
  le_antisymm (iSup_wE_le_Vk k) ((span_vfam_eq_Vk k).symm.le.trans (span_vfam_le_iSup k))

theorem sq_succ_injective : Function.Injective (fun j : ℕ => ((j : ℂ) + 1) ^ 2) := by
  intro j j' h
  simp only at h
  have h' : (((j + 1) ^ 2 : ℕ) : ℂ) = (((j' + 1) ^ 2 : ℕ) : ℂ) := by push_cast; exact h
  have := Nat.pow_left_injective (two_ne_zero) (Nat.cast_injective h')
  omega

/-- **Directness**: the pieces `w^{k-j} E_j` are independent (distinct eigenvalues). -/
theorem wE_iSupIndep (k : ℕ) : iSupIndep (fun j : Fin (k + 1) => wE k j) := by
  have hinj : Function.Injective (fun j : Fin (k + 1) => (((j : ℕ) : ℂ) + 1) ^ 2) :=
    fun a b h => Fin.ext (sq_succ_injective h)
  have h := (Module.End.eigenspaces_iSupIndep (LopL (k + 1))).comp hinj
  exact h.mono fun j => wE_le_eigenspace (Nat.lt_succ_iff.mp j.2)

/-- **Classification**: a nonzero eigen-section `P w^{-(k+1)}`, `P ∈ V_k`, of the
d-Laplacian has eigenvalue `(j+1)²` for some `j ≤ k`, and `P ∈ w^{k-j} E_j`. -/
theorem Vk_eigen_classification {k : ℕ} {P : R2} (hP : P ∈ Vk k) {μ : ℂ}
    (hμ : Lop (k + 1) P = μ • P) (hne : P ≠ 0) :
    ∃ j ≤ k, μ = ((j : ℂ) + 1) ^ 2 ∧ P ∈ wE k j := by
  have hPe : P ∈ Module.End.eigenspace (LopL (k + 1)) μ := Module.End.mem_eigenspace_iff.mpr hμ
  have hdisj := Module.End.eigenspaces_iSupIndep (LopL (k + 1)) μ
  rw [← iSup_wE_eq_Vk] at hP
  by_cases hex : ∃ j : Fin (k + 1), μ = ((j : ℂ) + 1) ^ 2
  · obtain ⟨j0, hj0⟩ := hex
    rw [iSup_split_single _ j0] at hP
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hP
    have hzle : (⨆ (j : Fin (k + 1)) (_ : j ≠ j0), wE k j) ≤
        ⨆ (ν : ℂ) (_ : ν ≠ μ), Module.End.eigenspace (LopL (k + 1)) ν := by
      refine iSup₂_le fun j hj => le_iSup₂_of_le (((j : ℂ) + 1) ^ 2) ?_
        (wE_le_eigenspace (Nat.lt_succ_iff.mp j.2))
      rw [hj0]; intro h
      exact hj (Fin.ext (sq_succ_injective h))
    have hy' : y ∈ Module.End.eigenspace (LopL (k + 1)) μ := by
      rw [hj0]; exact wE_le_eigenspace (Nat.lt_succ_iff.mp j0.2) hy
    have hz' : z ∈ Module.End.eigenspace (LopL (k + 1)) μ := by
      have := Submodule.sub_mem _ hPe hy'; simpa using this
    have hz0 : z = 0 := (Submodule.disjoint_def.mp hdisj) z hz' (hzle hz)
    subst hz0
    exact ⟨j0, Nat.lt_succ_iff.mp j0.2, hj0, by simpa using hy⟩
  · push_neg at hex
    exfalso; apply hne
    refine (Submodule.disjoint_def.mp hdisj) P hPe ?_
    have hle : (⨆ j : Fin (k + 1), wE k j) ≤
        ⨆ (ν : ℂ) (_ : ν ≠ μ), Module.End.eigenspace (LopL (k + 1)) ν :=
      iSup_le fun j => le_iSup₂_of_le ((((j : ℕ) : ℂ) + 1) ^ 2) (hex j).symm
        (wE_le_eigenspace (Nat.lt_succ_iff.mp j.2))
    exact hle hP

/-- The `(j+1)²`-eigenspace of the d-Laplacian on `V_k` is exactly `w^{k-j} E_j`. -/
theorem Vk_inf_eigenspace {k j : ℕ} (hj : j ≤ k) :
    Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) (((j : ℂ) + 1) ^ 2) = wE k j := by
  refine le_antisymm ?_ (le_inf (wE_le_Vk hj) (wE_le_eigenspace hj))
  rintro P ⟨hP, hPe⟩
  by_cases hne : P = 0
  · rw [hne]; exact Submodule.zero_mem _
  obtain ⟨j', _, hj', hP'⟩ :=
    Vk_eigen_classification hP (Module.End.mem_eigenspace_iff.mp hPe) hne
  rwa [sq_succ_injective hj'.symm] at hP'

/-- **Spectrum on `V_k`**: `μ` is an eigenvalue iff `μ = (j+1)²` with `j ≤ k`. -/
theorem Vk_spectrum (k : ℕ) (μ : ℂ) :
    (∃ P ∈ Vk k, P ≠ 0 ∧ Lop (k + 1) P = μ • P) ↔ ∃ j ≤ k, μ = ((j : ℂ) + 1) ^ 2 := by
  constructor
  · rintro ⟨P, hP, hne, hμ⟩
    obtain ⟨j, hj, h, _⟩ := Vk_eigen_classification hP hμ hne
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, rfl⟩
    let x : Idx k := ⟨⟨j, by omega⟩, ⟨0, by omega⟩⟩
    have hx : vfam k x ∈ wE k j := vfam_mem_wE k x
    exact ⟨vfam k x, wE_le_Vk hj hx, (vfam_hasEigenvector k x).2,
      Module.End.mem_eigenspace_iff.mp (wE_le_eigenspace hj hx)⟩

/-- The `(j+1)²`-eigenspace on `V_k` has dimension `2(j+1)`. -/
theorem finrank_Vk_inf_eigenspace {k j : ℕ} (hj : j ≤ k) :
    Module.finrank ℂ (Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) (((j : ℂ) + 1) ^ 2) :
      Submodule ℂ R2) = 2 * (j + 1) := by
  rw [Vk_inf_eigenspace hj, finrank_wE]

/-- `V_k` is `Lop (k+1)`-stable. -/
theorem Lop_mem_Vk {k : ℕ} {P : R2} (hP : P ∈ Vk k) : Lop (k + 1) P ∈ Vk k := by
  rw [← iSup_wE_eq_Vk] at hP ⊢
  rw [← LopL_apply]
  refine Submodule.iSup_induction (fun j : Fin (k + 1) => wE k j)
    (motive := fun P => LopL (k + 1) P ∈ ⨆ j : Fin (k + 1), wE k j) hP ?_ ?_ ?_
  · intro j P hP
    rw [Module.End.mem_eigenspace_iff.mp (wE_le_eigenspace (Nat.lt_succ_iff.mp j.2) hP)]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j hP)
  · simp
  · intro P Q hP hQ; rw [map_add]; exact Submodule.add_mem _ hP hQ

/-! ### Summary statements -/

/-- Reweighting in the form `Lop (k+1) (w^{k-j} P) = w^{k-j} Lop (j+1) P` (`j ≤ k`):
`P w^{-(j+1)} = (w^{k-j} P) w^{-(k+1)}` as sections. -/
theorem Lop_reweight {j k : ℕ} (hj : j ≤ k) (P : R2) :
    Lop (k + 1) (wt ^ (k - j) * P) = wt ^ (k - j) * Lop (j + 1) P := by
  rw [show k + 1 = (j + 1) + (k - j) by omega, Lop_wt_pow_mul]

/-- `Lop (k+1)` restricted to `V_k`. -/
def LopVk (k : ℕ) : Module.End ℂ (Vk k) :=
  (LopL (k + 1)).restrict fun _ hP => Lop_mem_Vk hP

/-- **Internal direct sum**: the summation map `⊕_{j ≤ k} w^{k-j} E_j → R2` is injective
with range `V_k`, i.e. `V_k = ⊕_{j ≤ k} w^{k-j} E_j`. -/
theorem Vk_directSum (k : ℕ) :
    Function.Injective (DirectSum.coeLinearMap fun j : Fin (k + 1) => wE k j) ∧
      LinearMap.range (DirectSum.coeLinearMap fun j : Fin (k + 1) => wE k j) = Vk k :=
  ⟨(wE_iSupIndep k).dfinsupp_lsum_injective,
    DirectSum.range_coeLinearMap.trans (iSup_wE_eq_Vk k)⟩

/-- The resulting linear isomorphism `⊕_{j ≤ k} w^{k-j} E_j ≃ V_k`. -/
def directSumEquivVk (k : ℕ) :
    (DirectSum (Fin (k + 1)) fun j => wE k j) ≃ₗ[ℂ] Vk k :=
  (LinearEquiv.ofInjective _ (Vk_directSum k).1).trans (LinearEquiv.ofEq _ _ (Vk_directSum k).2)

/-- Dimension check: `Σ_{j ≤ k} 2(j+1) = (k+1)(k+2)`. -/
theorem sum_two_mul_succ (k : ℕ) : ∑ j ∈ Finset.range (k + 1), 2 * (j + 1) = (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Top eigenvalue on `V_k`**: the `(k+1)²`-eigenspace of `Lop (k+1)` on `V_k` is `E_k`,
of dimension `2(k+1)`. -/
theorem Vk_inf_eigenspace_top (k : ℕ) :
    Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) (((k : ℂ) + 1) ^ 2) = E k := by
  rw [Vk_inf_eigenspace le_rfl, wE, Nat.sub_self, pow_zero]
  ext P; simp

theorem finrank_Vk_inf_eigenspace_top (k : ℕ) :
    Module.finrank ℂ (Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) (((k : ℂ) + 1) ^ 2) :
      Submodule ℂ R2) = 2 * (k + 1) := by
  rw [Vk_inf_eigenspace_top, finrank_E]

end ArithCoh.Jorgenson.ForwardSphere.SpinComplete
