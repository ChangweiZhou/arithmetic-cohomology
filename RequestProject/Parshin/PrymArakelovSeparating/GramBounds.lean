import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

noncomputable section
open scoped ComplexOrder MatrixOrder
open Matrix Filter Topology
namespace ArithCoh.Parshin.PrymArakelovSeparating

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form of an actual complex Hermitian matrix. -/
def gramForm (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- Coordinate squared norm, independent of the Gram under consideration. -/
def coordinateEnergy (x : n → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- Scalar matrix, regarded with the Hermitian form order. -/
def scalarGram (c : ℝ) : Matrix n n ℂ := (c : ℂ) • (1 : Matrix n n ℂ)

theorem gram_form_scalar (c : ℝ) (x : n → ℂ) :
    gramForm (scalarGram c) x = c * coordinateEnergy x := by
  simp only [gramForm, scalarGram, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, coordinateEnergy]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_eq_norm_sq (x i)

/-- Matrix order gives the corresponding inequality for every vector. -/
theorem gram_form_mono {A B : Matrix n n ℂ} (h : A ≤ B) (x : n → ℂ) :
    gramForm A x ≤ gramForm B x := by
  have hp := (Matrix.le_iff.mp h).re_dotProduct_nonneg x
  change 0 ≤ (star x ⬝ᵥ ((B - A) *ᵥ x)).re at hp
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

/-- Eigenvalues of an actual Gram obey its scalar form bounds. -/
theorem eigenvalues_sandwich {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {c C : ℝ} (hl : scalarGram c ≤ A) (hu : A ≤ scalarGram C) (i : n) :
    c ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ C := by
  have hnorm : coordinateEnergy (⇑(hA.eigenvectorBasis i)) = 1 := by
    rw [coordinateEnergy, ← EuclideanSpace.norm_sq_eq]
    simpa using congrArg (fun r : ℝ => r ^ 2) (hA.eigenvectorBasis.orthonormal.1 i)
  have hh : gramForm A (⇑(hA.eigenvectorBasis i)) = hA.eigenvalues i :=
    (hA.eigenvalues_eq i).symm
  constructor
  · simpa only [gram_form_scalar, hnorm, mul_one, hh] using gram_form_mono hl (⇑(hA.eigenvectorBasis i))
  · simpa only [gram_form_scalar, hnorm, mul_one, hh] using gram_form_mono hu (⇑(hA.eigenvectorBasis i))

/-- The determinant bounds are deduced from the Hermitian form bounds. -/
theorem gram_determinant_sandwich {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {c C : ℝ} (hc : 0 ≤ c) (hl : scalarGram c ≤ A) (hu : A ≤ scalarGram C) :
    c ^ Fintype.card n ≤ A.det.re ∧ A.det.re ≤ C ^ Fintype.card n := by
  rw [hA.det_eq_prod_eigenvalues]
  rw [← RCLike.ofReal_prod Finset.univ hA.eigenvalues]
  change _ ≤ RCLike.re ((∏ i, hA.eigenvalues i : ℝ) : ℂ) ∧
    RCLike.re ((∏ i, hA.eigenvalues i : ℝ) : ℂ) ≤ _
  constructor
  · simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => hc)
        (fun i (_ : i ∈ Finset.univ) => (eigenvalues_sandwich hA hl hu i).1)
  · simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod
        (fun i (_ : i ∈ Finset.univ) => hc.trans (eigenvalues_sandwich hA hl hu i).1)
        (fun i (_ : i ∈ Finset.univ) => (eigenvalues_sandwich hA hl hu i).2)

/-- Spectral conjugation transports scalar eigenvalue bounds into form order. -/
theorem hermitian_scalar_bounds {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {c C : ℝ} (hc : ∀ i, c ≤ hA.eigenvalues i) (hC : ∀ i, hA.eigenvalues i ≤ C) :
    scalarGram c ≤ A ∧ A ≤ scalarGram C := by
  have hdiag (d : ℝ) : Matrix.diagonal (fun _ : n => (d : ℂ)) = scalarGram d := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, scalarGram, h]
  have hu (d : ℝ) :
      (hA.eigenvectorUnitary : Matrix n n ℂ) * scalarGram d *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = scalarGram d := by
    simp [scalarGram, ← Matrix.star_eq_conjTranspose]
  have he : (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = A := by
    simpa [Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose] using hA.spectral_theorem.symm
  constructor
  · have hd : (diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by simpa using sub_nonneg.mpr (hc i))
    have h := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n ℂ)
    rw [show diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) =
        diagonal (fun i => (hA.eigenvalues i : ℂ)) - scalarGram c by
          rw [← hdiag]; simp [← Matrix.diagonal_sub],
      Matrix.mul_sub, Matrix.sub_mul, he, hu] at h
    exact h
  · have hd : (diagonal (fun i => ((C - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by simpa using sub_nonneg.mpr (hC i))
    have h := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n ℂ)
    rw [show diagonal (fun i => ((C - hA.eigenvalues i : ℝ) : ℂ)) =
        scalarGram C - diagonal (fun i => (hA.eigenvalues i : ℂ)) by
          rw [← hdiag]; simp [← Matrix.diagonal_sub],
      Matrix.mul_sub, Matrix.sub_mul, hu, he] at h
    exact h

/-- Every positive semidefinite matrix is bounded by its trace times the identity. -/
theorem gram_le_trace {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A ≤ scalarGram A.trace.re := by
  apply (hermitian_scalar_bounds hA.1 (c := 0)
    (fun i => hA.eigenvalues_nonneg i) ?_).2
  intro i
  rw [hA.1.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum Finset.univ hA.1.eigenvalues]
  change hA.1.eigenvalues i ≤ RCLike.re ((∑ i, hA.1.eigenvalues i : ℝ) : ℂ)
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Bounded diagonal basis energies yield an upper form bound, without assuming it. -/
theorem gram_diagonal_upper {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {C : ℝ} (hdiag : ∀ i, (A i i).re ≤ C) :
    A ≤ scalarGram ((Fintype.card n : ℝ) * C) := by
  have ht : A.trace.re ≤ (Fintype.card n : ℝ) * C := by
    simpa [Matrix.trace, Complex.re_sum] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdiag i)
  exact le_trans (gram_le_trace hA)
    (by
      change (scalarGram ((Fintype.card n : ℝ) * C) - scalarGram A.trace.re).PosSemidef
      have heq : scalarGram (n := n) ((Fintype.card n : ℝ) * C) - scalarGram A.trace.re =
          scalarGram ((Fintype.card n : ℝ) * C - A.trace.re) := by
        simp [scalarGram, sub_smul]
      rw [heq]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr ht)))

/-- The real determinant is the actual spectral product. -/
theorem hermitian_det_re {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.det.re = ∏ i, hA.eigenvalues i := by
  rw [hA.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod Finset.univ hA.eigenvalues]
  change RCLike.re ((∏ i, hA.eigenvalues i : ℝ) : ℂ) = _
  exact RCLike.ofReal_re _

/-- Positive determinant and a trace bound quantitatively give a lower form bound.
This is a spectral consequence, not a lower-Gram hypothesis. -/
theorem psd_det_trace_lower {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {d C : ℝ} (_hd : 0 < d) (hC : 1 ≤ C)
    (hdet : d ≤ A.det.re) (htrace : A.trace.re ≤ C) :
    scalarGram (d / C ^ Fintype.card n) ≤ A := by
  have hcpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu : ∀ i, hA.1.eigenvalues i ≤ C := by
    intro i
    have h := (eigenvalues_sandwich hA.1
      (show scalarGram 0 ≤ A from by simpa [scalarGram] using hA.nonneg)
      (gram_le_trace hA) i).2
    exact h.trans htrace
  apply (hermitian_scalar_bounds hA.1 ?_ hu).1
  intro i
  have hrest : (∏ j ∈ Finset.univ.erase i, hA.1.eigenvalues j) ≤ C ^ Fintype.card n := by
    calc
      _ ≤ C ^ (Finset.univ.erase i).card := by
        simpa only [Finset.prod_const] using Finset.prod_le_prod
          (fun j (_ : j ∈ Finset.univ.erase i) => hA.eigenvalues_nonneg j)
          (fun j (_ : j ∈ Finset.univ.erase i) => hu j)
      _ ≤ C ^ Fintype.card n :=
        pow_le_pow_right₀ hC (Finset.card_le_card (Finset.erase_subset i Finset.univ))
  rw [hermitian_det_re hA.1,
    ← Finset.mul_prod_erase Finset.univ hA.1.eigenvalues (Finset.mem_univ i)] at hdet
  exact (div_le_iff₀ (pow_pos hcpos _)).mpr
    (hdet.trans (mul_le_mul_of_nonneg_left hrest (hA.eigenvalues_nonneg i)))

/-- Positive definite patch limits produce uniform lower form bounds;
no smallest-eigenvalue convergence is assumed. -/
theorem positive_patch_limit_lower {X : Type*} {l : Filter X}
    {P : X → Matrix n n ℂ} {P₀ : Matrix n n ℂ}
    (hlim : Tendsto P l (𝓝 P₀)) (h₀ : P₀.PosDef)
    (hpsd : ∀ᶠ x in l, (P x).PosSemidef) :
    ∃ c > 0, ∀ᶠ x in l, scalarGram c ≤ P x := by
  have hp : 0 < P₀.det.re := (RCLike.pos_iff.mp h₀.det_pos).1
  have hdetcont : Continuous (fun A : Matrix n n ℂ => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have htracecont : Continuous (fun A : Matrix n n ℂ => A.trace.re) := by
    unfold Matrix.trace
    fun_prop
  have hdlim : Tendsto (fun x => (P x).det.re) l (𝓝 P₀.det.re) :=
    hdetcont.continuousAt.tendsto.comp hlim
  have htlim : Tendsto (fun x => (P x).trace.re) l (𝓝 P₀.trace.re) :=
    htracecont.continuousAt.tendsto.comp hlim
  let d := P₀.det.re / 2
  let C := max 1 (P₀.trace.re + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hClim : P₀.trace.re < C := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hdlim' : ∀ᶠ x in l, d ≤ (P x).det.re :=
    (hdlim.eventually (eventually_gt_nhds (show d < P₀.det.re by dsimp [d]; linarith))).mono
      (fun x hx => hx.le)
  have htlim' : ∀ᶠ x in l, (P x).trace.re ≤ C :=
    (htlim.eventually (eventually_lt_nhds hClim)).mono (fun x hx => hx.le)
  refine ⟨d / C ^ Fintype.card n, div_pos hd (pow_pos (lt_of_lt_of_le zero_lt_one hC) _), ?_⟩
  filter_upwards [hpsd, hdlim', htlim'] with x hx hdx htx
  exact psd_det_trace_lower hx hd hC hdx htx

/-- Exponential normalization dictated by stable frame weights. -/
def exponentialScale (rate : n → ℝ) (L : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => Complex.ofReal (Real.exp (rate i * L)))

/-- Rescaling an actual Hermitian Gram by its real diagonal frame. -/
def exponentialGram (rate : n → ℝ) (L : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  exponentialScale rate L * H * exponentialScale rate L

theorem exponential_scale_inverse (rate : n → ℝ) (L : ℝ) :
    exponentialScale rate L * exponentialScale (fun i => -rate i) L = 1 := by
  rw [exponentialScale, exponentialScale, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
      ← Real.exp_add]
    rw [show rate i * L + -rate i * L = 0 by ring]
    simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Normalization and recovery are exact matrix identities. -/
theorem exponential_gram_recovery (rate : n → ℝ) (L : ℝ) (G : Matrix n n ℂ) :
    exponentialGram rate L (exponentialGram (fun i => -rate i) L G) = G := by
  have hDS := exponential_scale_inverse rate L
  have hSD : exponentialScale (fun i => -rate i) L * exponentialScale rate L = 1 := by
    simpa only [neg_neg] using exponential_scale_inverse (fun i => -rate i) L
  unfold exponentialGram
  calc
    _ = (exponentialScale rate L * exponentialScale (fun i => -rate i) L) * G *
        (exponentialScale (fun i => -rate i) L * exponentialScale rate L) := by
      noncomm_ring
    _ = G := by rw [hDS, hSD, one_mul, mul_one]

/-- Exponential factor of the actual frame determinant, in any finite rank. -/
theorem exponential_scale_det (rate : n → ℝ) (L : ℝ) :
    (exponentialScale rate L).det = Complex.ofReal (Real.exp ((∑ i, rate i) * L)) := by
  rw [exponentialScale, Matrix.det_diagonal, ← Complex.ofReal_prod]
  congr 1
  rw [← Real.exp_sum, Finset.sum_mul]

/-- The determinant weight follows from the actual matrix rescaling. -/
theorem exponential_gram_det (rate : n → ℝ) (L : ℝ) (H : Matrix n n ℂ) :
    (exponentialGram rate L H).det.re =
      Real.exp (2 * (∑ i, rate i) * L) * H.det.re := by
  rw [exponentialGram, Matrix.det_mul, Matrix.det_mul, exponential_scale_det]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  rw [mul_assoc, mul_comm H.det.re, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Positive scalar sandwich yields a bounded logarithmic remainder;
no determinant estimate or normalized matrix limit is an input. -/
theorem exponential_gram_log_bounds (rate : n → ℝ) (L : ℝ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {c C : ℝ} (hc : 0 < c) (_hC : 0 < C)
    (hl : scalarGram c ≤ H) (hu : H ≤ scalarGram C) :
    (Fintype.card n : ℝ) / 2 * Real.log c ≤
      Real.log (exponentialGram rate L H).det.re / 2 - (∑ i, rate i) * L ∧
    Real.log (exponentialGram rate L H).det.re / 2 - (∑ i, rate i) * L ≤
      (Fintype.card n : ℝ) / 2 * Real.log C := by
  have hd := gram_determinant_sandwich hH hc.le hl hu
  have hpos : 0 < H.det.re := lt_of_lt_of_le (pow_pos hc _) hd.1
  have hlogl := Real.log_le_log (pow_pos hc _) hd.1
  have hlogu := Real.log_le_log hpos hd.2
  rw [Real.log_pow] at hlogl hlogu
  rw [exponential_gram_det, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  constructor <;> linarith

/-- Same log estimate stated directly for the actual Gram and its normalization. -/
theorem actual_gram_log_bounds (rate : n → ℝ) (L : ℝ) (G : Matrix n n ℂ)
    (hH : (exponentialGram (fun i => -rate i) L G).IsHermitian)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : scalarGram c ≤ exponentialGram (fun i => -rate i) L G)
    (hu : exponentialGram (fun i => -rate i) L G ≤ scalarGram C) :
    (Fintype.card n : ℝ) / 2 * Real.log c ≤
      Real.log G.det.re / 2 - (∑ i, rate i) * L ∧
    Real.log G.det.re / 2 - (∑ i, rate i) * L ≤
      (Fintype.card n : ℝ) / 2 * Real.log C := by
  simpa only [exponential_gram_recovery] using
    exponential_gram_log_bounds rate L hH hc hC hl hu

/-- Two restriction directions and four complementary directions. -/
def separatingArakelovRates : Fin 6 → ℝ := ![4/9, 4/9, 1/9, 1/9, 1/9, 1/9]

theorem separating_arakelov_rate_sum : ∑ i, separatingArakelovRates i = (4/3 : ℝ) := by
  norm_num [separatingArakelovRates, Fin.sum_univ_succ]

theorem separating_arakelov_gram_det (L : ℝ) (H : Matrix (Fin 6) (Fin 6) ℂ) :
    (exponentialGram separatingArakelovRates L H).det.re =
      Real.exp ((8/3 : ℝ) * L) * H.det.re := by
  rw [exponential_gram_det, separating_arakelov_rate_sum]
  norm_num

theorem separating_arakelov_log_bounds (L : ℝ) {H : Matrix (Fin 6) (Fin 6) ℂ}
    (hH : H.IsHermitian) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : scalarGram c ≤ H) (hu : H ≤ scalarGram C) :
    3 * Real.log c ≤
      Real.log (exponentialGram separatingArakelovRates L H).det.re / 2 - (4/3 : ℝ) * L ∧
    Real.log (exponentialGram separatingArakelovRates L H).det.re / 2 - (4/3 : ℝ) * L ≤
      3 * Real.log C := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, separating_arakelov_rate_sum,
    show (6 : ℝ) / 2 = 3 by norm_num] using
      exponential_gram_log_bounds separatingArakelovRates L hH hc hC hl hu

end ArithCoh.Parshin.PrymArakelovSeparating
