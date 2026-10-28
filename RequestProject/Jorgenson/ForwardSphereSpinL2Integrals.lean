module

public import RequestProject.Jorgenson.ForwardSphereSpinComplete
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Integrals of polynomial sections of `O(-1)` and symmetry of the d-Laplacian

Notation: `w = 1 + |z|²` (`wr`), `ev2 P z = P(z, z̄)`, and `Iw N P = ∫_ℂ P(z,z̄) w^{-N} dA`.

* `integrable_kern`: `P(z,z̄) w^{-N}` is integrable if every monomial has degree `≤ 2N-3`.
* `Iw_monomial`: rotation invariance kills `z^a z̄^b`, `a ≠ b`; `Iw = J a N` on `|z|^{2a}`.
* `J_recursion`: `(s+1) J s N = (N-s-2) J (s+1) N` (one-variable integration by parts).
* `stokes`: `Iw N (w ∂_Z R) = (N-1) Iw N (Z̄ R)` when `deg R ≤ 2N-4` (`∫ ∂_z (R w^{1-N}) = 0`).
* `starP`: `P̄(z,z̄) = conj P(z,z̄)` (`ev2_starP`).
* `totalDegree_Q1`: the top corner of `w ∂_{Z̄} P - (k+1) Z P` cancels on `V_k`.
* `Iw_Lop_mul_starP`: `∫ (Lop P) Q̄ w^{-(2k+3)} = ∫ (Q1 P) conj(Q1 Q) w^{-(2k+3)}`, i.e.
  `⟨Δf, g⟩ = ∫ w ∂̄f conj(∂̄g)`; hence **`Lop_symm_poly`**: `Lop (k+1)` is symmetric on `V_k`.
-/

@[expose] public noncomputable section

open MvPolynomial MeasureTheory Filter Topology ComplexConjugate Set

namespace ArithCoh.Jorgenson.ForwardSphere.SpinL2

open SpinGeometric SpinMult SpinComplete

/-- `w = 1 + |z|²`. -/
def wr (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2

theorem wr_pos (z : ℂ) : 0 < wr z := by unfold wr; positivity

theorem wr_ne_zero (z : ℂ) : (wr z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wr_pos z).ne'

theorem continuous_wr : Continuous wr := by unfold wr; fun_prop

/-- `P(z, z̄)`. -/
def ev2 (P : R2) (z : ℂ) : ℂ := MvPolynomial.eval ![z, conj z] P

theorem continuous_ev2 (P : R2) : Continuous (ev2 P) :=
  (MvPolynomial.continuous_eval P).comp (by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact Complex.continuous_conj)

theorem ev2_wt (z : ℂ) : ev2 wt z = (wr z : ℂ) := by
  simp [ev2, wt, wr, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The integrand `P(z,z̄) w^{-N}`. -/
def kern (N : ℕ) (P : R2) (z : ℂ) : ℂ := ev2 P z / (wr z : ℂ) ^ N

/-- `Iw N P = ∫_ℂ P(z, z̄) w^{-N} dA`. -/
def Iw (N : ℕ) (P : R2) : ℂ := ∫ z, kern N P z

/-! ### Integrability -/

theorem bound_aux {m N : ℕ} (h : m + 3 ≤ 2 * N) (x : ℝ) (hx : 0 ≤ x) :
    x ^ m / (1 + x ^ 2) ^ N ≤ 2 ^ N * (1 + x) ^ (-(3 : ℝ)) := by
  have h1x : 1 ≤ 1 + x := by linarith
  rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_le_iff₀ (by positivity), mul_comm, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have e1 : x ^ m * (1 + x) ^ 3 ≤ (1 + x) ^ (2 * N) := by
    calc x ^ m * (1 + x) ^ 3 ≤ (1 + x) ^ m * (1 + x) ^ 3 := by
          gcongr; linarith
      _ = (1 + x) ^ (m + 3) := by rw [pow_add]
      _ ≤ (1 + x) ^ (2 * N) := pow_le_pow_right₀ h1x h
  have e2 : (1 + x) ^ (2 * N) ≤ 2 ^ N * (1 + x ^ 2) ^ N := by
    rw [pow_mul, ← mul_pow]
    gcongr
    nlinarith [sq_nonneg (x - 1)]
  nlinarith [e1, e2]

theorem integrable_bound : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(3 : ℝ))) := by
  apply integrable_one_add_norm
  simp; norm_num

/-- A polynomial all of whose monomials have total degree `≤ 2N - 3`. -/
def DegOK (N : ℕ) (P : R2) : Prop := ∀ d ∈ P.support, d 0 + d 1 + 3 ≤ 2 * N

theorem ev2_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) (z : ℂ) :
    ev2 (monomial d c) z = c * z ^ d 0 * conj z ^ d 1 := by
  simp [ev2, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem norm_kern_monomial (N : ℕ) (d : Fin 2 →₀ ℕ) (c : ℂ) (z : ℂ) :
    ‖kern N (monomial d c) z‖ = ‖c‖ * (‖z‖ ^ (d 0 + d 1) / (1 + ‖z‖ ^ 2) ^ N) := by
  rw [kern, ev2_monomial, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (wr_pos z), wr]
  simp [pow_add, mul_div_assoc]; ring

theorem integrable_kern_monomial {N : ℕ} (d : Fin 2 →₀ ℕ) (c : ℂ) (h : d 0 + d 1 + 3 ≤ 2 * N) :
    Integrable (kern N (monomial d c)) := by
  refine Integrable.mono' ((integrable_bound.const_mul (2 ^ N)).const_mul ‖c‖) ?_ ?_
  · exact ((continuous_ev2 _).div ((Complex.continuous_ofReal.comp continuous_wr).pow N) fun z => pow_ne_zero _ (wr_ne_zero z)) |>.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_kern_monomial]
    exact mul_le_mul_of_nonneg_left (bound_aux h _ (norm_nonneg z)) (norm_nonneg c)

theorem kern_add (N : ℕ) (P Q : R2) : kern N (P + Q) = kern N P + kern N Q := by
  funext z; simp [kern, ev2, add_div]

theorem kern_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → R2) :
    kern N (∑ i ∈ s, f i) = ∑ i ∈ s, kern N (f i) := by
  funext z; simp [kern, ev2, Finset.sum_div]

theorem kern_smul (N : ℕ) (c : ℂ) (P : R2) : kern N (c • P) = c • kern N P := by
  funext z; simp [kern, ev2, smul_eq_C_mul, mul_div_assoc]

theorem integrable_kern {N : ℕ} {P : R2} (h : DegOK N P) : Integrable (kern N P) := by
  rw [P.as_sum, kern_sum]
  exact integrable_finset_sum' _ fun d hd => integrable_kern_monomial d _ (h d hd)

/-! ### Values on monomials: rotation invariance and the radial integrals -/

/-- `J s N = ∫_ℂ |z|^{2s} w^{-N} dA`. -/
def J (s N : ℕ) : ℝ := ∫ z : ℂ, ‖z‖ ^ (2 * s) / (1 + ‖z‖ ^ 2) ^ N

theorem integral_rotation (a : Circle) (f : ℂ → ℂ) : ∫ z, f (a * z) = ∫ z, f z := by
  have := (rotation a).measurePreserving.integral_comp
    (rotation a).toHomeomorph.measurableEmbedding f
  simpa using this

theorem kern_monomial_rot (N : ℕ) (d : Fin 2 →₀ ℕ) (c : ℂ) (a : Circle) (z : ℂ) :
    kern N (monomial d c) (a * z) = ((a : ℂ) ^ d 0 * conj (a : ℂ) ^ d 1) * kern N (monomial d c) z := by
  have hw : wr (a * z) = wr z := by simp [wr]
  simp only [kern, ev2_monomial, hw, map_mul, mul_pow]
  ring

theorem Iw_monomial_offdiag (N : ℕ) (d : Fin 2 →₀ ℕ) (c : ℂ) (h : d 0 ≠ d 1) :
    Iw N (monomial d c) = 0 := by
  set m : ℝ := (d 0 : ℝ) - d 1
  have hm : m ≠ 0 := by simp only [m, sub_ne_zero]; exact_mod_cast h
  set a : Circle := Circle.exp (Real.pi / m)
  have hfac : (a : ℂ) ^ d 0 * conj (a : ℂ) ^ d 1 = -1 := by
    simp only [a, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [← Complex.exp_pi_mul_I]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have : ((Real.pi / m : ℝ) : ℂ) * ((d 0 : ℂ) - d 1) = Real.pi := by
      have hm' : ((d 0 : ℂ) - d 1) = (m : ℂ) := by simp [m]
      rw [hm', ← Complex.ofReal_mul, div_mul_cancel₀ _ hm]
    linear_combination Complex.I * this
  have := integral_rotation a (kern N (monomial d c))
  simp only [kern_monomial_rot, hfac, neg_one_mul, integral_neg] at this
  rw [Iw]
  linear_combination -this / 2

theorem Iw_monomial_diag (N s : ℕ) (c : ℂ) (d : Fin 2 →₀ ℕ) (h0 : d 0 = s) (h1 : d 1 = s) :
    Iw N (monomial d c) = c * (J s N : ℂ) := by
  have e : kern N (monomial d c) =
      fun z : ℂ => c * ((‖z‖ ^ (2 * s) / (1 + ‖z‖ ^ 2) ^ N : ℝ) : ℂ) := by
    funext z
    rw [kern, ev2_monomial, h0, h1, mul_assoc, ← mul_pow, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp [wr, pow_mul, mul_div_assoc]
  rw [Iw, e, integral_const_mul, J, integral_complex_ofReal]

theorem Iw_monomial (N : ℕ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    Iw N (monomial d c) = if d 0 = d 1 then c * (J (d 0) N : ℂ) else 0 := by
  split_ifs with h
  · exact Iw_monomial_diag N (d 0) c d rfl h.symm
  · exact Iw_monomial_offdiag N d c h

/-! ### The radial recursion `(s+1) J s N = (N-s-2) J (s+1) N` -/

theorem integrable_radial {m N : ℕ} (h : m + 3 ≤ 2 * N) :
    Integrable (fun z : ℂ => ‖z‖ ^ m / (1 + ‖z‖ ^ 2) ^ N) := by
  refine Integrable.mono' (integrable_bound.const_mul (2 ^ N))
    ((Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity).aestronglyMeasurable) ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact bound_aux h _ (norm_nonneg z)

theorem J_eq (s N : ℕ) : J s N = 2 * (volume.real (Metric.ball (0 : ℂ) 1)) *
    ∫ y in Ioi (0 : ℝ), y * (y ^ (2 * s) / (1 + y ^ 2) ^ N) := by
  have := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun y : ℝ => y ^ (2 * s) / (1 + y ^ 2) ^ N)
  simp only [Complex.finrank_real_complex, smul_eq_mul, nsmul_eq_mul] at this
  rw [J, this]; norm_num; ring

theorem integrableOn_radial {m N : ℕ} (h : 2 * m + 3 ≤ 2 * N) :
    IntegrableOn (fun y : ℝ => y * (y ^ (2 * m) / (1 + y ^ 2) ^ N)) (Ioi 0) := by
  have := (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y : ℝ => y ^ (2 * m) / (1 + y ^ 2) ^ N)).mp (integrable_radial h)
  simpa [Complex.finrank_real_complex] using this

theorem radial_recursion (s t : ℕ) :
    ((s : ℝ) + 1) * ∫ y in Ioi (0 : ℝ), y * (y ^ (2 * s) / (1 + y ^ 2) ^ (s + 3 + t)) =
      ((t : ℝ) + 1) * ∫ y in Ioi (0 : ℝ), y * (y ^ (2 * (s + 1)) / (1 + y ^ 2) ^ (s + 3 + t)) := by
  set N := s + 3 + t
  set g : ℝ → ℝ := fun y => y ^ (2 * s + 2) / (1 + y ^ 2) ^ (s + 2 + t)
  set j0 : ℝ → ℝ := fun y => y * (y ^ (2 * s) / (1 + y ^ 2) ^ N)
  set j1 : ℝ → ℝ := fun y => y * (y ^ (2 * (s + 1)) / (1 + y ^ 2) ^ N)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (2 * (s + 1) * j0 y - 2 * (t + 1) * j1 y) y := by
    intro y _
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h1 := hasDerivAt_pow (2 * s + 2) y
    have h2 := ((hasDerivAt_pow 2 y).const_add 1).pow (s + 2 + t)
    have := h1.div h2 (pow_ne_zero _ hpos.ne')
    convert this using 1
    simp only [j0, j1, N, Pi.pow_apply, show 2 * s + 2 - 1 = 2 * s + 1 by omega,
      show s + 2 + t - 1 = s + 1 + t by omega, show 2 - 1 = 1 by rfl]
    push_cast
    field_simp
    ring
  have hint0 : IntegrableOn j0 (Ioi 0) := integrableOn_radial (by omega)
  have hint1 : IntegrableOn j1 (Ioi 0) := integrableOn_radial (by omega)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hu : Tendsto (fun y : ℝ => 1 / (1 + y ^ 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with y hy
      positivity
    · filter_upwards [eventually_ge_atTop 0] with y hy
      have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
      simp only [g]
      rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
      calc y ^ (2 * s + 2) * (1 + y ^ 2) = (y ^ 2) ^ (s + 1) * (1 + y ^ 2) := by ring
        _ ≤ (1 + y ^ 2) ^ (s + 1) * (1 + y ^ 2) := by gcongr; linarith
        _ = (1 + y ^ 2) ^ (s + 2) := by ring
        _ ≤ (1 + y ^ 2) ^ (s + 2 + t) := pow_le_pow_right₀ (by nlinarith [sq_nonneg y]) (by omega)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (((hint0.const_mul _).sub (hint1.const_mul _))) hlim
  rw [integral_sub (hint0.const_mul _) (hint1.const_mul _), integral_const_mul,
    integral_const_mul] at hI
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hI
  linarith

theorem J_recursion (s t : ℕ) :
    ((s : ℝ) + 1) * J s (s + 3 + t) = ((t : ℝ) + 1) * J (s + 1) (s + 3 + t) := by
  rw [J_eq, J_eq]
  have := radial_recursion s t
  linear_combination (2 * (volume.real (Metric.ball (0 : ℂ) 1))) * this

/-! ### `Iw` on the monomials `c Z^i Z̄^j` -/

/-- `c Z^i Z̄^j`. -/
def mono (i j : ℕ) (c : ℂ) : R2 := C c * X 0 ^ i * X 1 ^ j

theorem monomial_eq_mono (d : Fin 2 →₀ ℕ) (c : ℂ) : monomial d c = mono (d 0) (d 1) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mono, mul_assoc]

theorem mono_eq_monomial (i j : ℕ) (c : ℂ) :
    mono i j c = monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
  rw [monomial_eq_mono]; simp

theorem Iw_mono (N i j : ℕ) (c : ℂ) :
    Iw N (mono i j c) = if i = j then c * (J i N : ℂ) else 0 := by
  rw [mono_eq_monomial, Iw_monomial]; simp

theorem integrable_kern_mono {N i j : ℕ} (c : ℂ) (h : i + j + 3 ≤ 2 * N) :
    Integrable (kern N (mono i j c)) := by
  rw [mono_eq_monomial]; exact integrable_kern_monomial _ _ (by simpa using h)

theorem kern_zero (N : ℕ) : kern N 0 = 0 := by funext z; simp [kern, ev2]

theorem Iw_add {N : ℕ} {P Q : R2} (hP : Integrable (kern N P)) (hQ : Integrable (kern N Q)) :
    Iw N (P + Q) = Iw N P + Iw N Q := by
  rw [Iw, kern_add]; exact integral_add hP hQ

theorem Iw_sub {N : ℕ} {P Q : R2} (hP : Integrable (kern N P)) (hQ : Integrable (kern N Q)) :
    Iw N (P - Q) = Iw N P - Iw N Q := by
  have hk : kern N (P - Q) = kern N P - kern N Q := by funext z; simp [kern, ev2, sub_div]
  rw [Iw, hk]; exact integral_sub hP hQ

theorem Iw_smul (N : ℕ) (c : ℂ) (P : R2) : Iw N (c • P) = c * Iw N P := by
  rw [Iw, kern_smul]; simp [Iw, integral_const_mul]

theorem Iw_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → R2)
    (h : ∀ i ∈ s, Integrable (kern N (f i))) : Iw N (∑ i ∈ s, f i) = ∑ i ∈ s, Iw N (f i) := by
  rw [Iw, kern_sum]
  simp only [Finset.sum_apply]
  rw [integral_finset_sum _ h]; rfl

theorem integrable_kern_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → R2)
    (h : ∀ i ∈ s, Integrable (kern N (f i))) : Integrable (kern N (∑ i ∈ s, f i)) := by
  rw [kern_sum]; exact integrable_finset_sum' _ h

/-! ### The Stokes identity `∫ ∂_z (R w^{1-N}) = 0`, in polynomial form -/

theorem stokes_mono {N i j : ℕ} (c : ℂ) (h : i + j + 4 ≤ 2 * N) :
    Integrable (kern N (wt * pderiv 0 (mono i j c))) ∧
      Integrable (kern N (X 1 * mono i j c)) ∧
      Iw N (wt * pderiv 0 (mono i j c)) = ((N : ℂ) - 1) * Iw N (X 1 * mono i j c) := by
  have hX : X 1 * mono i j c = mono i (j + 1) c := by simp only [mono]; ring
  rcases i with _ | p
  · have h0 : pderiv 0 (mono 0 j c) = 0 := by
      simp [mono, pderiv_X, Pi.single_apply]
    rw [h0, mul_zero, hX, kern_zero]
    refine ⟨integrable_zero _ _ _, integrable_kern_mono _ (by omega), ?_⟩
    rw [Iw_mono, if_neg (by omega), Iw, kern_zero]; simp
  · have hd : wt * pderiv 0 (mono (p + 1) j c) = mono p j (c * (p + 1)) + mono (p + 1) (j + 1) (c * (p + 1)) := by
      simp only [mono, wt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
        Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, smul_eq_mul, nsmul_eq_mul,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, Nat.add_sub_cancel, map_mul, map_add,
        map_natCast, map_one]
      push_cast
      ring
    have hi1 := integrable_kern_mono (N := N) (i := p) (j := j) (c * (p + 1)) (by omega)
    have hi2 := integrable_kern_mono (N := N) (i := p + 1) (j := j + 1) (c * (p + 1)) (by omega)
    rw [hd, hX]
    refine ⟨by rw [kern_add]; exact hi1.add hi2, integrable_kern_mono _ (by omega), ?_⟩
    rw [Iw_add hi1 hi2, Iw_mono, Iw_mono, Iw_mono]
    by_cases hpj : p = j
    · subst hpj
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      obtain ⟨t, rfl⟩ : ∃ t, N = p + 3 + t := ⟨N - (p + 3), by omega⟩
      have := J_recursion p t
      have hc : ((p + 3 + t : ℕ) : ℂ) - 1 = (p + 1 : ℂ) + (t + 1) := by push_cast; ring
      rw [hc]
      have hC : ((p : ℂ) + 1) * (J p (p + 3 + t) : ℂ) = ((t : ℂ) + 1) * (J (p + 1) (p + 3 + t)) := by
        exact_mod_cast this
      push_cast
      linear_combination c * hC
    · rw [if_neg hpj, if_neg (by omega), if_neg (by omega)]; ring

/-- **Stokes in polynomial form**: if all monomials of `R` have total degree `≤ 2N - 4`, then
`∫ (w ∂_Z R − (N−1) Z̄ R) w^{-N} = ∫ ∂_z (R w^{1-N}) = 0`. -/
theorem stokes {N : ℕ} {R : R2} (h : ∀ d ∈ R.support, d 0 + d 1 + 4 ≤ 2 * N) :
    Integrable (kern N (wt * pderiv 0 R)) ∧ Integrable (kern N (X 1 * R)) ∧
      Iw N (wt * pderiv 0 R) = ((N : ℂ) - 1) * Iw N (X 1 * R) := by
  have e : R = ∑ d ∈ R.support, mono (d 0) (d 1) (coeff d R) := by
    conv_lhs => rw [R.as_sum]
    simp only [monomial_eq_mono]
  have e1 : wt * pderiv 0 R = ∑ d ∈ R.support, wt * pderiv 0 (mono (d 0) (d 1) (coeff d R)) := by
    conv_lhs => rw [e]
    rw [map_sum, Finset.mul_sum]
  have e2 : X 1 * R = ∑ d ∈ R.support, X 1 * mono (d 0) (d 1) (coeff d R) := by
    conv_lhs => rw [e]
    rw [Finset.mul_sum]
  have hm := fun d (hd : d ∈ R.support) => stokes_mono (N := N) (coeff d R) (h d hd)
  rw [e1, e2]
  refine ⟨integrable_kern_sum _ _ fun d hd => (hm d hd).1,
    integrable_kern_sum _ _ fun d hd => (hm d hd).2.1, ?_⟩
  rw [Iw_sum _ _ fun d hd => (hm d hd).1, Iw_sum _ _ fun d hd => (hm d hd).2.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd => (hm d hd).2.2

/-! ### Conjugation `P ↦ P̄`: `P̄(z, z̄) = conj (P(z, z̄))` -/

/-- Conjugate the coefficients and swap `Z ↔ Z̄`. -/
def starP : R2 →+* R2 :=
  (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

theorem starP_C (a : ℂ) : starP (C a) = C (conj a) := by simp [starP]

theorem starP_X0 : starP (X 0) = X 1 := by simp [starP]

theorem starP_X1 : starP (X 1) = X 0 := by simp [starP]

theorem starP_starP (P : R2) : starP (starP P) = P := by
  have : starP.comp starP = RingHom.id R2 := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [starP_C]
    · intro i; fin_cases i <;> simp [starP_X0, starP_X1]
  exact congrArg (fun f : R2 →+* R2 => f P) this

theorem ev2_starP (P : R2) (z : ℂ) : ev2 (starP P) z = conj (ev2 P z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev2, starP_C]
  | add p q hp hq => simp only [map_add, ev2] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, ev2] at *
    rw [hp]
    fin_cases i <;> simp [starP_X0, starP_X1]

theorem starP_wt : starP wt = wt := by simp [wt, starP_X0, starP_X1, mul_comm]

theorem starP_pderiv1 (P : R2) : starP (pderiv 1 P) = pderiv 0 (starP P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [starP_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;>
      simp [Derivation.leibniz, hp, starP_X0, starP_X1, pderiv_X, Pi.single_apply, smul_eq_mul]

theorem starP_Q1 (n : ℕ) (P : R2) :
    starP (Q1 n P) = wt * pderiv 0 (starP P) - C (n : ℂ) * X 1 * starP P := by
  simp [Q1, starP_wt, starP_pderiv1, starP_X0, starP_C]

theorem kern_starP (N : ℕ) (P : R2) (z : ℂ) : kern N (starP P) z = conj (kern N P z) := by
  simp [kern, ev2_starP, map_div₀]

theorem Iw_starP (N : ℕ) (P : R2) : Iw N (starP P) = conj (Iw N P) := by
  simp only [Iw, kern_starP]; exact integral_conj

/-! ### Degree bookkeeping -/

theorem sum_eq_add (d : Fin 2 →₀ ℕ) : (d.sum fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

theorem degOK_of_totalDegree {N : ℕ} {P : R2} (h : P.totalDegree + 3 ≤ 2 * N) : DegOK N P :=
  fun d hd => by have := le_totalDegree hd; rw [sum_eq_add] at this; omega

theorem integrable_kern_of_totalDegree {N : ℕ} {P : R2} (h : P.totalDegree + 3 ≤ 2 * N) :
    Integrable (kern N P) := integrable_kern (degOK_of_totalDegree h)

theorem totalDegree_starP (P : R2) : (starP P).totalDegree ≤ P.totalDegree := by
  refine (totalDegree_rename_le _ _).trans ?_
  exact Finset.sup_mono (support_map_subset _ _)

theorem totalDegree_le_of_mem_Vk {k : ℕ} {P : R2} (hP : P ∈ Vk k) : P.totalDegree ≤ 2 * k + 1 := by
  refine Finset.sup_le fun d hd => ?_
  rw [sum_eq_add]
  have h0 := (monomial_le_degreeOf 0 hd).trans hP.1
  have h1 := (monomial_le_degreeOf 1 hd).trans hP.2
  omega

theorem totalDegree_mono_le (i j : ℕ) (c : ℂ) : (mono i j c).totalDegree ≤ i + j := by
  refine (totalDegree_mul _ _).trans ?_
  refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C c).le
    (totalDegree_X_pow _ _).le)) (totalDegree_X_pow _ _).le).trans ?_
  omega

theorem Q1_add (n : ℕ) (P Q : R2) : Q1 n (P + Q) = Q1 n P + Q1 n Q := by
  simp only [Q1, map_add]; ring

theorem Q1_smul (n : ℕ) (c : ℂ) (P : R2) : Q1 n (c • P) = c • Q1 n P := by
  simp only [Q1, smul_eq_C_mul, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
  ring

/-- `Q1 (k+1)` (i.e. `w ∂_{z̄}` on sections of level `k+1`) does not raise the total degree
of `V_k` above `2k+1`: the top corner cancels. -/
theorem totalDegree_Q1 {k : ℕ} {P : R2} (hP : P ∈ Vk k) : (Q1 (k + 1) P).totalDegree ≤ 2 * k + 1 := by
  have hspan := Vk_le_span k hP
  clear hP
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
    simp only [Finset.mem_product, Finset.mem_range] at hab
    rw [← mono_eq_monomial]
    rcases b with _ | b
    · have e : Q1 (k + 1) (mono a 0 1) = mono (a + 1) 0 (-((k : ℂ) + 1)) := by
        simp [Q1, mono, pderiv_X, Pi.single_apply]; push_cast; ring
      rw [e]; exact (totalDegree_mono_le _ _ _).trans (by omega)
    · have e : Q1 (k + 1) (mono a (b + 1) 1) =
          mono a b ((b : ℂ) + 1) + mono (a + 1) (b + 1) ((b : ℂ) - k) := by
        simp only [Q1, mono, wt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
          Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, smul_eq_mul, nsmul_eq_mul,
          mul_zero, add_zero, zero_add, mul_one, Nat.add_sub_cancel, map_mul, map_add,
          map_natCast, map_one, map_sub, Derivation.map_one_eq_zero]
        push_cast
        ring
      rw [e]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_mono_le _ _ _).trans (by omega)) ?_)
      by_cases hb : b = k
      · subst hb; simp [mono]
      · exact (totalDegree_mono_le _ _ _).trans (by omega)
  | zero => simp [Q1]
  | add x y _ _ hx hy =>
    rw [Q1_add]; exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Q1_smul]; exact (totalDegree_smul_le _ _).trans hx

/-! ### Symmetry of the d-Laplacian on polynomial sections -/

theorem kern_sub (N : ℕ) (P Q : R2) : kern N (P - Q) = kern N P - kern N Q := by
  funext z; simp [kern, ev2, sub_div]

theorem support_bound_of_totalDegree {M : ℕ} {R : R2} (h : R.totalDegree ≤ M) :
    ∀ d ∈ R.support, d 0 + d 1 ≤ M :=
  fun d hd => by have := le_totalDegree hd; rw [sum_eq_add] at this; omega

/-- `⟨Lop f, g⟩ = ∫ w ∂̄f · conj(∂̄g)` on polynomial sections `f = P w^{-(k+1)}`,
`g = Q w^{-(k+1)}`, `P, Q ∈ V_k` (integration by parts, `stokes`). -/
theorem Iw_Lop_mul_starP {k : ℕ} {P Q : R2} (hP : P ∈ Vk k) (hQ : Q ∈ Vk k) :
    Iw (2 * k + 3) (Lop (k + 1) P * starP Q) =
      Iw (2 * k + 3) (Q1 (k + 1) P * starP (Q1 (k + 1) Q)) := by
  set A := Q1 (k + 1) P
  set S := starP Q
  set R := A * S
  have hA : A.totalDegree ≤ 2 * k + 1 := totalDegree_Q1 hP
  have hS : S.totalDegree ≤ 2 * k + 1 := (totalDegree_starP Q).trans (totalDegree_le_of_mem_Vk hQ)
  have hR : R.totalDegree ≤ 4 * k + 2 := (totalDegree_mul A S).trans (by omega)
  obtain ⟨h1, h2, h3⟩ := stokes (N := 2 * k + 3) (R := R)
    fun d hd => by have := support_bound_of_totalDegree hR d hd; omega
  have hpoly : Lop (k + 1) P * S =
      A * starP (Q1 (k + 1) Q) - (wt * pderiv 0 R - ((2 * k + 2 : ℕ) : ℂ) • (X 1 * R)) := by
    rw [starP_Q1]
    simp only [Lop, R, A, S, Derivation.leibniz, smul_eq_C_mul, smul_eq_mul, map_natCast]
    push_cast
    ring
  have hL : (Lop (k + 1) P).totalDegree ≤ 2 * k + 1 := totalDegree_le_of_mem_Vk (Lop_mem_Vk hP)
  have hB : (A * starP (Q1 (k + 1) Q)).totalDegree ≤ 4 * k + 2 :=
    (totalDegree_mul A _).trans (by
      have : (starP (Q1 (k + 1) Q)).totalDegree ≤ 2 * k + 1 :=
        (totalDegree_starP (Q1 (k + 1) Q)).trans (totalDegree_Q1 hQ)
      omega)
  have iB := integrable_kern_of_totalDegree (N := 2 * k + 3) (P := A * starP (Q1 (k + 1) Q))
    (by omega)
  have iX : Integrable (kern (2 * k + 3) (((2 * k + 2 : ℕ) : ℂ) • (X 1 * R))) := by
    rw [kern_smul]; exact h2.smul _
  have iD : Integrable (kern (2 * k + 3) (wt * pderiv 0 R - ((2 * k + 2 : ℕ) : ℂ) • (X 1 * R))) := by
    rw [kern_sub]; exact h1.sub iX
  rw [hpoly, Iw_sub iB iD, Iw_sub h1 iX, Iw_smul, h3]
  push_cast
  ring

/-- **Symmetry of `Lop (k+1)` on `V_k`** for the `L²` pairing
`⟪P, Q⟫ = ∫ P(z,z̄) conj(Q(z,z̄)) w^{-(2k+3)} dA` of the sections
`P w^{-(k+1)}, Q w^{-(k+1)}` (line metric `w`, area `w^{-2} dA`). -/
theorem Lop_symm_poly {k : ℕ} {P Q : R2} (hP : P ∈ Vk k) (hQ : Q ∈ Vk k) :
    Iw (2 * k + 3) (Lop (k + 1) P * starP Q) = Iw (2 * k + 3) (P * starP (Lop (k + 1) Q)) := by
  rw [Iw_Lop_mul_starP hP hQ]
  have e1 : P * starP (Lop (k + 1) Q) = starP (Lop (k + 1) Q * starP P) := by
    rw [map_mul, starP_starP, mul_comm]
  have e2 : Q1 (k + 1) P * starP (Q1 (k + 1) Q) = starP (Q1 (k + 1) Q * starP (Q1 (k + 1) P)) := by
    rw [map_mul, starP_starP, mul_comm]
  rw [e1, e2, Iw_starP, Iw_starP, Iw_Lop_mul_starP hQ hP]

end ArithCoh.Jorgenson.ForwardSphere.SpinL2
