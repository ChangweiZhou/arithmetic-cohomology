module

public import RequestProject.Jorgenson.ForwardSphereZetaRemainder
public import RequestProject.Jorgenson.ForwardSphereZetaContinuationCore
public import Mathlib.Algebra.MvPolynomial.Funext
public import RequestProject.Jorgenson.ForwardSphereScalarSpectralInputs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The spectrum of the round-sphere Laplacian

This module discharges the classical input "Δ_O on the round sphere has eigenvalues n(n+1)
with multiplicity 2n+1" used by the genus-zero evaluation (`ForwardJorgensonGenusZero`,
`ForwardSphereZetaContinuationCore`).

* `P n`: homogeneous polynomials of degree `n` on ℝ³ (`MvPolynomial (Fin 3) ℝ`),
  `finrank_P : dim P n = (n+2).choose 2`.
* `lap`: the Euclidean Laplacian `∑ ∂ᵢ²` on polynomials; `H n = P n ⊓ ker lap`.
* Fischer inner product `fischer`, for which `|x|²·` is adjoint to `lap`; hence
  `H_sup_R2P : H (n+2) ⊔ |x|² P n = P (n+2)` (direct: `H_inf_R2P`),
  `lapHom_surjective`, and `finrank_H : dim H n = 2n+1`.
* `sphericalLaplacian f x := Δ (f ∘ (y ↦ y/|y|)) x` with Mathlib's Laplacian `Δ` on
  `EuclideanSpace ℝ (Fin 3)`; `sphericalLaplacian_restr` is the identity
  `Δ_S (p|_S) = (Δp)|_S − n(n+1) p|_S` for `p ∈ P n`, so
  `sphericalLaplacian_harmonic : −Δ_S (h|_S) = n(n+1) h|_S` for `h ∈ H n`.
* `finrank_sphericalHarmonics`: restriction to `S²` is injective on `H n`, so the
  eigenspaces of restricted harmonics have dimension exactly `2n+1`.
* Completeness: `harmonicSpan_dense` (uniform density in `C(S²)`, Stone–Weierstrass) and
  `harmonicSpan_dense_L2`, `eq_zero_of_orthogonal_harmonics` (density in `L²(S², σ)`,
  σ = `volume.toSphere`).
* Orthogonality: `integral_harmonic_mul_eq_zero` / `inner_toLp_harmonic_eq_zero`, via Gaussian
  integration by parts (`gaussL_pderiv`), Green's identity (`gaussL_harmonic_mul`) and polar
  coordinates (`gaussL_polar`).
* Connection: `sphere_spectral_table`, `sphereModeTerm_eq_spectral`,
  `sphereSpectralZeta_eq_spectral`.
-/

@[expose] public noncomputable section

open MvPolynomial Finsupp Filter Topology Laplacian InnerProductSpace MeasureTheory

namespace ArithCoh.Jorgenson.ForwardSphere.Spectrum

/-! ### Multi-indices and homogeneous polynomials in three variables -/

/-- Real polynomials in the three coordinates of ℝ³. -/
abbrev Poly3 := MvPolynomial (Fin 3) ℝ

/-- Total degree of a multi-index. -/
def mdeg (d : Fin 3 →₀ ℕ) : ℕ := ∑ i, d i

theorem mdeg_add (d e : Fin 3 →₀ ℕ) : mdeg (d + e) = mdeg d + mdeg e := by
  simp [mdeg, Finset.sum_add_distrib]

theorem mdeg_single (i : Fin 3) (k : ℕ) : mdeg (single i k) = k := by
  simp [mdeg, Finsupp.single_apply]

theorem mdeg_eq_zero {d : Fin 3 →₀ ℕ} : mdeg d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _)
    simpa using this
  · rintro rfl; simp [mdeg]

/-- The finite set of multi-indices of total degree `n`, built recursively by
splitting on the exponent of the last variable. -/
def S : ℕ → Finset (Fin 3 →₀ ℕ)
  | 0 => {0}
  | n + 1 =>
      (Finset.antidiagonal (n + 1)).image (fun ab => single 0 ab.1 + single 1 ab.2) ∪
        (S n).image (· + single 2 1)

theorem mem_S {n : ℕ} {d : Fin 3 →₀ ℕ} : d ∈ S n ↔ mdeg d = n := by
  induction n generalizing d with
  | zero => simp [S, mdeg_eq_zero]
  | succ n ih =>
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_antidiagonal, Prod.exists]
    constructor
    · rintro (⟨a, b, hab, rfl⟩ | ⟨e, he, rfl⟩)
      · rw [mdeg_add, mdeg_single, mdeg_single, hab]
      · rw [mdeg_add, mdeg_single, ih.mp he]
    · intro h
      by_cases h2 : d 2 = 0
      · left
        refine ⟨d 0, d 1, ?_, ?_⟩
        · simpa [mdeg, Fin.sum_univ_three, h2] using h
        · ext i; fin_cases i <;> simp [h2]
      · right
        refine ⟨d - single 2 1, ih.mpr ?_, ?_⟩
        · have hle : single 2 1 ≤ d := by
            rw [Finsupp.single_le_iff]; omega
          have := mdeg_add (d - single 2 1) (single 2 1)
          rw [tsub_add_cancel_of_le hle, mdeg_single] at this
          omega
        · ext i; fin_cases i <;> (simp; try omega)

theorem card_S (n : ℕ) : (S n).card = Nat.choose (n + 2) 2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective _ (add_left_injective (single (2 : Fin 3) 1)), ih,
      Finset.Nat.card_antidiagonal]
    · rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ (n + 2) 1,
        Nat.choose_one_right]
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h0 := congrArg (fun d : Fin 3 →₀ ℕ => d 0) h
      have h1 := congrArg (fun d : Fin 3 →₀ ℕ => d 1) h
      simp at h0 h1
      simp [h0, h1]
    · rw [Finset.disjoint_left]
      rintro d hd hd'
      simp only [Finset.mem_image] at hd hd'
      obtain ⟨⟨a, b⟩, -, rfl⟩ := hd
      obtain ⟨e, -, he⟩ := hd'
      have := congrArg (fun d : Fin 3 →₀ ℕ => d 2) he
      simp at this

/-- The space `P n` of homogeneous polynomials of degree `n` on ℝ³. -/
def P (n : ℕ) : Submodule ℝ Poly3 :=
  Finsupp.supported ℝ ℝ (↑(S n) : Set (Fin 3 →₀ ℕ))

theorem mem_P {n : ℕ} {p : Poly3} : p ∈ P n ↔ ∀ d, coeff d p ≠ 0 → mdeg d = n := by
  unfold P
  rw [Finsupp.mem_supported]
  constructor
  · intro h d hd
    exact mem_S.mp (h (by simpa [MvPolynomial.mem_support_iff] using hd))
  · intro h d hd
    exact mem_S.mpr (h d (by simpa [MvPolynomial.mem_support_iff] using hd))

instance (n : ℕ) : FiniteDimensional ℝ (P n) :=
  LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp _).symm

theorem finrank_P (n : ℕ) : Module.finrank ℝ (P n) = Nat.choose (n + 2) 2 := by
  have e : P n ≃ₗ[ℝ] ((↑(S n) : Set (Fin 3 →₀ ℕ)) →₀ ℝ) :=
    Finsupp.supportedEquivFinsupp _
  rw [e.finrank_eq, Module.finrank_finsupp_self, ← card_S]
  simp

/-! ### Partial derivatives, the Euclidean Laplacian and `|x|²` on polynomials -/

theorem coeff_pderiv (i : Fin 3) (d : Fin 3 →₀ ℕ) (p : Poly3) :
    coeff d (pderiv i p) = ((d i : ℝ) + 1) * coeff (d + single i 1) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : u = d + single i 1
    · subst h
      simp only [add_tsub_cancel_right, if_true, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast; ring
    · rw [if_neg h, mul_zero]
      split_ifs with h'
      · by_cases hu : u i = 0
        · simp [hu]
        · exfalso; apply h
          rw [← h', tsub_add_cancel_of_le]
          rw [Finsupp.single_le_iff]; omega
      · rfl
  | add p q hp hq => simp [hp, hq, mul_add]

/-- The Euclidean Laplacian `∑ ∂ᵢ²` on polynomials. -/
def lap : Poly3 →ₗ[ℝ] Poly3 :=
  ∑ i : Fin 3, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

theorem lap_apply (p : Poly3) : lap p = ∑ i, pderiv i (pderiv i p) := by
  simp [lap]

/-- The polynomial `|x|² = x₀² + x₁² + x₂²`. -/
def r2 : Poly3 := ∑ i : Fin 3, X i ^ 2

theorem r2_mul (q : Poly3) : r2 * q = ∑ i : Fin 3, X i * (X i * q) := by
  simp only [r2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem r2_ne_zero : r2 ≠ 0 := by
  intro h
  have := congrArg (coeff (single 0 2)) h
  simp [r2, Fin.sum_univ_three, X_pow_eq_monomial, coeff_monomial, Finsupp.single_eq_single_iff]
    at this

/-! ### Homogeneity bookkeeping -/

theorem mdeg_sub_single {d : Fin 3 →₀ ℕ} {i : Fin 3} (h : d i ≠ 0) :
    mdeg (d - single i 1) + 1 = mdeg d := by
  have hle : single i 1 ≤ d := by rw [Finsupp.single_le_iff]; omega
  have := mdeg_add (d - single i 1) (single i 1)
  rw [tsub_add_cancel_of_le hle, mdeg_single] at this
  omega

theorem pderiv_mem_P {n : ℕ} {p : Poly3} (hp : p ∈ P (n + 1)) (i : Fin 3) :
    pderiv i p ∈ P n := by
  rw [mem_P] at hp ⊢
  intro d hd
  rw [coeff_pderiv] at hd
  have := hp _ (right_ne_zero_of_mul hd)
  rw [mdeg_add, mdeg_single] at this
  omega

theorem lap_mem_P {n : ℕ} {p : Poly3} (hp : p ∈ P (n + 2)) : lap p ∈ P n := by
  rw [lap_apply]
  exact Submodule.sum_mem _ fun i _ => pderiv_mem_P (pderiv_mem_P hp i) i

theorem X_mul_mem_P {n : ℕ} {p : Poly3} (hp : p ∈ P n) (i : Fin 3) :
    X i * p ∈ P (n + 1) := by
  rw [mem_P] at hp ⊢
  intro d hd
  rw [coeff_X_mul'] at hd
  split_ifs at hd with hi
  · rw [Finsupp.mem_support_iff] at hi
    rw [← mdeg_sub_single hi, hp _ hd]
  · exact absurd rfl hd

theorem r2_mul_mem_P {n : ℕ} {q : Poly3} (hq : q ∈ P n) : r2 * q ∈ P (n + 2) := by
  rw [r2_mul]
  exact Submodule.sum_mem _ fun i _ => X_mul_mem_P (X_mul_mem_P hq i) i

theorem lap_eq_zero_of_lt {n : ℕ} (hn : n < 2) {p : Poly3} (hp : p ∈ P n) : lap p = 0 := by
  rw [mem_P] at hp
  ext d
  rw [lap_apply, coeff_sum, coeff_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_pderiv, coeff_pderiv]
  by_contra h
  have := hp _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  rw [mdeg_add, mdeg_add, mdeg_single] at this
  omega

/-- Euler's identity `∑ xᵢ ∂ᵢ p = n p` for `p` homogeneous of degree `n`. -/
theorem euler {n : ℕ} {p : Poly3} (hp : p ∈ P n) :
    ∑ i : Fin 3, X i * pderiv i p = (n : ℝ) • p := by
  rw [mem_P] at hp
  ext d
  rw [coeff_sum, coeff_smul]
  have key : ∀ i : Fin 3, coeff d (X i * pderiv i p) = (d i : ℝ) * coeff d p := by
    intro i
    rw [coeff_X_mul']
    split_ifs with hi
    · rw [Finsupp.mem_support_iff] at hi
      rw [coeff_pderiv, tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; omega)]
      congr 1
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi
      push_cast [this]; ring
    · rw [Finsupp.notMem_support_iff] at hi
      simp [hi]
  simp_rw [key, ← Finset.sum_mul]
  by_cases hc : coeff d p = 0
  · simp [hc]
  · rw [smul_eq_mul, ← hp d hc, mdeg]
    push_cast; rfl

/-! ### The Fischer inner product -/

/-- The weight `α! = ∏ αᵢ!` of a multi-index. -/
def wt (d : Fin 3 →₀ ℕ) : ℝ := ∏ i, ((d i).factorial : ℝ)

theorem wt_pos (d : Fin 3 →₀ ℕ) : 0 < wt d :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

theorem wt_add_single (u : Fin 3 →₀ ℕ) (i : Fin 3) :
    wt (single i 1 + u) = wt u * ((u i : ℝ) + 1) := by
  rw [add_comm]
  unfold wt
  simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;> simp [Nat.factorial_succ] <;> ring

/-- The Fischer inner product `⟨p, q⟩ = ∑ α! pₐ qₐ`; multiplication by `xᵢ` is adjoint to
`∂ᵢ` for it. -/
def fischer (p q : Poly3) : ℝ := ∑ d ∈ p.support, wt d * coeff d p * coeff d q

theorem fischer_eq_sum {p : Poly3} (q : Poly3) {s : Finset (Fin 3 →₀ ℕ)}
    (h : p.support ⊆ s) : fischer p q = ∑ d ∈ s, wt d * coeff d p * coeff d q := by
  refine Finset.sum_subset h fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd]; ring

theorem fischer_add_left (p p' q : Poly3) :
    fischer (p + p') q = fischer p q + fischer p' q := by
  classical
  have h1 : p.support ⊆ p.support ∪ p'.support := Finset.subset_union_left
  have h2 : p'.support ⊆ p.support ∪ p'.support := Finset.subset_union_right
  rw [fischer_eq_sum q (support_add (p := p) (q := p')), fischer_eq_sum q h1,
    fischer_eq_sum q h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_add]; ring

theorem fischer_add_right (p q q' : Poly3) :
    fischer p (q + q') = fischer p q + fischer p q' := by
  simp only [fischer, coeff_add, mul_add, Finset.sum_add_distrib]

theorem fischer_zero_left (q : Poly3) : fischer 0 q = 0 := by simp [fischer]

theorem fischer_zero_right (p : Poly3) : fischer p 0 = 0 := by simp [fischer]

theorem fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly3) (q : Poly3) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_left, ih]

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (f : ι → Poly3) (p : Poly3) :
    fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_right, ih]

theorem fischer_monomial (u v : Fin 3 →₀ ℕ) (a b : ℝ) :
    fischer (monomial u a) (monomial v b) = if u = v then wt u * a * b else 0 := by
  rw [fischer_eq_sum _ (support_monomial_subset (s := u) (a := a)), Finset.sum_singleton,
    coeff_monomial, coeff_monomial, if_pos rfl]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; ring

/-- Adjointness: `⟨xᵢ p, q⟩ = ⟨p, ∂ᵢ q⟩`. -/
theorem fischer_X_mul (i : Fin 3) (p q : Poly3) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, fischer_add_left, fischer_add_left, hp, hp']
  | monomial u a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => rw [map_add, fischer_add_right, fischer_add_right, hq, hq']
    | monomial v b =>
      rw [X, monomial_mul, pderiv_monomial, fischer_monomial, fischer_monomial, one_mul]
      by_cases h : single i 1 + u = v
      · subst h
        rw [if_pos rfl, add_tsub_cancel_left, if_pos rfl, wt_add_single]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        push_cast; ring
      · rw [if_neg h]
        split_ifs with h'
        · by_cases hv : v i = 0
          · simp [hv]
          · exfalso; apply h
            rw [h', add_comm, tsub_add_cancel_of_le]
            rw [Finsupp.single_le_iff]; omega
        · rfl

/-- Adjointness: `⟨|x|² q, p⟩ = ⟨q, Δ p⟩`. -/
theorem fischer_r2_mul (q p : Poly3) : fischer (r2 * q) p = fischer q (lap p) := by
  rw [r2_mul, fischer_sum_left, lap_apply, fischer_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fischer_X_mul, fischer_X_mul]

theorem fischer_self_eq_zero {p : Poly3} (h : fischer p p = 0) : p = 0 := by
  unfold fischer at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun d _ => by
    rw [mul_assoc]; exact mul_nonneg (wt_pos d).le (mul_self_nonneg _)] at h
  by_contra hp
  obtain ⟨d, hd⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hp)
  have := h d hd
  rw [mul_assoc, mul_eq_zero, mul_self_eq_zero] at this
  rcases this with h0 | h0
  · exact (wt_pos d).ne' h0
  · exact (MvPolynomial.mem_support_iff.mp hd) h0

/-! ### Harmonic polynomials: `P (n+2) = H (n+2) ⊕ |x|² P n` and `dim H n = 2n+1` -/

/-- The space `H n` of harmonic homogeneous polynomials of degree `n` on ℝ³ (solid spherical
harmonics). -/
def H (n : ℕ) : Submodule ℝ Poly3 := P n ⊓ LinearMap.ker lap

theorem mem_H {n : ℕ} {p : Poly3} : p ∈ H n ↔ p ∈ P n ∧ lap p = 0 := Iff.rfl

theorem H_le_P (n : ℕ) : H n ≤ P n := inf_le_left

instance (n : ℕ) : FiniteDimensional ℝ (H n) :=
  Submodule.finiteDimensional_of_le (H_le_P n)

/-- The Laplacian as a map `P (n+2) → P n`. -/
def lapHom (n : ℕ) : P (n + 2) →ₗ[ℝ] P n :=
  (lap.domRestrict (P (n + 2))).codRestrict (P n) fun p => lap_mem_P p.2

/-- Multiplication by `|x|²` as a map `P n → ℝ[x]`. -/
def r2Hom (n : ℕ) : P n →ₗ[ℝ] Poly3 := (LinearMap.mulLeft ℝ r2).domRestrict (P n)

theorem r2Hom_injective (n : ℕ) : Function.Injective (r2Hom n) := by
  intro a b h
  apply Subtype.ext
  exact mul_left_cancel₀ r2_ne_zero h

/-- The image `|x|² P n`. -/
def R2P (n : ℕ) : Submodule ℝ Poly3 := LinearMap.range (r2Hom n)

theorem R2P_le (n : ℕ) : R2P n ≤ P (n + 2) := by
  rintro _ ⟨q, rfl⟩
  exact r2_mul_mem_P q.2

instance (n : ℕ) : FiniteDimensional ℝ (R2P n) :=
  Submodule.finiteDimensional_of_le (R2P_le n)

theorem finrank_R2P (n : ℕ) : Module.finrank ℝ (R2P n) = Module.finrank ℝ (P n) :=
  LinearMap.finrank_range_of_inj (r2Hom_injective n)

/-- Harmonic polynomials meet `|x|² P n` trivially (Fischer orthogonality). -/
theorem H_inf_R2P (n : ℕ) : H (n + 2) ⊓ R2P n = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨hH, ⟨q, rfl⟩⟩
  rw [Submodule.mem_bot]
  have hl : lap (r2 * q) = 0 := (mem_H.mp hH).2
  apply fischer_self_eq_zero
  change fischer (r2 * q) (r2 * q) = 0
  rw [fischer_r2_mul, hl, fischer_zero_right]

theorem ker_lapHom (n : ℕ) :
    LinearMap.ker (lapHom n) = (H (n + 2)).comap (P (n + 2)).subtype := by
  ext p
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_H]
  constructor
  · intro h
    exact ⟨p.2, congrArg Subtype.val h⟩
  · intro h
    exact Subtype.ext h.2

theorem finrank_H_add (n : ℕ) :
    Module.finrank ℝ (H (n + 2)) + Module.finrank ℝ (P n) = Module.finrank ℝ (P (n + 2)) := by
  apply le_antisymm
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (H (n + 2)) (R2P n)
    rw [H_inf_R2P, finrank_bot, add_zero, finrank_R2P] at h1
    rw [← h1]
    exact Submodule.finrank_mono (sup_le (H_le_P _) (R2P_le n))
  · have h2 := LinearMap.finrank_range_add_finrank_ker (lapHom n)
    rw [ker_lapHom, (Submodule.comapSubtypeEquivOfLe (H_le_P (n + 2))).finrank_eq] at h2
    have h3 := Submodule.finrank_le (LinearMap.range (lapHom n))
    omega

/-- **Decomposition** `P (n+2) = H (n+2) ⊕ |x|² P n`. -/
theorem H_sup_R2P (n : ℕ) : H (n + 2) ⊔ R2P n = P (n + 2) := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le (H_le_P _) (R2P_le n))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (H (n + 2)) (R2P n)
  rw [H_inf_R2P, finrank_bot, add_zero, finrank_R2P] at h1
  rw [h1, finrank_H_add]

theorem isCompl_H_R2P (n : ℕ) :
    (H (n + 2)).comap (P (n + 2)).subtype ⊓ (R2P n).comap (P (n + 2)).subtype = ⊥ ∧
      (H (n + 2)).comap (P (n + 2)).subtype ⊔ (R2P n).comap (P (n + 2)).subtype = ⊤ := by
  constructor
  · rw [← Submodule.comap_inf, H_inf_R2P]
    ext x; simp
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    rw [← H_sup_R2P, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact Submodule.mem_sup.mpr
      ⟨⟨y, H_le_P _ hy⟩, hy, ⟨z, R2P_le n hz⟩, hz, rfl⟩

/-- `Δ : P (n+2) → P n` is surjective. -/
theorem lapHom_surjective (n : ℕ) : Function.Surjective (lapHom n) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker (lapHom n)
  rw [ker_lapHom, (Submodule.comapSubtypeEquivOfLe (H_le_P (n + 2))).finrank_eq] at h2
  have := finrank_H_add n
  omega

theorem H_eq_P_of_lt {n : ℕ} (hn : n < 2) : H n = P n :=
  le_antisymm (H_le_P n) fun _ hp => ⟨hp, lap_eq_zero_of_lt hn hp⟩

/-- **Dimension of the spherical harmonics of degree `n`: `dim H n = 2n+1`.** -/
theorem finrank_H (n : ℕ) : Module.finrank ℝ (H n) = 2 * n + 1 := by
  match n with
  | 0 => rw [H_eq_P_of_lt (by norm_num), finrank_P]; rfl
  | 1 => rw [H_eq_P_of_lt (by norm_num), finrank_P]; rfl
  | n + 2 =>
    have h := finrank_H_add n
    have h' := harmonicPolynomialDimension_eq (n + 2)
    unfold harmonicPolynomialDimension homogeneousPolynomialDimension at h'
    rw [finrank_P, finrank_P] at h
    omega

/-- The multiplicity table of the scalar sphere spectrum is the dimension of `H n`. -/
theorem finrank_H_eq_harmonicPolynomialDimension (n : ℕ) :
    Module.finrank ℝ (H n) = harmonicPolynomialDimension n := by
  rw [finrank_H, harmonicPolynomialDimension_eq]

/-! ### Restriction to the unit sphere and density of spherical harmonics -/

/-- Euclidean ℝ³. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The round unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

/-- The coordinate functions on `S²`. -/
def coord (i : Fin 3) : C(S2, ℝ) :=
  ⟨fun x => (x : E3) i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val⟩

/-- Restriction of polynomials on ℝ³ to continuous functions on `S²`. -/
def restr : Poly3 →ₐ[ℝ] C(S2, ℝ) := MvPolynomial.aeval coord

theorem restr_apply (p : Poly3) (x : S2) : restr p x = eval (fun i => (x : E3) i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restr]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, ContinuousMap.mul_apply, hp]
    simp [restr, coord]

theorem sum_sq_coord (x : S2) : ∑ i, ((x : E3) i) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : E3)
  rw [mem_sphere_zero_iff_norm.mp x.2] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

theorem restr_r2 : restr r2 = 1 := by
  ext x
  rw [restr_apply]
  simp [r2, sum_sq_coord x]

/-- The span of the restrictions to `S²` of all spherical harmonics. -/
def harmonicSpan : Submodule ℝ C(S2, ℝ) := ⨆ n, (H n).map restr.toLinearMap

theorem restr_H_mem {n : ℕ} {h : Poly3} (hh : h ∈ H n) : restr h ∈ harmonicSpan :=
  (le_iSup (fun n => (H n).map restr.toLinearMap) n) ⟨h, hh, rfl⟩

theorem restr_P_mem : ∀ (n : ℕ) {p : Poly3}, p ∈ P n → restr p ∈ harmonicSpan
  | 0, _, hp => restr_H_mem ((H_eq_P_of_lt (n := 0) (by norm_num)).symm ▸ hp)
  | 1, _, hp => restr_H_mem ((H_eq_P_of_lt (n := 1) (by norm_num)).symm ▸ hp)
  | n + 2, p, hp => by
    rw [← H_sup_R2P, Submodule.mem_sup] at hp
    obtain ⟨h, hh, _, ⟨q, rfl⟩, rfl⟩ := hp
    have hq : restr (r2Hom n q) = restr (q : Poly3) := by
      change restr (r2 * q) = _
      rw [map_mul, restr_r2, one_mul]
    rw [map_add, hq]
    exact add_mem (restr_H_mem hh) (restr_P_mem n q.2)

/-- Every polynomial restricted to `S²` is a finite sum of spherical harmonics. -/
theorem restr_mem_harmonicSpan (p : Poly3) : restr p ∈ harmonicSpan := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d _ => restr_P_mem (mdeg d) ?_
  rw [mem_P]
  intro e he
  rw [coeff_monomial] at he
  split_ifs at he with h
  · rw [h]
  · exact absurd rfl he

theorem restr_separatesPoints : restr.range.SeparatesPoints := by
  intro x y hxy
  have : ∃ i, (x : E3) i ≠ (y : E3) i := by
    by_contra h
    push_neg at h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨i, hi⟩ := this
  refine ⟨_, ⟨restr (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
  simpa [restr_apply] using hi

/-- **Completeness in `C(S²)`**: the span of the spherical harmonics is uniformly dense in
the continuous functions on the round sphere (Stone–Weierstrass). -/
theorem harmonicSpan_dense : Dense (harmonicSpan : Set C(S2, ℝ)) := by
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    restr_separatesPoints
  have hd : Dense (restr.range : Set C(S2, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, hA]
    rfl
  refine hd.mono ?_
  rintro _ ⟨p, rfl⟩
  exact restr_mem_harmonicSpan p

/-! ### Calculus lemmas for the spherical Laplacian -/

/-- The second derivative of a `C²` function along a line through `x` is the diagonal value of
its second Fréchet derivative. -/
theorem iteratedFDeriv_two_diag_eq_deriv_deriv {g : E3 → ℝ} {x : E3} (hg : ContDiffAt ℝ 2 g x)
    (v : E3) :
    iteratedFDeriv ℝ 2 g x ![v, v] = deriv (deriv fun t : ℝ => g (x + t • v)) 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x + t • v) :=
    hcont.eventually ((hg.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num))
  have h1 : (deriv fun t : ℝ => g (x + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ g (x + t • v) v := by
    filter_upwards [hdiff] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [h1.deriv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fun y => fderiv ℝ g y v) ((fderiv ℝ g x).comp 0 +
      (fderiv ℝ (fderiv ℝ g) x).flip v) x :=
    hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have := (hx0 ▸ hF).comp_hasDerivAt (0 : ℝ) (hline 0)
  rw [show (fun t : ℝ => fderiv ℝ g (x + t • v) v) =
    ((fun y => fderiv ℝ g y v) ∘ fun t : ℝ => x + t • v) from rfl, this.deriv]
  simp

/-- The one-variable computation behind the spherical Laplacian: for
`Q t = 1 + 2 c t + t²` and `Φ = Q^a · P`, the second derivative at `0`. -/
theorem deriv_deriv_rpow_mul {P P1 P2 : ℝ → ℝ} (c a : ℝ)
    (hP : ∀ t, HasDerivAt P (P1 t) t) (hP1 : ∀ t, HasDerivAt P1 (P2 t) t) :
    deriv (deriv fun t => (1 + 2 * c * t + t ^ 2) ^ a * P t) 0 =
      P2 0 + 4 * a * c * P1 0 + (2 * a + 4 * a * (a - 1) * c ^ 2) * P 0 := by
  set Q : ℝ → ℝ := fun t => 1 + 2 * c * t + t ^ 2 with hQdef
  have hQ : ∀ t, HasDerivAt Q (2 * c + 2 * t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (2 * c)).const_add 1).add (hasDerivAt_pow 2 t)
    simp only [id, mul_one, Nat.cast_ofNat] at this
    convert this using 1
    · ring
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hQev : ∀ᶠ t in 𝓝 (0 : ℝ), Q t ≠ 0 := by
    have : Continuous Q := by simp only [Q]; fun_prop
    exact this.continuousAt.eventually_ne (by rw [hQ0]; norm_num)
  have hd : (deriv fun t => Q t ^ a * P t) =ᶠ[𝓝 0]
      fun t => (2 * c + 2 * t) * a * Q t ^ (a - 1) * P t + Q t ^ a * P1 t := by
    filter_upwards [hQev] with t ht
    exact (((hQ t).rpow_const (Or.inl ht)).mul (hP t)).deriv
  rw [hd.deriv_eq]
  have hlin : HasDerivAt (fun t : ℝ => 2 * c + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * c)
  have hA := (hQ 0).rpow_const (p := a - 1) (Or.inl (by rw [hQ0]; norm_num))
  have hB := (hQ 0).rpow_const (p := a) (Or.inl (by rw [hQ0]; norm_num))
  have hT := (((hlin.const_mul a).mul hA).mul (hP 0)).add (hB.mul (hP1 0))
  rw [show (fun t => (2 * c + 2 * t) * a * Q t ^ (a - 1) * P t + Q t ^ a * P1 t) =
      ((fun y => a * (2 * c + 2 * y)) * fun y => Q y ^ (a - 1)) * P + (fun y => Q y ^ a) * P1 by
    funext t; simp only [Pi.mul_apply, Pi.add_apply]; ring, hT.deriv]
  simp only [Pi.mul_apply, hQ0, Real.one_rpow, mul_zero, add_zero]
  ring

/-! ### Polynomials as functions on ℝ³ -/

/-- A polynomial evaluated at a point of ℝ³. -/
def evalE (p : Poly3) (y : E3) : ℝ := eval (fun j => y j) p

/-- The unit coordinate vector `eᵢ`. -/
abbrev unitVec (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem line_apply (x : E3) (i j : Fin 3) (t : ℝ) :
    (x + t • unitVec i) j = x j + t * (if j = i then 1 else 0) := by
  simp [EuclideanSpace.single_apply]

theorem hasDerivAt_evalE_line (p : Poly3) (x : E3) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun t : ℝ => evalE p (x + t • unitVec i))
      (evalE (pderiv i p) (x + t • unitVec i)) t := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C a => simpa [evalE] using hasDerivAt_const t a
  | add p q hp hq => simpa [evalE] using (hp t).add (hq t)
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ => x j + t * (if j = i then 1 else 0))
        (if j = i then 1 else 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j)
    convert (hp t).mul hj using 1
    · funext t; simp only [evalE, eval_mul, eval_X, line_apply]; rfl
    · by_cases hji : j = i
      · subst hji; simp [evalE]; ring
      · simp [evalE, pderiv_X_of_ne hji, hji]; ring

theorem contDiff_evalE (p : Poly3) {k : WithTop ℕ∞} : ContDiff ℝ k (evalE p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : evalE (C a) = fun _ => a := by funext y; simp [evalE]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : evalE (p + q) = fun y => evalE p y + evalE q y := by funext y; simp [evalE]
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : evalE (p * X j) = fun y => evalE p y * EuclideanSpace.proj j y := by
      funext y; simp [evalE]
    rw [this]; exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Homogeneity: `p(c y) = cⁿ p(y)` for `p ∈ P n`. -/
theorem eval_smul_of_mem_P {n : ℕ} {p : Poly3} (hp : p ∈ P n) (c : ℝ) (z : Fin 3 → ℝ) :
    eval (fun j => c * z j) p = c ^ n * eval z p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := (mem_P.mp hp) d (MvPolynomial.mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i, d i = n from hdeg]
  ring

theorem restr_eq_evalE (p : Poly3) (x : S2) : restr p x = evalE p x := restr_apply p x

theorem normSq_line (x : S2) (i : Fin 3) (t : ℝ) :
    ‖(x : E3) + t • unitVec i‖ ^ 2 = 1 + 2 * (x : E3) i * t + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := sum_sq_coord x
  simp only [Real.norm_eq_abs, sq_abs, line_apply]
  rw [Fin.sum_univ_three] at h ⊢
  fin_cases i <;> simp <;> linear_combination h

/-! ### The spherical Laplacian -/

/-- The north pole, used as a junk value for the radial projection at the origin. -/
def northPole : S2 :=
  ⟨unitVec 2, by simp [EuclideanSpace.norm_single]⟩

/-- The radial projection `y ↦ y/|y|` of `ℝ³ \ {0}` onto `S²`. -/
def sphProj (y : E3) : S2 :=
  if h : y = 0 then northPole
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- **The Laplace–Beltrami operator of the round sphere**, defined concretely as the Euclidean
Laplacian (Mathlib's `Δ` on `EuclideanSpace ℝ (Fin 3)`) of the degree-zero homogeneous
extension `y ↦ f (y/|y|)`, evaluated on `S²`. -/
def sphericalLaplacian (f : S2 → ℝ) (x : S2) : ℝ := Δ (fun y => f (sphProj y)) (x : E3)

theorem ne_zero_of_S2 (x : S2) : (x : E3) ≠ 0 := by
  intro h
  have := mem_sphere_zero_iff_norm.mp x.2
  rw [h, norm_zero] at this
  norm_num at this

theorem inv_norm_pow_eq_rpow (y : E3) (n : ℕ) :
    ‖y‖⁻¹ ^ n = (‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
  rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg y), Real.rpow_natCast, inv_pow]

/-- **The classical identity** `Δ_{ℝ³} p = r^{n-2}(Δ_S p + n(n+1) p)` on the unit sphere:
for `p` homogeneous of degree `n`, `Δ_S (p|_S) = (Δ p)|_S − n(n+1) p|_S`. -/
theorem sphericalLaplacian_restr {n : ℕ} {p : Poly3} (hp : p ∈ P n) (x : S2) :
    sphericalLaplacian (restr p) x = restr (lap p) x - ((n : ℝ) * (n + 1)) * restr p x := by
  set a : ℝ := -(n : ℝ) / 2 with ha
  set G : E3 → ℝ := fun y => (‖y‖ ^ 2) ^ a * evalE p y with hG
  have hx0 := ne_zero_of_S2 x
  have hev : (fun y => restr p (sphProj y)) =ᶠ[𝓝 (x : E3)] G := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    rw [restr_apply, sphProj, dif_neg hy]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [eval_smul_of_mem_P hp, inv_norm_pow_eq_rpow]
    rfl
  have hGc : ContDiffAt ℝ 2 G x := by
    have h1 : ContDiffAt ℝ 2 (fun y : E3 => (‖y‖ ^ 2) ^ a) x :=
      (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by
        simp)
    exact h1.mul (contDiff_evalE p).contDiffAt
  unfold sphericalLaplacian
  rw [(laplacian_congr_nhds hev).eq_of_nhds,
    laplacian_eq_iteratedFDeriv_orthonormalBasis G (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ 2 G x ![unitVec i, unitVec i] =
      evalE (pderiv i (pderiv i p)) x + 4 * a * (x : E3) i * evalE (pderiv i p) x +
        (2 * a + 4 * a * (a - 1) * (x : E3) i ^ 2) * evalE p x := by
    intro i
    rw [iteratedFDeriv_two_diag_eq_deriv_deriv hGc]
    have hline : (fun t : ℝ => G (x + t • unitVec i)) =
        fun t => (1 + 2 * (x : E3) i * t + t ^ 2) ^ a * evalE p (x + t • unitVec i) := by
      funext t; simp only [hG]; rw [normSq_line]
    rw [hline, deriv_deriv_rpow_mul ((x : E3) i) a (hasDerivAt_evalE_line p x i)
      (hasDerivAt_evalE_line (pderiv i p) x i)]
    simp
  simp only [hterm]
  have heuler := congrArg (fun q => evalE q x) (euler hp)
  simp only [evalE, map_sum, eval_mul, eval_X, MvPolynomial.smul_eval] at heuler
  have hsph := sum_sq_coord x
  rw [restr_eq_evalE, restr_eq_evalE, lap_apply]
  simp only [evalE, map_sum] at *
  rw [Fin.sum_univ_three] at heuler hsph ⊢
  rw [Fin.sum_univ_three]
  rw [ha]
  linear_combination (4 * (-(n : ℝ) / 2)) * heuler +
    (4 * (-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * eval (fun j => (x : E3) j) p) * hsph

/-- **Spherical harmonics are eigenfunctions**: for `h ∈ H n`,
`-Δ_S (h|_S) = n(n+1) · h|_S`. -/
theorem sphericalLaplacian_harmonic {n : ℕ} {h : Poly3} (hh : h ∈ H n) (x : S2) :
    -sphericalLaplacian (restr h) x = ((n : ℝ) * (n + 1)) * restr h x := by
  rw [sphericalLaplacian_restr (mem_H.mp hh).1, (mem_H.mp hh).2, map_zero]
  simp

/-- The eigenvalue of `-Δ_S` on `H n` is the eigenvalue of the existing sphere-spectrum table. -/
theorem sphericalLaplacian_harmonic_eq_table {n : ℕ} {h : Poly3} (hh : h ∈ H n) (x : S2) :
    -sphericalLaplacian (restr h) x = originalSphereScalarEigenvalue n * restr h x := by
  rw [sphericalLaplacian_harmonic hh]; rfl

/-! ### The Gaussian functional and integration by parts -/

/-- The Gaussian weight `e^{-|x|²}` on ℝ³. -/
def gauss (x : E3) : ℝ := Real.exp (-‖x‖ ^ 2)

theorem gauss_pos (x : E3) : 0 < gauss x := Real.exp_pos _

theorem continuous_gauss : Continuous gauss := by
  unfold gauss; fun_prop

theorem integrable_norm_pow_gauss (k : ℕ) :
    Integrable (fun x : E3 => ‖x‖ ^ k * Real.exp (-‖x‖ ^ 2)) := by
  refine (integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun r : ℝ => r ^ k * Real.exp (-r ^ 2))).mpr ?_
  rw [finrank_euclideanSpace_fin]
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := ((k + 2 : ℕ) : ℝ)) (by have := (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ _); linarith)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  rw [Real.rpow_natCast, smul_eq_mul]
  simp only [neg_mul, one_mul]
  ring

theorem integrable_monomial_gauss (d : Fin 3 →₀ ℕ) :
    Integrable (fun x : E3 => (∏ i, x i ^ d i) * gauss x) := by
  refine (integrable_norm_pow_gauss (mdeg d)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (Continuous.mul (continuous_finset_prod _ fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow _) continuous_gauss).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (gauss_pos x).le, gauss, norm_prod]
    gcongr
    calc ∏ i, ‖x i ^ d i‖ ≤ ∏ i, ‖x‖ ^ d i :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) _
      _ = ‖x‖ ^ mdeg d := by rw [Finset.prod_pow_eq_pow_sum]; rfl

/-- Polynomials are integrable against the Gaussian weight. -/
theorem integrable_evalE_gauss (f : Poly3) : Integrable (fun x : E3 => evalE f x * gauss x) := by
  have : (fun x : E3 => evalE f x * gauss x) =
      fun x => ∑ d ∈ f.support, coeff d f * ((∏ i, x i ^ d i) * gauss x) := by
    funext x
    rw [evalE, eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [this]
  exact integrable_finset_sum _ fun d _ => (integrable_monomial_gauss d).const_mul _

/-- The Gaussian functional `I(f) = ∫_{ℝ³} f(x) e^{-|x|²} dx` on polynomials. -/
def gaussL : Poly3 →ₗ[ℝ] ℝ where
  toFun f := ∫ x : E3, evalE f x * gauss x
  map_add' f g := by
    rw [← integral_add (integrable_evalE_gauss f) (integrable_evalE_gauss g)]
    congr 1; funext x; simp [evalE]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext x; simp [evalE, MvPolynomial.smul_eval]; ring

theorem gaussL_apply (f : Poly3) : gaussL f = ∫ x : E3, evalE f x * gauss x := rfl

theorem fderiv_evalE (u : Poly3) (x : E3) (i : Fin 3) :
    fderiv ℝ (evalE u) x (unitVec i) = evalE (pderiv i u) x := by
  have hd : HasFDerivAt (evalE u) (fderiv ℝ (evalE u) x) (x + (0 : ℝ) • unitVec i) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_evalE u (k := 1)).differentiable (by norm_num) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • unitVec i) (unitVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec i)).const_add x
  have h2 : HasDerivAt ((evalE u) ∘ fun t : ℝ => x + t • unitVec i)
      (evalE (pderiv i u) (x + (0 : ℝ) • unitVec i)) 0 := hasDerivAt_evalE_line u x i 0
  have h := (hd.comp_hasDerivAt (0 : ℝ) hl).unique h2
  simpa using h

theorem hasFDerivAt_gauss (x : E3) :
    HasFDerivAt gauss (Real.exp (-‖x‖ ^ 2) • (-((2 : ℕ) • (innerSL ℝ x : E3 →L[ℝ] ℝ)))) x := by
  have := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).exp
  unfold gauss
  exact this

theorem fderiv_gauss (x : E3) (i : Fin 3) :
    fderiv ℝ gauss x (unitVec i) = -(2 * x i) * gauss x := by
  rw [(hasFDerivAt_gauss x).fderiv]
  simp [gauss, EuclideanSpace.inner_single_right]
  ring

/-- **Gaussian integration by parts**: `I(∂ᵢ u) = 2 I(xᵢ u)`. -/
theorem gaussL_pderiv (i : Fin 3) (u : Poly3) : gaussL (pderiv i u) = 2 * gaussL (X i * u) := by
  have hdg : Differentiable ℝ gauss := fun x => (hasFDerivAt_gauss x).differentiableAt
  have hdu : Differentiable ℝ (evalE u) :=
    (contDiff_evalE u (k := 1)).differentiable (by norm_num)
  have h1 : (fun x => fderiv ℝ (evalE u) x (unitVec i) * gauss x) =
      fun x => evalE (pderiv i u) x * gauss x := by
    funext x; rw [fderiv_evalE]
  have h2 : (fun x => evalE u x * fderiv ℝ gauss x (unitVec i)) =
      fun x => evalE (C (-2) * (X i * u)) x * gauss x := by
    funext x; rw [fderiv_gauss]; simp [evalE]; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := evalE u) (g := gauss) (v := unitVec i)
    (h1 ▸ integrable_evalE_gauss _) (h2 ▸ integrable_evalE_gauss _)
    (integrable_evalE_gauss u) hdu hdg
  rw [h1, h2] at key
  have h3 : gaussL (C (-2) * (X i * u)) = -2 * gaussL (X i * u) := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [gaussL_apply, gaussL_apply] at h3
  rw [gaussL_apply, gaussL_apply]
  linarith

/-! ### Orthogonality of spherical harmonics of different degrees -/

theorem monomial_mem_P (d : Fin 3 →₀ ℕ) (c : ℝ) : monomial d c ∈ P (mdeg d) := by
  rw [mem_P]
  intro e he
  rw [coeff_monomial] at he
  split_ifs at he with h
  · rw [h]
  · exact absurd rfl he

theorem mul_mem_P {a b : ℕ} {p q : Poly3} (hp : p ∈ P a) (hq : q ∈ P b) : p * q ∈ P (a + b) := by
  rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun d hd => Submodule.sum_mem _ fun e he => ?_
  rw [monomial_mul]
  have ha := (mem_P.mp hp) d (MvPolynomial.mem_support_iff.mp hd)
  have hb := (mem_P.mp hq) e (MvPolynomial.mem_support_iff.mp he)
  have := monomial_mem_P (d + e) (coeff d p * coeff e q)
  rwa [mdeg_add, ha, hb] at this

/-- Green's identity against the Gaussian weight: for harmonic homogeneous `h ∈ H n`,
`g ∈ H m`, one has `(m - n) I(h g) = 0`. -/
theorem gaussL_harmonic_mul {n m : ℕ} {h g : Poly3} (hh : h ∈ H n) (hg : g ∈ H m) :
    ((m : ℝ) - n) * gaussL (h * g) = 0 := by
  have hT : ∑ i : Fin 3, pderiv i (h * pderiv i g - g * pderiv i h) = 0 := by
    have : ∑ i : Fin 3, pderiv i (h * pderiv i g - g * pderiv i h) = h * lap g - g * lap h := by
      rw [lap_apply, lap_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]; ring
    rw [this, (mem_H.mp hh).2, (mem_H.mp hg).2]; ring
  have hE : ∑ i : Fin 3, X i * (h * pderiv i g - g * pderiv i h) =
      ((m : ℝ) - n) • (h * g) := by
    have e1 := euler (mem_H.mp hg).1
    have e2 := euler (mem_H.mp hh).1
    have : ∑ i : Fin 3, X i * (h * pderiv i g - g * pderiv i h) =
        h * ∑ i : Fin 3, X i * pderiv i g - g * ∑ i : Fin 3, X i * pderiv i h := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, e1, e2, sub_smul, mul_smul_comm, mul_smul_comm, mul_comm g h]
  have := congrArg gaussL hT
  rw [map_sum, map_zero] at this
  simp_rw [gaussL_pderiv] at this
  rw [← Finset.mul_sum, ← map_sum, hE, map_smul, smul_eq_mul] at this
  linarith

/-- The surface measure on the round unit sphere: Mathlib's `Measure.toSphere` of Lebesgue
measure on ℝ³ (total mass `4π`). -/
abbrev sphereMeasure : Measure S2 := (volume : Measure E3).toSphere

/-- **Polar decomposition of the Gaussian functional** on homogeneous polynomials:
`∫_{ℝ³} F e^{-|x|²} = (∫_{S²} F dσ) · ∫_0^∞ r^{k+2} e^{-r²} dr` for `F ∈ P k`. -/
theorem gaussL_polar {k : ℕ} {F : Poly3} (hF : F ∈ P k) :
    gaussL F = (∫ ω, restr F ω ∂sphereMeasure) *
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r ^ k * Real.exp (-r ^ 2)) := by
  set Ψ : S2 × Set.Ioi (0 : ℝ) → ℝ := fun p => restr F p.1 * (p.2.1 ^ k * Real.exp (-p.2.1 ^ 2))
  have hhom : ∀ x : ({(0 : E3)}ᶜ : Set E3),
      Ψ (homeomorphUnitSphereProd E3 x) = evalE F x * gauss x := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := hx
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    simp only [Ψ, homeomorphUnitSphereProd_apply_snd_coe, restr_apply,
      homeomorphUnitSphereProd_apply_fst_coe, PiLp.smul_apply, smul_eq_mul, gauss, evalE]
    rw [eval_smul_of_mem_P hF]
    have : eval (fun j => x j) F = eval (fun j => ‖x‖ * (‖x‖⁻¹ * x j)) F := by
      rw [show (fun j => x j) = fun j => ‖x‖ * (‖x‖⁻¹ * x j) from
        funext fun j => by field_simp]
    rw [this, eval_smul_of_mem_P hF, inv_pow]
    field_simp
  calc gaussL F = ∫ x : ({(0 : E3)}ᶜ : Set E3), evalE F x * gauss x
        ∂((volume : Measure E3).comap (↑)) := by
        rw [gaussL_apply, integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => evalE F x * gauss x), restrict_compl_singleton]
    _ = ∫ p, Ψ p ∂(sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
        rw [← ((volume : Measure E3).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _) Ψ]
        exact integral_congr_ae (Eventually.of_forall fun x => (hhom x).symm)
    _ = (∫ ω, restr F ω ∂sphereMeasure) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ k * Real.exp (-r.1 ^ 2)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) :=
        integral_prod_mul (fun ω : S2 => restr F ω)
          (fun r : Set.Ioi (0 : ℝ) => r.1 ^ k * Real.exp (-r.1 ^ 2))
    _ = _ := by
        congr 1
        rw [finrank_euclideanSpace_fin]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          (measurable_subtype_coe.pow_const _).real_toNNReal,
          integral_subtype_comap measurableSet_Ioi
            (fun a => Real.toNNReal (a ^ (3 - 1)) • (a ^ k * Real.exp (-a ^ 2))),
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]

theorem radial_gauss_pos (k : ℕ) :
    0 < ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r ^ k * Real.exp (-r ^ 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((k + 2 : ℕ) : ℝ)) (b := 1)
    two_pos (by have := (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ _); linarith) one_pos
  have hc : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r ^ k * Real.exp (-r ^ 2)) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (((k + 2 : ℕ) : ℝ)) * Real.exp (-1 * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two]
    rw [neg_one_mul, pow_add]
    ring
  rw [hc, h, Real.one_rpow, one_mul]
  exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))

/-- **L²-orthogonality**: restrictions to `S²` of spherical harmonics of different degrees are
orthogonal for the round surface measure. -/
theorem integral_harmonic_mul_eq_zero {n m : ℕ} (hnm : n ≠ m) {h g : Poly3}
    (hh : h ∈ H n) (hg : g ∈ H m) :
    ∫ ω, restr h ω * restr g ω ∂sphereMeasure = 0 := by
  have h1 := gaussL_polar (mul_mem_P (mem_H.mp hh).1 (mem_H.mp hg).1)
  have h2 := gaussL_harmonic_mul hh hg
  have hne : ((m : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm.symm)
  have h3 : gaussL (h * g) = 0 := (mul_eq_zero.mp h2).resolve_left hne
  rw [h3] at h1
  have := (mul_eq_zero.mp h1.symm).resolve_right (radial_gauss_pos (n + m)).ne'
  simpa [map_mul] using this

/-- The same orthogonality, as the inner product in `L²(S², σ)`. -/
theorem inner_toLp_harmonic_eq_zero {n m : ℕ} (hnm : n ≠ m) {h g : Poly3}
    (hh : h ∈ H n) (hg : g ∈ H m) :
    inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ (restr h))
      (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ (restr g)) = 0 := by
  rw [ContinuousMap.inner_toLp sphereMeasure (restr h) (restr g)]
  simpa [mul_comm] using integral_harmonic_mul_eq_zero hnm hh hg

/-- **Completeness in `L²(S²)`**: the span of the spherical harmonics is dense in
`L²(S², σ)`. -/
theorem harmonicSpan_dense_L2 :
    Dense ((harmonicSpan.map (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ).toLinearMap :
      Submodule ℝ (Lp ℝ 2 sphereMeasure)) : Set (Lp ℝ 2 sphereMeasure)) := by
  rw [Submodule.map_coe]
  exact (ContinuousMap.toLp_denseRange ℝ sphereMeasure ℝ (p := 2) (by simp)).dense_image
    (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ).continuous harmonicSpan_dense

/-! ### The eigenspaces on `S²` have dimension exactly `2n+1` -/

/-- A homogeneous polynomial vanishing on `S²` is zero. -/
theorem eq_zero_of_restr_eq_zero {n : ℕ} {p : Poly3} (hp : p ∈ P n) (h0 : restr p = 0) :
    p = 0 := by
  have hS : ∀ ω : S2, eval (fun j => (ω : E3) j) p = 0 := fun ω => by
    rw [← restr_apply, h0]; rfl
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  by_cases hz : z = 0
  · subst hz
    have := eval_smul_of_mem_P hp 0 (fun j => (northPole : E3) j)
    rw [hS northPole, mul_zero] at this
    simpa using this
  · set y : E3 := WithLp.toLp 2 z with hy
    have hy0 : y ≠ 0 := by
      intro h; apply hz; funext j
      have := congrArg (fun v : E3 => v j) h
      simpa [hy] using this
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have h1 := hS (sphProj y)
    rw [sphProj, dif_neg hy0] at h1
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := eval_smul_of_mem_P hp ‖y‖ (fun j => ‖y‖⁻¹ * y j)
    rw [h1, mul_zero] at h2
    rw [← h2]
    congr 2; funext j
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, hy]

/-- Restriction to the sphere, as a linear map on `H n`. -/
def restrH (n : ℕ) : H n →ₗ[ℝ] C(S2, ℝ) := restr.toLinearMap.comp (H n).subtype

theorem restrH_injective (n : ℕ) : Function.Injective (restrH n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro h hh
  rw [LinearMap.mem_ker] at hh
  rw [Submodule.mem_bot]
  exact Subtype.ext (eq_zero_of_restr_eq_zero (H_le_P n h.2) hh)

/-- The space of spherical harmonics of degree `n` on `S²`. -/
def sphericalHarmonics (n : ℕ) : Submodule ℝ C(S2, ℝ) := (H n).map restr.toLinearMap

theorem sphericalHarmonics_eq_range (n : ℕ) :
    sphericalHarmonics n = LinearMap.range (restrH n) := by
  rw [restrH, LinearMap.range_comp, Submodule.range_subtype]; rfl

/-- **`dim (spherical harmonics of degree n on S²) = 2n + 1`.** -/
theorem finrank_sphericalHarmonics (n : ℕ) :
    Module.finrank ℝ (sphericalHarmonics n) = 2 * n + 1 := by
  rw [sphericalHarmonics_eq_range, LinearMap.finrank_range_of_inj (restrH_injective n),
    finrank_H]

/-- Every element of `sphericalHarmonics n` is an eigenfunction of `-Δ_S` with eigenvalue
`n(n+1)`. -/
theorem sphericalHarmonics_eigen {n : ℕ} {f : C(S2, ℝ)} (hf : f ∈ sphericalHarmonics n)
    (x : S2) : -sphericalLaplacian f x = ((n : ℝ) * (n + 1)) * f x := by
  obtain ⟨h, hh, rfl⟩ := hf
  exact sphericalLaplacian_harmonic hh x

theorem harmonicSpan_eq_iSup : harmonicSpan = ⨆ n, sphericalHarmonics n := rfl

/-- **Completeness of the orthogonal system** in `L²(S², σ)`: an `L²` function orthogonal to all
spherical harmonics vanishes. -/
theorem eq_zero_of_orthogonal_harmonics (f : Lp ℝ 2 sphereMeasure)
    (hf : ∀ n, ∀ h ∈ H n,
      inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ (restr h)) f = 0) :
    f = 0 := by
  set K : Submodule ℝ (Lp ℝ 2 sphereMeasure) :=
    harmonicSpan.map (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ).toLinearMap with hK
  have hKtop : K.topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, harmonicSpan_dense_L2.closure_eq]
    trivial
  have hKperp : Kᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp hKtop
  have hle : K ≤ (ℝ ∙ f)ᗮ := by
    rw [hK, harmonicSpan, Submodule.map_iSup]
    refine iSup_le fun n => ?_
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hf n h hh
  have : f ∈ Kᗮ :=
    Submodule.orthogonal_le hle (Submodule.le_orthogonal_orthogonal _
      (Submodule.mem_span_singleton_self f))
  rw [hKperp] at this
  exact (Submodule.mem_bot ℝ).mp this

/-! ### Connection with the sphere zeta function of the existing formalization -/

/-- The multiplicity/eigenvalue table `(2l+1, l(l+1))` used by the sphere zeta function is
`(dim H l, eigenvalue of -Δ_S on H l)`. -/
theorem sphere_spectral_table (l : ℕ) :
    (originalSphereScalarMultiplicity l = Module.finrank ℝ (sphericalHarmonics l)) ∧
      (∀ f ∈ sphericalHarmonics l, ∀ x : S2,
        -sphericalLaplacian f x = originalSphereScalarEigenvalue l * f x) := by
  refine ⟨by rw [finrank_sphericalHarmonics]; rfl, fun f hf x => ?_⟩
  rw [sphericalHarmonics_eigen hf x]; rfl

/-- Each mode of the existing sphere zeta, `sphereModeTerm s n = (2l+1)(l(l+1))^{-s}` with
`l = n+1`, is `dim(H_l) · λ_l^{-s}` for the eigenvalue `λ_l = l(l+1)` of `-Δ_S` on `H_l`. -/
theorem sphereModeTerm_eq_spectral (s : ℂ) (n : ℕ) :
    sphereModeTerm s n = (Module.finrank ℝ (sphericalHarmonics (n + 1)) : ℂ) *
      ((originalSphereScalarEigenvalue (n + 1) : ℝ) : ℂ) ^ (-s) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hev : originalSphereScalarEigenvalue (n + 1) = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    unfold originalSphereScalarEigenvalue; push_cast; ring
  rw [finrank_sphericalHarmonics, hev,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos h1 h2).ne'),
    ← Complex.ofReal_log (mul_pos h1 h2).le, Real.log_mul h1.ne' h2.ne']
  unfold sphereModeTerm sphereLogLower sphereLogUpper
  push_cast
  ring_nf

/-- The existing sphere spectral zeta is `∑_{l ≥ 1} dim(H_l) λ_l^{-s}`. -/
theorem sphereSpectralZeta_eq_spectral (s : ℂ) :
    sphereSpectralZeta s = ∑' n : ℕ, (Module.finrank ℝ (sphericalHarmonics (n + 1)) : ℂ) *
      ((originalSphereScalarEigenvalue (n + 1) : ℝ) : ℂ) ^ (-s) := by
  unfold sphereSpectralZeta
  exact tsum_congr fun n => sphereModeTerm_eq_spectral s n

end ArithCoh.Jorgenson.ForwardSphere.Spectrum
