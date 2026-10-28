import RequestProject.Deligne.LatticeDuality
import RequestProject.Deligne.SerreData

/-!
# Serre duality for arbitrary vector bundles on `ℙ¹_R` (D4d-1)

Over any commutative ring `R`. A vector bundle `E` of rank `r` on `ℙ¹_R` that is trivial on the
two standard charts is given by its transition matrix `g ∈ GL_r(R[x, x⁻¹])`, with `g g' = g' g = 1`.
It need **not** split; over a general base, non-split bundles exist even locally.
* `C(E)`: `R[x]^r × R[y]^r → R[x, x⁻¹]^r`, `(a, c) ↦ g·c(x⁻¹) − a` (`iA`, `rB g`);
* `E^∨ ⊗ ω` has transition matrix `x⁻²(g^{-1})ᵀ` (`dualM`);
* the pairing is `β(λ, μ) = Res_{x=0}(λ·μ dx)` (`resB`).

**Lattice conditions** (`p1b_lattice`):
* `p1b_van0`, `p1b_van1`: the residue theorem on the charts;
* `p1b_ann0`, `p1b_ann1`: the annihilators of the charts are the dual charts;
* `resB_nondeg`: nondegeneracy;
* `p1b_rep`: Fredholm representability. Its proof uses `single_mem_rB`: for `m < −N` the tail
  `x^m eᵢ` lies in `g·R[x⁻¹]^r`, where `N` bounds the supports of `g` and `g'`.

**Window models** (pole-order truncation). The window `fW N` is spanned by `x^{−1−j} eᵢ`,
`j < N`.
* `win_hf`: window + chart₀ + chart∞ spans `Λ`.
* `win_hb`: the fibre-product model lies in the box `R[x]^r_{≤N} × R[y]^r_{≤2N}`.
* So the model is finite projective.
* `box_rep`: functionals on the boxes are residue functionals.

**Results.**
* **`p1Bundle_isSerreDuality`**: Serre duality for every `g`.
* `p1Bundle_dual_model`: the window model of `E^∨ ⊗ ω`.
* Over a connected base (constant ranks):
  - **`p1BundleData`**: the `SerreData`;
  - **`p1BundleSerreDet`**: `det RΓ(E^∨ ⊗ ω) ≃ det RΓ(E)`.

This closes the non-split gap of D4b-2c. `SerreData.transfer` from `p1BundleData` now covers
every two-chart curve finite over `ℙ¹_R` whose `π_* L` is trivial on the two charts, split or
not.

**Reuse.** D4d-1's `LatticeDuality` (`isSerreDuality_of_lattice`, `fp_hext`,
`fp_finite_of_box`, `fp_projective_of_box`); D4b-1 (`fpP0`, `fp_isQIso`); D4b-2c (`SerreData`);
Mathlib (`LaurentPolynomial`, `invert`, `trunc`, `Matrix.mulVec`,
`AddMonoidAlgebra.support_mul`, `Module.isLocallyConstant_rankAtStalk`).
-/

noncomputable section

open Polynomial LaurentPolynomial Module Matrix

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

/-! ### Laurent coefficients -/

section Coeff

lemma toL_apply (p : R[X]) (n : ℤ) : toLaurent p n = if 0 ≤ n then p.coeff n.toNat else 0 := by
  rw [Polynomial.toLaurent_apply]
  split_ifs with hn
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Finsupp.mapDomain_apply Nat.cast_injective]
    simp [Polynomial.coeff]
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨j, rfl⟩
    exact hn (by positivity)

lemma trunc_coeff (f : R[T;T⁻¹]) (k : ℕ) : (trunc f).coeff k = f k := by
  simp only [trunc, AddMonoidHom.coe_comp, Function.comp_apply]
  erw [Finsupp.comapDomain.addMonoidHom_apply]
  rfl

lemma T_mul_apply (m n : ℤ) (p : R[T;T⁻¹]) :
    ((LaurentPolynomial.T m : R[T;T⁻¹]) * p) n = p (n - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.single_mul_apply, one_mul]; congr 1; ring

lemma eq_toL_of_nonneg (f : R[T;T⁻¹]) (h : ∀ n < 0, f n = 0) : toLaurent (trunc f) = f := by
  ext n
  rw [toL_apply]
  split_ifs with hn
  · rw [trunc_coeff, Int.toNat_of_nonneg hn]
  · exact (h n (by omega)).symm

lemma mul_apply_ub (p q : R[T;T⁻¹]) (N1 N2 : ℤ) (hp : ∀ n, N1 < n → p n = 0)
    (hq : ∀ n, N2 < n → q n = 0) (n : ℤ) (hn : N1 + N2 < n) : (p * q) n = 0 := by
  classical
  by_contra h
  have hm : n ∈ (p * q).support := Finsupp.mem_support_iff.mpr h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q hm)
  have h1 : a ≤ N1 := by by_contra h'; exact (Finsupp.mem_support_iff.mp ha) (hp a (by omega))
  have h2 : b ≤ N2 := by by_contra h'; exact (Finsupp.mem_support_iff.mp hb) (hq b (by omega))
  omega

lemma mul_apply_lb (p q : R[T;T⁻¹]) (N1 N2 : ℤ) (hp : ∀ n, n < N1 → p n = 0)
    (hq : ∀ n, n < N2 → q n = 0) (n : ℤ) (hn : n < N1 + N2) : (p * q) n = 0 := by
  classical
  by_contra h
  have hm : n ∈ (p * q).support := Finsupp.mem_support_iff.mpr h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q hm)
  have h1 : N1 ≤ a := by by_contra h'; exact (Finsupp.mem_support_iff.mp ha) (hp a (by omega))
  have h2 : N2 ≤ b := by by_contra h'; exact (Finsupp.mem_support_iff.mp hb) (hq b (by omega))
  omega

variable {r : ℕ}

/-- Upper bounds for matrix–vector products. -/
lemma mulVec_apply_ub (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (v : Fin r → R[T;T⁻¹]) (N1 N2 : ℤ)
    (hh : ∀ i j n, N1 < n → h i j n = 0) (hv : ∀ j n, N2 < n → v j n = 0) (i : Fin r) (n : ℤ)
    (hn : N1 + N2 < n) : (h *ᵥ v) i n = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ => mul_apply_ub _ _ N1 N2 (hh i j) (hv j) n hn

lemma mulVec_apply_lb (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (v : Fin r → R[T;T⁻¹]) (N1 N2 : ℤ)
    (hh : ∀ i j n, n < N1 → h i j n = 0) (hv : ∀ j n, n < N2 → v j n = 0) (i : Fin r) (n : ℤ)
    (hn : n < N1 + N2) : (h *ᵥ v) i n = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ => mul_apply_lb _ _ N1 N2 (hh i j) (hv j) n hn

lemma mulVec_dotProduct (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (v w : Fin r → R[T;T⁻¹]) :
    (h *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (hᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose]

end Coeff

/-! ### Two-chart data of a vector bundle on `ℙ¹_R` -/

section Data

variable (R) (r : ℕ)

/-- `Λ = R[x, x⁻¹]^r`, the overlap. -/
abbrev Lam : Type u := Fin r → R[T;T⁻¹]

/-- `U₀ = Spec R[x]`: `R[x]^r → Λ`. -/
def iA : (Fin r → R[X]) →ₗ[R] Lam R r :=
  LinearMap.pi fun i => (Polynomial.toLaurentAlg (R := R)).toLinearMap ∘ₗ LinearMap.proj i

/-- `U∞ = Spec R[y]`, `y = x⁻¹`: `R[y]^r → Λ`, `y ↦ x⁻¹`. -/
def iI : (Fin r → R[X]) →ₗ[R] Lam R r :=
  LinearMap.pi fun i => (LaurentPolynomial.invert (R := R)).toLinearMap ∘ₗ
    (Polynomial.toLaurentAlg (R := R)).toLinearMap ∘ₗ LinearMap.proj i

variable {R r}

lemma iA_apply (a : Fin r → R[X]) (i : Fin r) : iA R r a i = toLaurent (a i) := rfl
lemma iI_apply (c : Fin r → R[X]) (i : Fin r) : iI R r c i = invert (toLaurent (c i)) := rfl

/-- Multiplication by a Laurent matrix. -/
def mv (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) : Lam R r →ₗ[R] Lam R r where
  toFun v := h *ᵥ v
  map_add' := mulVec_add h
  map_smul' c v := by
    rw [RingHom.id_apply, ← algebraMap_smul (R[T;T⁻¹]) c v, mulVec_smul, algebraMap_smul]

lemma mv_apply (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (v : Lam R r) : mv h v = h *ᵥ v := rfl

/-- The chart `U∞` of the bundle with transition matrix `h`: `c ↦ h · c(x⁻¹)`. -/
def rB (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) : (Fin r → R[X]) →ₗ[R] Lam R r := mv h ∘ₗ iI R r

lemma rB_apply (h : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (c : Fin r → R[X]) :
    rB h c = h *ᵥ iI R r c := rfl

variable (R r) in
/-- The residue pairing `β(λ, μ) = Res_{x=0}(λ · μ dx)`. -/
def resB : Lam R r →ₗ[R] Lam R r →ₗ[R] R :=
  LinearMap.mk₂ R (fun v w => (v ⬝ᵥ w) (-1))
    (fun v v' w => by dsimp only; rw [add_dotProduct]; rfl)
    (fun c v w => by dsimp only; rw [smul_dotProduct]; rfl)
    (fun v w w' => by dsimp only; rw [dotProduct_add]; rfl)
    (fun c v w => by dsimp only; rw [dotProduct_smul]; rfl)

lemma resB_apply (v w : Lam R r) : resB R r v w = (v ⬝ᵥ w) (-1) := rfl

end Data

/-! ### The lattice conditions -/

section Lattice

variable {r : ℕ}

lemma iA_single (i : Fin r) (j : ℕ) :
    iA R r (Pi.single i (X ^ j)) = Pi.single i (LaurentPolynomial.T j) := by
  funext k
  rw [iA_apply]
  by_cases h : k = i
  · subst h; simp [Polynomial.toLaurent_X_pow]
  · simp [Pi.single_apply, h]

lemma iI_single (i : Fin r) (j : ℕ) :
    iI R r (Pi.single i (X ^ j)) = Pi.single i (LaurentPolynomial.T (-(j : ℤ))) := by
  funext k
  rw [iI_apply]
  by_cases h : k = i
  · subst h; simp [Polynomial.toLaurent_X_pow]
  · simp [Pi.single_apply, h]

lemma resB_single (i : Fin r) (p : R[T;T⁻¹]) (w : Lam R r) :
    resB R r (Pi.single i p) w = (p * w i) (-1) := by
  rw [resB_apply, single_dotProduct]

lemma resB_single_T (i : Fin r) (m : ℤ) (w : Lam R r) :
    resB R r (Pi.single i (LaurentPolynomial.T m)) w = w i (-1 - m) := by
  rw [resB_single, T_mul_apply]

variable (g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹])

/-- The transition matrix of `E^∨ ⊗ ω = E^∨(−2)`: `x⁻² · (g^{-1})ᵀ`. -/
def dualM : Matrix (Fin r) (Fin r) R[T;T⁻¹] := (LaurentPolynomial.T (-2) : R[T;T⁻¹]) • g'ᵀ

variable {g g'} (hgg : g * g' = 1) (hg'g : g' * g = 1)

include hg'g in
lemma transpose_mul_dualM : gᵀ * dualM g' = (LaurentPolynomial.T (-2) : R[T;T⁻¹]) • 1 := by
  rw [dualM, Matrix.mul_smul, ← Matrix.transpose_mul, hg'g, Matrix.transpose_one]

lemma iA_dot (a a' : Fin r → R[X]) : iA R r a ⬝ᵥ iA R r a' = toLaurent (a ⬝ᵥ a') := by
  simp only [dotProduct, iA_apply, map_sum, map_mul]

lemma iI_dot (c c' : Fin r → R[X]) :
    iI R r c ⬝ᵥ iI R r c' = invert (toLaurent (c ⬝ᵥ c')) := by
  simp only [dotProduct, iI_apply, map_sum, map_mul]

theorem p1b_van0 (a a' : Fin r → R[X]) : resB R r (iA R r a) (iA R r a') = 0 := by
  rw [resB_apply, iA_dot, toL_apply]; simp

include hg'g in
theorem p1b_van1 (c c' : Fin r → R[X]) :
    resB R r (rB g c) (rB (dualM g') c') = 0 := by
  rw [resB_apply, rB_apply, rB_apply, mulVec_dotProduct, mulVec_mulVec,
    transpose_mul_dualM hg'g, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, iI_dot,
    T_mul_apply, invert_apply, toL_apply]
  simp

theorem p1b_ann0 (a' : Lam R r) (h : ∀ m, resB R r (iA R r m) a' = 0) :
    ∃ n, iA R r n = a' := by
  refine ⟨fun i => trunc (a' i), funext fun i => ?_⟩
  rw [iA_apply]
  apply eq_toL_of_nonneg
  intro n hn
  have := h (Pi.single i (X ^ (-1 - n).toNat))
  rw [iA_single, resB_single_T] at this
  rwa [show -1 - (((-1 - n).toNat : ℕ) : ℤ) = n by omega] at this

include hgg in
theorem p1b_ann1 (b' : Lam R r) (h : ∀ m, resB R r (rB g m) b' = 0) :
    ∃ n, rB (dualM g') n = b' := by
  set μ := gᵀ *ᵥ b' with hμ
  have hμ0 : ∀ i n, -1 ≤ n → μ i n = 0 := fun i n hn => by
    have := h (Pi.single i (X ^ (n + 1).toNat))
    rw [resB_apply, rB_apply, mulVec_dotProduct, iI_single, single_dotProduct, T_mul_apply,
      ← hμ] at this
    rwa [show -1 - -(((n + 1).toNat : ℕ) : ℤ) = n by omega] at this
  let c : Fin r → R[X] := fun i => trunc (invert ((LaurentPolynomial.T 2 : R[T;T⁻¹]) * μ i))
  have hc : ∀ i, toLaurent (c i) = invert ((LaurentPolynomial.T 2 : R[T;T⁻¹]) * μ i) := fun i => by
    apply eq_toL_of_nonneg
    intro n hn
    rw [invert_apply, T_mul_apply]
    exact hμ0 i _ (by omega)
  refine ⟨c, ?_⟩
  have hI : iI R r c = (LaurentPolynomial.T 2 : R[T;T⁻¹]) • μ := funext fun i => by
    rw [iI_apply, hc, involutive_invert]; rfl
  rw [rB_apply, hI, dualM, smul_mulVec, mulVec_smul, smul_smul, ← T_add, show (-2 : ℤ) + 2 = 0 by
    norm_num, T_zero, one_smul, hμ, mulVec_mulVec, ← Matrix.transpose_mul, hgg,
    Matrix.transpose_one, one_mulVec]

theorem iA_injective : Function.Injective (iA R r) := fun a b h =>
  funext fun i => Polynomial.toLaurent_injective (congrFun h i)

include hg'g in
theorem rB_dualM_injective : Function.Injective (rB (R := R) (dualM g')) := fun a b h => by
  have h1 : ((LaurentPolynomial.T 2 : R[T;T⁻¹]) • gᵀ) * dualM g' = 1 := by
    rw [dualM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← T_add,
      show (2 : ℤ) + -2 = 0 by norm_num, T_zero, one_smul, ← Matrix.transpose_mul, hg'g,
      Matrix.transpose_one]
  have h2 : iI R r a = iI R r b := by
    have := congrArg (fun v => ((LaurentPolynomial.T 2 : R[T;T⁻¹]) • gᵀ) *ᵥ v) h
    simp only [rB_apply, mulVec_mulVec, h1, one_mulVec] at this
    exact this
  funext i
  have := congrFun h2 i
  rw [iI_apply, iI_apply] at this
  exact Polynomial.toLaurent_injective (invert.injective this)

theorem resB_nondeg (a' : Lam R r) (h : ∀ c, resB R r c a' = 0) : a' = 0 := by
  funext i; ext n
  have := h (Pi.single i (LaurentPolynomial.T (-1 - n)))
  rw [resB_single_T, show -1 - (-1 - n) = n by ring] at this
  simpa using this

lemma T_apply (n k : ℤ) : (LaurentPolynomial.T n : R[T;T⁻¹]) k = if (n : ℤ) = k then 1 else 0 := by
  rw [LaurentPolynomial.T]; exact Finsupp.single_apply

lemma mulVec_single_apply (M : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (j : Fin r) (x : R[T;T⁻¹])
    (i : Fin r) : (M *ᵥ Pi.single j x) i = M i j * x := dotProduct_single _ _ _

variable {N : ℕ} (hN' : ∀ i j n, (N : ℤ) < |n| → g' i j n = 0)

include hgg hN' in
/-- **The tail lies in `B`**: `x^m eᵢ ∈ g · R[x⁻¹]^r` for `m < −N`. -/
lemma single_mem_rB (i : Fin r) (m : ℤ) (hm : m < -(N : ℤ)) :
    ∃ c, rB g c = Pi.single i (LaurentPolynomial.T m) := by
  set q := g' *ᵥ Pi.single i (LaurentPolynomial.T m : R[T;T⁻¹])
  let c : Fin r → R[X] := fun j => trunc (invert (q j))
  have hc : ∀ j, toLaurent (c j) = invert (q j) := fun j => by
    apply eq_toL_of_nonneg
    intro n hn
    rw [invert_apply]
    show (g' *ᵥ Pi.single i (LaurentPolynomial.T m : R[T;T⁻¹])) j (-n) = 0
    rw [mulVec_single_apply, mul_comm, T_mul_apply]
    exact hN' j i _ (by rw [abs_of_pos (by omega)]; omega)
  refine ⟨c, ?_⟩
  have hI : iI R r c = q := funext fun j => by rw [iI_apply, hc, involutive_invert]
  rw [rB_apply, hI, mulVec_mulVec, hgg, one_mulVec]

lemma exists_ub (μ : Lam R r) : ∃ M : ℤ, ∀ i n, M < n → μ i n = 0 := by
  classical
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.biUnion fun i => (μ i).support)
  refine ⟨M, fun i n hn => ?_⟩
  by_contra h
  have := hM n (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)
  omega

/-- The basis `x^n eᵢ` of `Λ` over `R`. -/
def lamBasis : Basis ((_ : Fin r) × ℤ) R (Lam R r) :=
  Pi.basis fun _ => AddMonoidAlgebra.basis ℤ R

lemma lamBasis_apply (i : Fin r) (n : ℤ) :
    lamBasis (R := R) ⟨i, n⟩ = Pi.single i (LaurentPolynomial.T n) := by
  rw [lamBasis, Pi.basis_apply]; rfl

include hgg hN' in
/-- **Fredholm representability** on `ℙ¹_R`. -/
theorem p1b_rep (χ : Module.Dual R (Lam R r)) (h0 : ∀ m, χ (iA R r m) = 0) (μ : Lam R r)
    (h1 : ∀ m, χ (rB g m) = resB R r (rB g m) μ) : ∃ a', ∀ c, χ c = resB R r c a' := by
  obtain ⟨M, hM⟩ := exists_ub μ
  set K : ℕ := (max M N).toNat + 1 with hK
  let a' : Lam R r := fun i => ∑ n ∈ Finset.range K,
    χ (Pi.single i (LaurentPolynomial.T (-1 - n))) • (LaurentPolynomial.T n : R[T;T⁻¹])
  have ha' : ∀ i k, a' i k =
      if 0 ≤ k ∧ k < K then χ (Pi.single i (LaurentPolynomial.T (-1 - k))) else 0 := by
    intro i k
    show (∑ n ∈ Finset.range K, χ (Pi.single i (LaurentPolynomial.T (-1 - n))) •
      (LaurentPolynomial.T n : R[T;T⁻¹])) k = _
    rw [Finsupp.finset_sum_apply]
    rw [Finset.sum_congr rfl fun n _ => by rw [Finsupp.smul_apply, T_apply, smul_eq_mul]]
    split_ifs with hk
    · rw [Finset.sum_eq_single k.toNat]
      · rw [if_pos (by omega), mul_one, Int.toNat_of_nonneg hk.1]
      · intro n _ hn; rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · exact Finset.sum_eq_zero fun n hn => by
        rw [if_neg (by have := Finset.mem_range.mp hn; omega), mul_zero]
  refine ⟨a', fun c => ?_⟩
  have key : χ = (resB R r).flip a' := by
    refine lamBasis.ext fun ⟨i, m⟩ => ?_
    rw [lamBasis_apply, LinearMap.flip_apply, resB_single_T, ha']
    by_cases hm0 : 0 ≤ m
    · rw [if_neg (by omega), show (LaurentPolynomial.T m : R[T;T⁻¹]) =
        LaurentPolynomial.T ((m.toNat : ℕ) : ℤ) by rw [Int.toNat_of_nonneg hm0], ← iA_single, h0]
    · by_cases hmK : -1 - m < K
      · rw [if_pos ⟨by omega, hmK⟩, show -1 - (-1 - m) = m by ring]
      · rw [if_neg (by omega)]
        obtain ⟨c', hc'⟩ := single_mem_rB hgg hN' i m (by omega)
        rw [← hc', h1, hc', resB_single_T]
        exact hM i _ (by omega)
  rw [key, LinearMap.flip_apply]

include hgg hg'g hN' in
/-- **The lattice conditions for a vector bundle on `ℙ¹_R`** with transition matrix `g`. -/
theorem p1b_lattice :
    LatticeDuality (iA R r) (rB g) (iA R r) (rB (dualM g')) (resB R r) where
  van0 := p1b_van0
  van1 := p1b_van1 hg'g
  ann0 := p1b_ann0
  ann1 := p1b_ann1 hgg
  inj0 := iA_injective
  inj1 := rB_dualM_injective hg'g
  nondeg := resB_nondeg
  rep χ h0 μ h1 := p1b_rep hgg hN' χ h0 μ h1

end Lattice

/-! ### Degree boxes -/

section Box

variable {r : ℕ} (K : ℕ)

/-- `(Fin r → Fin (K+1) → R) → R[x]^r`, `v ↦ (Σⱼ vᵢⱼ xʲ)ᵢ`. -/
def boxMap : (Fin r → Fin (K + 1) → R) →ₗ[R] (Fin r → R[X]) :=
  LinearMap.pi fun i => (∑ j : Fin (K + 1), (LinearMap.proj j).smulRight (X ^ (j : ℕ) : R[X])) ∘ₗ
    LinearMap.proj i

lemma boxMap_coeff (v : Fin r → Fin (K + 1) → R) (i : Fin r) (k : ℕ) :
    (boxMap K v i).coeff k = if h : k < K + 1 then v i ⟨k, h⟩ else 0 := by
  simp only [boxMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, finset_sum_coeff,
    coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩ (fun j _ hj => if_neg (fun e => hj (Fin.ext e.symm)))
      (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun j _ => if_neg (fun e => h (by have := j.2; omega))

lemma boxMap_injective : Function.Injective (boxMap (R := R) (r := r) K) := fun v w h => by
  funext i j
  have := congrArg (fun a => (a i).coeff j) h
  simp only [boxMap_coeff, dif_pos j.2] at this
  exact this

/-- `R[x]^r_{≤ K}`. -/
abbrev box : Submodule R (Fin r → R[X]) := LinearMap.range (boxMap (R := R) (r := r) K)

/-- `R[x]^r_{≤ K} ≃ R^{r(K+1)}`. -/
def boxEquiv : (Fin r → Fin (K + 1) → R) ≃ₗ[R] box (R := R) (r := r) K :=
  LinearEquiv.ofInjective _ (boxMap_injective K)

instance : Module.Finite R (box (R := R) (r := r) K) := Module.Finite.equiv (boxEquiv K)
instance : Module.Projective R (box (R := R) (r := r) K) := Module.Projective.of_equiv (boxEquiv K)

lemma mem_box (a : Fin r → R[X]) (h : ∀ i k, K < k → (a i).coeff k = 0) :
    a ∈ box (R := R) (r := r) K := by
  refine ⟨fun i j => (a i).coeff j, funext fun i => Polynomial.ext fun k => ?_⟩
  rw [boxMap_coeff]
  split_ifs with hk
  · rfl
  · exact (h i k (by omega)).symm

lemma boxEquiv_single (i : Fin r) (j : Fin (K + 1)) (c : R) :
    (boxEquiv K (Pi.single i (Pi.single j c)) : Fin r → R[X]) =
      c • (Pi.single i (X ^ (j : ℕ) : R[X]) : Fin r → R[X]) := by
  funext i'
  refine Polynomial.ext fun k => ?_
  show (boxMap K _ i').coeff k = _
  rw [boxMap_coeff]
  by_cases hi : i' = i
  · subst hi
    simp only [Pi.single_eq_same, Pi.smul_apply, coeff_smul, coeff_X_pow, smul_eq_mul]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Pi.single_apply, if_neg (fun e => h2 (by rw [← e]))]; simp
    · omega
    · simp
  · simp [Pi.single_apply, hi]

/-- **Residue representability on a degree box**: if `δᵢⱼ` are dual to the images of `xʲ eᵢ`,
every functional on `R[x]^r_{≤K}` is `β(ρ(·), α)`. -/
lemma box_rep (ρ : (Fin r → R[X]) →ₗ[R] Lam R r) (δ : Fin r → Fin (K + 1) → Lam R r)
    (hδ : ∀ i j i' j', resB R r (ρ (Pi.single i (X ^ (j : ℕ)))) (δ i' j') =
      if i = i' ∧ j = j' then 1 else 0)
    (ψ0 : Module.Dual R (box (R := R) (r := r) K)) :
    ∃ α : Lam R r, ∀ m : box (R := R) (r := r) K, ψ0 m = resB R r (ρ m) α := by
  classical
  let α := ∑ i, ∑ j, ψ0 (boxEquiv K (Pi.single i (Pi.single j 1))) • δ i j
  refine ⟨α, fun m => ?_⟩
  obtain ⟨v, rfl⟩ := (boxEquiv K).surjective m
  have key : ψ0 ∘ₗ (boxEquiv K).toLinearMap =
      (resB R r).flip α ∘ₗ ρ ∘ₗ (box (R := R) (r := r) K).subtype ∘ₗ (boxEquiv K).toLinearMap := by
    refine LinearMap.pi_ext fun i x => ?_
    rw [show (Pi.single i x : Fin r → Fin (K + 1) → R) = ∑ j, Pi.single i (Pi.single j (x j)) by
      ext i' j'
      by_cases hi : i' = i
      · subst hi; simp [Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, Pi.single_apply, hi]]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      LinearMap.flip_apply, boxEquiv_single, map_smul, LinearMap.smul_apply]
    rw [show (Pi.single i (Pi.single j (x j)) : Fin r → Fin (K + 1) → R) =
        x j • (Pi.single i (Pi.single j (1 : R)) : Fin r → Fin (K + 1) → R) by
          simp [← Pi.single_smul], map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    congr 1
    simp only [α, map_sum, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun j' _ =>
      if_neg (fun h => hi' h.1.symm)) (by simp)]
    rw [Finset.sum_eq_single j (fun j' _ hj' => if_neg (fun h => hj' (Fin.ext h.2.symm)))
      (by simp)]
    rw [if_pos ⟨rfl, rfl⟩]
  exact LinearMap.congr_fun key v

end Box


/-! ### The window model -/

section Win

variable {r : ℕ} (N : ℕ)

/-- The window `x^{−1−j} eᵢ`, `j < N`. -/
def wvec (k : Fin (r * N)) : Lam R r :=
  Pi.single (finProdFinEquiv.symm k).1
    (LaurentPolynomial.T (-1 - ((finProdFinEquiv.symm k).2 : ℕ)))

/-- **The window** `f : R^{rN} → Λ`, onto the span of `x^{−1−j} eᵢ` (`0 ≤ j < N`). -/
def fW : (Fin (r * N) → R) →ₗ[R] Lam R r :=
  ∑ k, (LinearMap.proj k).smulRight (wvec (R := R) N k)

lemma fW_apply (y : Fin (r * N) → R) : fW (R := R) N y = ∑ k, y k • wvec N k := by
  simp [fW]

lemma fW_coeff_zero (y : Fin (r * N) → R) (i : Fin r) (n : ℤ) (hn : 0 ≤ n ∨ n < -(N : ℤ)) :
    fW (R := R) N y i n = 0 := by
  rw [fW_apply, Finset.sum_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Pi.smul_apply, Finsupp.smul_apply, wvec, Pi.single_apply]
  split_ifs
  · rw [T_apply, if_neg]; · simp
    have := ((finProdFinEquiv.symm k).2).2; omega
  · simp

lemma fW_single (k : Fin (r * N)) : fW (R := R) N (Pi.single k 1) = wvec N k := by
  rw [fW_apply, Finset.sum_eq_single k (fun k' _ hk' => by rw [Pi.single_apply, if_neg hk',
    zero_smul]) (by simp), Pi.single_eq_same, one_smul]

end Win

section WinModel

variable {r : ℕ} (N : ℕ) {h h' : Matrix (Fin r) (Fin r) R[T;T⁻¹]} (hhh : h * h' = 1)
  (hh'h : h' * h = 1)
  (hN : ∀ i j n, (N : ℤ) < |n| → h i j n = 0) (hN' : ∀ i j n, (N : ℤ) < |n| → h' i j n = 0)

include hhh hN' in
/-- **The window, the chart at `0` and the chart at `∞` span `Λ`.** -/
theorem win_hf : ∀ z, ∃ y c, z = fW (R := R) N y - cech2 (iA R r) (rB h) c := by
  intro z
  have hS : (⊤ : Submodule R (Lam R r)) ≤
      LinearMap.range (fW (R := R) N) ⊔ LinearMap.range (cech2 (iA R r) (rB h)) := by
    rw [← lamBasis.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, m⟩, rfl⟩
    rw [lamBasis_apply]
    by_cases hm0 : 0 ≤ m
    · refine Submodule.mem_sup_right ⟨(-Pi.single i (X ^ m.toNat), 0), ?_⟩
      rw [cech2_apply, map_zero, map_neg, zero_sub, neg_neg, iA_single, Int.toNat_of_nonneg hm0]
    · by_cases hmN : -(N : ℤ) ≤ m
      · refine Submodule.mem_sup_left ⟨Pi.single (finProdFinEquiv (i, ⟨(-1 - m).toNat, by omega⟩)) 1,
          ?_⟩
        rw [fW_single, wvec, Equiv.symm_apply_apply]
        show (Pi.single i (LaurentPolynomial.T (-1 - (((-1 - m).toNat : ℕ) : ℤ))) : Lam R r) = _
        congr 2; omega
      · obtain ⟨c, hc⟩ := single_mem_rB hhh hN' i m (by omega)
        refine Submodule.mem_sup_right ⟨(0, c), ?_⟩
        rw [cech2_apply, map_zero, sub_zero, hc]
  obtain ⟨y', ⟨y, rfl⟩, z', ⟨c, rfl⟩, hz⟩ := Submodule.mem_sup.mp (hS Submodule.mem_top)
  exact ⟨y, -c, by rw [map_neg, sub_neg_eq_add, hz]⟩

include hh'h hN hN' in
/-- **The degree bounds of the window model**: `a ∈ R[x]^r_{≤N}`, `c ∈ R[y]^r_{≤2N}`. -/
theorem win_hb : ∀ x ∈ fpP0 (cech2 (iA R r) (rB h)) (fW (R := R) N),
    x.2.1 ∈ box (R := R) (r := r) N ∧ x.2.2 ∈ box (R := R) (r := r) (2 * N) := by
  rintro ⟨y, a, c⟩ hx
  simp only [fpP0, LinearMap.mem_ker, coneOut_apply, cech2_apply] at hx
  have hA : iA R r a = rB h c - fW N y := by rw [← sub_eq_zero, ← hx]; abel
  have hI : ∀ i n, 0 < n → iI R r c i n = 0 := fun i n hn => by
    rw [iI_apply, invert_apply, toL_apply, if_neg (by omega)]
  have hB : ∀ i n, (N : ℤ) < n → rB h c i n = 0 := fun i n hn =>
    mulVec_apply_ub h _ N 0 (fun i j n hn => hN i j n (by rw [abs_of_pos (by omega)]; omega))
      (fun j n hn => hI j n hn) i n (by omega)
  refine ⟨mem_box N a fun i k hk => ?_, mem_box (2 * N) c fun i k hk => ?_⟩
  · have := congrFun hA i
    have h1 := congrArg (fun p : R[T;T⁻¹] => p (k : ℤ)) this
    simp only [iA_apply, toL_apply, Nat.cast_nonneg, if_true, Int.toNat_natCast, Pi.sub_apply] at h1
    rw [h1, Finsupp.sub_apply, hB i _ (by omega), fW_coeff_zero N y i _ (Or.inl (by omega)),
      sub_zero]
  · have hc : iI R r c = h' *ᵥ (fW N y + iA R r a) := by
      rw [hA, add_sub_cancel, rB_apply, mulVec_mulVec, hh'h, one_mulVec]
    have h1 := congrArg (fun v : Lam R r => v i (-(k : ℤ))) hc
    simp only [iI_apply, invert_apply, neg_neg, toL_apply, Nat.cast_nonneg, if_true,
      Int.toNat_natCast] at h1
    rw [h1]
    refine mulVec_apply_lb h' _ (-(N : ℤ)) (-(N : ℤ))
      (fun i j n hn => hN' i j n (by rw [abs_of_neg (by omega)]; omega)) (fun j n hn => ?_) i _
      (by omega)
    rw [Pi.add_apply, Finsupp.add_apply, fW_coeff_zero N y j n (Or.inr hn), iA_apply, toL_apply,
      if_neg (by omega), add_zero]

end WinModel

/-! ### Serre duality for an arbitrary vector bundle -/

section Duality

variable {r : ℕ} {g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]} (hgg : g * g' = 1) (hg'g : g' * g = 1)
  {N : ℕ} (hN : ∀ i j n, (N : ℤ) < |n| → g i j n = 0) (hN' : ∀ i j n, (N : ℤ) < |n| → g' i j n = 0)

lemma iA_dual (i : Fin r) (j : ℕ) (i' : Fin r) (j' : ℕ) :
    resB R r (iA R r (Pi.single i (X ^ j))) (Pi.single i' (LaurentPolynomial.T (-1 - j'))) =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [iA_single, resB_single_T, Pi.single_apply]
  by_cases hi : i = i'
  · subst hi; rw [if_pos rfl, T_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (by omega), if_neg (by tauto)]
  · rw [if_neg hi, if_neg (fun h => hi h.1)]; rfl

include hg'g in
lemma rB_dual (i : Fin r) (j : ℕ) (i' : Fin r) (j' : ℕ) :
    resB R r (rB g (Pi.single i (X ^ j))) (g'ᵀ *ᵥ Pi.single i' (LaurentPolynomial.T ((j' : ℤ) - 1))) =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [rB_apply, resB_apply, mulVec_dotProduct, mulVec_mulVec, ← Matrix.transpose_mul, hg'g,
    Matrix.transpose_one, one_mulVec, iI_single, ← resB_apply, resB_single_T, Pi.single_apply]
  by_cases hi : i = i'
  · subst hi; rw [if_pos rfl, T_apply]
    by_cases hj : j = j'
    · subst hj; rw [if_pos (by ring), if_pos ⟨rfl, rfl⟩]
    · rw [if_neg (by omega), if_neg (by tauto)]
  · rw [if_neg hi, if_neg (fun h => hi h.1)]; rfl

include hgg hg'g hN hN' in
/-- **Degree-zero functionals of the window model are residue functionals.** -/
theorem p1b_hext (ψ : Module.Dual R (fpP0 (cech2 (iA R r) (rB g)) (fW (R := R) N))) :
    ∃ φ : Module.Dual R (Fin (r * N) → R), ∃ α γ : Lam R r, ∀ p, ψ p =
      φ (fpD (cech2 (iA R r) (rB g)) (fW N) p) +
        resB R r (iA R r (fpU0 (cech2 (iA R r) (rB g)) (fW N) p).1) α +
        resB R r (rB g (fpU0 (cech2 (iA R r) (rB g)) (fW N) p).2) γ :=
  fp_hext (iA R r) (rB g) (fW N) (win_hf N hgg hN') (box N) (box (2 * N))
    (win_hb N hg'g hN hN')
    (box_rep N (iA R r) (fun i j => Pi.single i (LaurentPolynomial.T (-1 - (j : ℕ))))
      (fun i j i' j' => by rw [iA_dual]; try simp [Fin.ext_iff]))
    (box_rep (2 * N) (rB g) (fun i j => g'ᵀ *ᵥ Pi.single i (LaurentPolynomial.T (((j : ℕ) : ℤ) - 1)))
      (fun i j i' j' => by rw [rB_dual hg'g]; try simp [Fin.ext_iff])) ψ

include hgg hg'g hN hN' in
/-- **Serre duality for an arbitrary vector bundle on `ℙ¹_R`** (any commutative ring `R`, any
transition matrix `g ∈ GL_r(R[x, x⁻¹])`), on the window model of `C(E)`:
`C(E^∨ ⊗ ω) → P^∨[−1]` is a quasi-isomorphism. -/
theorem p1Bundle_isSerreDuality :
    IsSerreDuality (rB g) (iA R r) (rB (dualM g')) (resB R r)
      (fpD (cech2 (iA R r) (rB g)) (fW (R := R) N)) (fpU0 (cech2 (iA R r) (rB g)) (fW N)) (fW N) :=
  isSerreDuality_of_lattice (p1b_lattice hgg hg'g hN') (fp_isQIso _ _ (win_hf N hgg hN'))
    (p1b_hext hgg hg'g hN hN')

include hgg hg'g hN hN' in
theorem p1Bundle_model_finite :
    Module.Finite R (fpP0 (cech2 (iA R r) (rB g)) (fW (R := R) N)) :=
  fp_finite_of_box (iA R r) (rB g) (fW N) (win_hf N hgg hN') (box N) (box (2 * N))
    (win_hb N hg'g hN hN')

include hgg hg'g hN hN' in
theorem p1Bundle_model_projective :
    Module.Projective R (fpP0 (cech2 (iA R r) (rB g)) (fW (R := R) N)) :=
  fp_projective_of_box (iA R r) (rB g) (fW N) (win_hf N hgg hN') (box N) (box (2 * N))
    (win_hb N hg'g hN hN')

/-! #### The dual bundle `E^∨ ⊗ ω` -/

/-- The inverse `x² gᵀ` of `dualM g'`. -/
def dualInv (g : Matrix (Fin r) (Fin r) R[T;T⁻¹]) : Matrix (Fin r) (Fin r) R[T;T⁻¹] :=
  (LaurentPolynomial.T 2 : R[T;T⁻¹]) • gᵀ

include hgg in
lemma dualM_mul_dualInv : dualM g' * dualInv g = 1 := by
  rw [dualM, dualInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← T_add,
    show (-2 : ℤ) + 2 = 0 by norm_num, T_zero, one_smul, ← Matrix.transpose_mul, hgg,
    Matrix.transpose_one]

include hg'g in
lemma dualInv_mul_dualM : dualInv g * dualM g' = 1 := by
  rw [dualM, dualInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← T_add,
    show (2 : ℤ) + -2 = 0 by norm_num, T_zero, one_smul, ← Matrix.transpose_mul, hg'g,
    Matrix.transpose_one]

include hN' in
lemma dualM_bound : ∀ i j n, ((N + 2 : ℕ) : ℤ) < |n| → dualM g' i j n = 0 := fun i j n hn => by
  rw [dualM, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, T_mul_apply]
  have key : (N : ℤ) < |n - -2| := by
    push_cast at hn
    rcases abs_cases n with h1 | h1 <;> rcases abs_cases (n - -2) with h2 | h2 <;> omega
  exact hN' j i _ key

include hN in
lemma dualInv_bound : ∀ i j n, ((N + 2 : ℕ) : ℤ) < |n| → dualInv g i j n = 0 := fun i j n hn => by
  rw [dualInv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, T_mul_apply]
  have key : (N : ℤ) < |n - 2| := by
    push_cast at hn
    rcases abs_cases n with h1 | h1 <;> rcases abs_cases (n - 2) with h2 | h2 <;> omega
  exact hN j i _ key

include hgg hN in
/-- The window model of `C(E^∨ ⊗ ω)`. -/
theorem p1Bundle_dual_model :
    IsQIso (fpD (cech2 (iA R r) (rB (dualM g'))) (fW (R := R) (N + 2)))
      (cech2 (iA R r) (rB (dualM g'))) (fpU0 (cech2 (iA R r) (rB (dualM g'))) (fW (N + 2)))
      (fW (N + 2)) :=
  fp_isQIso _ _ (win_hf (N + 2) (dualM_mul_dualInv hgg) (dualInv_bound hN))

include hgg hg'g hN hN' in
theorem p1Bundle_dual_model_finite :
    Module.Finite R (fpP0 (cech2 (iA R r) (rB (dualM g'))) (fW (R := R) (N + 2))) :=
  fp_finite_of_box (iA R r) (rB (dualM g')) (fW (N + 2))
    (win_hf (N + 2) (dualM_mul_dualInv hgg) (dualInv_bound hN)) (box (N + 2)) (box (2 * (N + 2)))
    (win_hb (N + 2) (dualInv_mul_dualM hg'g) (dualM_bound hN') (dualInv_bound hN))

include hgg hg'g hN hN' in
theorem p1Bundle_dual_model_projective :
    Module.Projective R (fpP0 (cech2 (iA R r) (rB (dualM g'))) (fW (R := R) (N + 2))) :=
  fp_projective_of_box (iA R r) (rB (dualM g')) (fW (N + 2))
    (win_hf (N + 2) (dualM_mul_dualInv hgg) (dualInv_bound hN)) (box (N + 2)) (box (2 * (N + 2)))
    (win_hb (N + 2) (dualInv_mul_dualM hg'g) (dualM_bound hN') (dualInv_bound hN))

end Duality

/-! ### Bounds, ranks, and the Serre duality data -/

section BundleData

variable {r : ℕ}

/-- Every Laurent matrix has a support bound. -/
lemma exists_matrix_bound (g : Matrix (Fin r) (Fin r) R[T;T⁻¹]) :
    ∃ N : ℕ, ∀ i j n, (N : ℤ) < |n| → g i j n = 0 := by
  classical
  obtain ⟨M, hM⟩ := Finset.exists_le ((Finset.univ : Finset (Fin r × Fin r)).biUnion fun ij =>
    (g ij.1 ij.2).support.image Int.natAbs)
  refine ⟨M, fun i j n hn => ?_⟩
  by_contra h
  have := hM n.natAbs (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
    Finset.mem_image.mpr ⟨n, Finsupp.mem_support_iff.mpr h, rfl⟩⟩)
  have : |n| ≤ (M : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast this
  omega

/-- Over a connected base, a finite projective module has a constant rank. -/
lemma hasRank_of_preconnected [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ n, HasRank (R := R) P n := by
  obtain ⟨p0⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  haveI := Module.finitePresentation_of_projective R P
  exact ⟨rankAtStalk (R := R) P p0, fun p =>
    (Module.isLocallyConstant_rankAtStalk (R := R) (M := P)).apply_eq_of_preconnectedSpace p p0⟩

/-- The support bound used for the window. -/
def bundleN (g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]) : ℕ :=
  max (exists_matrix_bound g).choose (exists_matrix_bound g').choose

lemma bundleN_g (g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]) :
    ∀ i j n, (bundleN g g' : ℤ) < |n| → g i j n = 0 := fun i j n hn =>
  (exists_matrix_bound g).choose_spec i j n (by
    have := le_max_left (exists_matrix_bound g).choose (exists_matrix_bound g').choose
    unfold bundleN at hn; omega)

lemma bundleN_g' (g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]) :
    ∀ i j n, (bundleN g g' : ℤ) < |n| → g' i j n = 0 := fun i j n hn =>
  (exists_matrix_bound g').choose_spec i j n (by
    have := le_max_right (exists_matrix_bound g).choose (exists_matrix_bound g').choose
    unfold bundleN at hn; omega)

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
  (g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]) (hgg : g * g' = 1) (hg'g : g' * g = 1)

include hgg hg'g in
/-- **Serre duality data for an arbitrary vector bundle on `ℙ¹_R`** (connected base): the bundle
`E` with transition matrix `g`, `E^∨ ⊗ ω` with `x⁻² (g^{-1})ᵀ`, the residue pairing, and the
window models. -/
def p1BundleData : SerreData R :=
  haveI := p1Bundle_model_finite hgg hg'g (bundleN_g g g') (bundleN_g' g g')
  haveI := p1Bundle_model_projective hgg hg'g (bundleN_g g g') (bundleN_g' g g')
  haveI := p1Bundle_dual_model_finite hgg hg'g (bundleN_g g g') (bundleN_g' g g')
  haveI := p1Bundle_dual_model_projective hgg hg'g (bundleN_g g g') (bundleN_g' g g')
  { M0 := Fin r → R[X]
    M1 := Fin r → R[X]
    M01 := Lam R r
    N0 := Fin r → R[X]
    N1 := Fin r → R[X]
    N01 := Lam R r
    P0 := fpP0 (cech2 (iA R r) (rB g)) (fW (R := R) (bundleN g g'))
    P1 := Fin (r * bundleN g g') → R
    Q0 := fpP0 (cech2 (iA R r) (rB (dualM g'))) (fW (R := R) (bundleN g g' + 2))
    Q1 := Fin (r * (bundleN g g' + 2)) → R
    r0 := iA R r
    r1 := rB g
    s0 := iA R r
    s1 := rB (dualM g')
    β := resB R r
    van0 := p1b_van0
    van1 := p1b_van1 hg'g
    dP := fpD _ _
    u0 := fpU0 _ _
    u1 := fW _
    model := fp_isQIso _ _ (win_hf _ hgg (bundleN_g' g g'))
    dQ := fpD _ _
    v0 := fpU0 _ _
    v1 := fW _
    modelQ := p1Bundle_dual_model hgg (bundleN_g g g')
    p0 := (hasRank_of_preconnected (fpP0 (cech2 (iA R r) (rB g)) (fW (R := R) (bundleN g g')))).choose
    p1 := r * bundleN g g'
    q0 := (hasRank_of_preconnected
      (fpP0 (cech2 (iA R r) (rB (dualM g'))) (fW (R := R) (bundleN g g' + 2)))).choose
    q1 := r * (bundleN g g' + 2)
    hP0 := (hasRank_of_preconnected _).choose_spec
    hP1 := hasRank_of_basis (Pi.basisFun R _)
    hQ0 := (hasRank_of_preconnected _).choose_spec
    hQ1 := hasRank_of_basis (Pi.basisFun R _)
    duality := p1Bundle_isSerreDuality hgg hg'g (bundleN_g g g') (bundleN_g' g g') }

/-- **`det RΓ(E^∨ ⊗ ω) ≃ det RΓ(E)` for an arbitrary vector bundle `E` on `ℙ¹_R`.** -/
def p1BundleSerreDet :
    detCx (R := R) (p1BundleData g g' hgg hg'g).Q0 (p1BundleData g g' hgg hg'g).Q1
        (p1BundleData g g' hgg hg'g).q0 (p1BundleData g g' hgg hg'g).q1 ≃ₗ[R]
      detCx (R := R) (p1BundleData g g' hgg hg'g).P0 (p1BundleData g g' hgg hg'g).P1
        (p1BundleData g g' hgg hg'g).p0 (p1BundleData g g' hgg hg'g).p1 :=
  (p1BundleData g g' hgg hg'g).det

end BundleData

end ArithCoh.Deligne
