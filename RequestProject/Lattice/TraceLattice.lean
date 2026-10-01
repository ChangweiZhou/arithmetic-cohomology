module

public import Mathlib
public import RequestProject.Lattice.Frey

/-!
# Trace lattices, the discriminant factor and torsion orders (C.01, C.02, C.04, Frey.05)

* **C.01**: every `ℤ`-linear functional on `𝓞_K` is `x ↦ Tr_{K/ℚ}(a x)` for a unique `a ∈ K`
  (necessarily in the codifferent); and characters of a free `ℤ`-module are arbitrary values
  on a basis (the character torus).
* **C.02**: for a fractional ideal `I`, `-log covol(I) = hdeg(I) - ½ log |D_K|`, where the
  covolume is taken for the trace Euclidean norm (non-real places counted twice).
* **C.04 (torsion part)**: if a full-rank sublattice `B₀ ⊆ B₁` is given by an integer matrix `A`,
  then the dual map has matrix `Aᵀ`, and `#coker(B₁^† → B₀^†) = #(B₁/B₀) = |det A|`.
* **Frey.05 (lattice part)**: `#(ℤ³ / T_{a,b} ℤ³) = abc`.
-/

@[expose] public section

noncomputable section

open NumberField nonZeroDivisors

namespace ArithCoh

/-! ## C.01 -/

/-- **C.01 (codifferent and integral characters).** For a number field `K`, every `ℤ`-linear
functional `f : 𝓞_K → ℤ` is of the form `x ↦ Tr_{K/ℚ}(a x)` for a unique `a ∈ K`. -/
theorem trace_dual_functional {K : Type*} [Field K] [NumberField K] (f : Module.Dual ℤ (𝓞 K)) :
    ∃! a : K, ∀ x : 𝓞 K, Algebra.trace ℚ K (a * x) = f x := by
  classical
  have hB := traceForm_nondegenerate ℚ K
  let b := integralBasis K
  let d := (Algebra.traceForm ℚ K).dualBasis hB b
  have hdb : ∀ i j, Algebra.trace ℚ K (d i * algebraMap (𝓞 K) K (RingOfIntegers.basis K j)) =
      if j = i then 1 else 0 := fun i j => by
    rw [← integralBasis_apply]
    exact (Algebra.traceForm ℚ K).apply_dualBasis_left hB b i j
  have h0 : ∀ a' : K, (∀ x : 𝓞 K, Algebra.trace ℚ K (a' * x) = 0) → a' = 0 := by
    intro a' ha'
    have : Algebra.traceForm ℚ K a' = 0 := by
      refine b.ext fun j => ?_
      simp only [Algebra.traceForm_apply, LinearMap.zero_apply, b, integralBasis_apply]
      exact ha' _
    exact hB.1 a' (fun n => by rw [this]; rfl)
  set a₀ := ∑ i, (f (RingOfIntegers.basis K i) : ℚ) • d i
  have hex : ∀ x : 𝓞 K, Algebra.trace ℚ K (a₀ * x) = f x := by
    let g1 : 𝓞 K →ₗ[ℤ] ℚ := (Algebra.linearMap ℤ ℚ).comp f
    let g2 : 𝓞 K →ₗ[ℤ] ℚ :=
      ((Algebra.trace ℚ K).restrictScalars ℤ).comp
        ((LinearMap.mulLeft ℚ a₀).restrictScalars ℤ |>.comp
          ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ))
    have : g2 = g1 := by
      refine (RingOfIntegers.basis K).ext fun j => ?_
      simp only [g1, g2, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearMap.mulLeft_apply, Algebra.linearMap_apply, a₀]
      rw [Finset.sum_mul, map_sum]
      simp_rw [smul_mul_assoc, map_smul, hdb]
      simp
    intro x
    have := LinearMap.congr_fun this x
    simpa [g1, g2] using this
  refine ⟨a₀, hex, fun a ha => ?_⟩
  exact sub_eq_zero.1 (h0 (a - a₀) fun x => by rw [sub_mul, map_sub, ha, hex, sub_self])

/-- **C.01 (converse).** Conversely an element `a` of the codifferent, i.e. with
`Tr(a x) ∈ ℤ` for all `x ∈ 𝓞_K`, defines a `ℤ`-linear functional on `𝓞_K`. -/
theorem codifferent_functional {K : Type*} [Field K] [NumberField K] (a : K)
    (ha : ∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (a * x) = n) :
    ∃ f : Module.Dual ℤ (𝓞 K), ∀ x : 𝓞 K, Algebra.trace ℚ K (a * x) = f x := by
  choose g hg using ha
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, hg⟩
  · intro x y
    have : ((g (x + y) : ℤ) : ℚ) = ((g x + g y : ℤ) : ℚ) := by
      push_cast; rw [← hg, ← hg, ← hg]; push_cast; rw [mul_add, map_add]
    exact_mod_cast this
  · intro m x
    have : ((g (m • x)) : ℚ) = ((m * g x : ℤ) : ℚ) := by
      push_cast; rw [← hg, ← hg]
      have : a * ((m • x : 𝓞 K) : K) = (m : ℚ) • (a * (x : K)) := by
        rw [Rat.smul_def]; push_cast; ring
      rw [this, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul]
    exact_mod_cast this

/-- **C.01 (the character torus).** Characters of a discrete free `ℤ`-module `M` with basis
`b : Basis ι ℤ M`, with values in `ℝ/ℤ`, are exactly arbitrary families of values on the basis. -/
def characterTorus {ι M : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) :
    (M →+ AddCircle (1 : ℝ)) ≃ (ι → AddCircle (1 : ℝ)) where
  toFun χ i := χ (b i)
  invFun v := (b.constr ℤ v).toAddMonoidHom
  left_inv χ := by
    have : (b.constr ℤ fun i => χ (b i)) = χ.toIntLinearMap := b.ext fun i => by simp
    ext x
    simp [this]
  right_inv v := by funext i; simp

/-! ## C.02 -/

open scoped Classical in
/-- **C.02 (the field-discriminant factor), rank one.** For a fractional ideal `I` of `K`,
viewed as a metrized projective module `M = I · 1` with the trivial archimedean norms (so that
`hdeg M = -log N(I)`), the Euclidean covolume for the trace norm satisfies
`-log covol(M) = hdeg M - ½ log |D_K|`. Mathlib's mixed space uses the unweighted Lebesgue measure
on each complex place; the trace norm counts non-real places twice, which multiplies the
covolume by `2^{r₂}`. -/
theorem covol_degree {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    -Real.log (2 ^ InfinitePlace.nrComplexPlaces K *
      ZLattice.covolume (mixedEmbedding.idealLattice K I)) =
      -Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
        1 / 2 * Real.log |(discr K : ℝ)| := by
  rw [mixedEmbedding.covolume_idealLattice]
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    have h1 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 K)⁰ K)
    have h2 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact I.ne_zero
    exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h2)
  have hD : (0 : ℝ) < |(discr K : ℝ)| := by
    have := discr_ne_zero K
    positivity
  have : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
      (↑(FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
        2⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * √|(discr K : ℝ)| := by
    rw [inv_pow]; field_simp
  rw [this, Real.log_mul hN.ne' (Real.sqrt_pos.2 hD).ne', Real.log_sqrt hD.le]
  ring

/-! ## C.04 (torsion orders) -/

/-- The index of the image of an integer matrix with nonzero determinant is `|det A|`. -/
theorem card_quotient_range_mulVecLin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    Nat.card ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    by_contra hne
    exact h ((Matrix.exists_mulVec_eq_zero_iff).1 ⟨v, hne, hv⟩)
  let e := LinearEquiv.ofInjective A.mulVecLin hinj
  have := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e
  rw [← this]
  have : (LinearMap.range A.mulVecLin).subtype ∘ₗ (e : (n → ℤ) →+ _).toIntLinearMap =
      A.mulVecLin := by
    ext v; rfl
  rw [this, ← LinearMap.det_toLin' A]
  rfl

/-- **C.04 (torsion orders are equal).** Let the inclusion of a full-rank sublattice `B₀ ⊆ B₁`
be given, in bases, by the integer matrix `A` (so `det A ≠ 0`). In the dual bases the dual map
`B₁^† → B₀^†` has matrix `Aᵀ`, and
`#coker(B₁^† → B₀^†) = #(B₁/B₀) = |det A|`; in particular the torsion `T^D` of `H¹(X, L^⋆)` and
the torsion `T = B₁/B₀` of `H¹(X, L)` have the same order. -/
theorem uct_torsion_card {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (h : A.det ≠ 0) :
    Nat.card ((n → ℤ) ⧸ LinearMap.range A.transpose.mulVecLin) =
        Nat.card ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) ∧
      Nat.card ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have ht : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  rw [card_quotient_range_mulVecLin _ ht, card_quotient_range_mulVecLin _ h,
    Matrix.det_transpose]
  exact ⟨rfl, rfl⟩

/-! ## Frey.05 (lattice enlargement) -/

/-- **Frey.05 (boundary lattice, index).** For positive integers `a, b`, the image of `ℤ³` under
the integral inverse residue matrix `T_{a,b}` has index `abc` (`c = a + b`); equivalently the
lattice enlargement `Σ/ℤ³ = B_{a,b} ℤ³ / ℤ³` has order `abc`. Together with the Smith form
`diag(1, 1, abc)` (Frey.04), the quotient is cyclic of order `abc`. -/
theorem frey_boundary_index {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.card ((Fin 3 → ℤ) ⧸ LinearMap.range (freyT a b).mulVecLin) : ℤ) = a * b * (a + b) := by
  have hdet := freyT_det a b
  have hpos : 0 < a * b * (a + b) := by positivity
  have hne : (freyT a b).det ≠ 0 := by rw [hdet]; omega
  rw [card_quotient_range_mulVecLin _ hne, hdet, Int.natAbs_neg]
  have : 0 < a * b * (a + b) := by positivity
  omega

/-! ## S.02 (the codifferent denominator) -/

/-- **S.02 (one may take `b_K = |D_K|`).** Multiplication by the discriminant clears the
denominators of the codifferent: if `Tr(a x) ∈ ℤ` for all `x ∈ 𝓞_K`, then `D_K a ∈ 𝓞_K`
(and hence also `|D_K| a ∈ 𝓞_K`), i.e. `D_K 𝔡_K^{-1} ⊆ 𝓞_K`. -/
theorem discr_mul_codifferent {K : Type*} [Field K] [NumberField K] (a : K)
    (ha : ∀ x : 𝓞 K, ∃ n : ℤ, Algebra.trace ℚ K (a * x) = n) :
    (∃ y : 𝓞 K, (y : K) = (discr K : K) * a) ∧
      ∃ y : 𝓞 K, (y : K) = ((discr K).natAbs : K) * a := by
  set D := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
  have h1 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := @one_ne_zero (FractionalIdeal (𝓞 K)⁰ K) _ _ _
  have haD : a ∈ D := by
    rw [FractionalIdeal.mem_dual h1]
    intro b hb
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
    obtain ⟨n, hn⟩ := ha x
    exact ⟨n, by simpa [Algebra.traceForm_apply] using hn.symm⟩
  have hdD : (discr K : K) ∈ D⁻¹ := by
    rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), FractionalIdeal.mem_coeIdeal]
    exact ⟨_, discr_mem_differentIdeal K (𝓞 K), by simp⟩
  have hmem : (discr K : K) * a ∈ D⁻¹ * D := FractionalIdeal.mul_mem_mul hdD haD
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ h1)] at hmem
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  have hy' : (y : K) = (discr K : K) * a := hy
  refine ⟨⟨y, hy⟩, ?_⟩
  have hc : ((discr K).natAbs : K) = ((|discr K| : ℤ) : K) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rcases abs_choice (discr K) with h | h
  · exact ⟨y, by rw [hc, h, hy']⟩
  · refine ⟨-y, ?_⟩
    rw [hc, h]
    push_cast
    rw [neg_mul, neg_inj]
    exact hy'

end ArithCoh
