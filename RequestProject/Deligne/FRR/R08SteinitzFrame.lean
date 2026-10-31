import RequestProject.Deligne.FRR.Steinitz
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # R08 (X01 core): a Steinitz frame of a full `O_K`-lattice in `K^r` (worker wF2)

**`frrR08_exists_steinitzFrame`**: a finitely generated `O_K`-submodule `M ⊂ K^r` spanning `K^r`
is `M = F · Π J_i` for nonzero ideals `J_i` and `det F ≠ 0`. From FRR3C's
`exists_equiv_pi_ideals` (`M ≃ Π J_i`): `f_i = a_i⁻¹ e⁻¹(a_i e_i)` for `0 ≠ a_i ∈ J_i`.
-/
noncomputable section
open NumberField Module
open scoped BigOperators Matrix nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K]

/-- **Steinitz frame of a full `O_K`-lattice in `K^r`.** A finitely generated `O_K`-submodule
`M ⊂ K^r` spanning `K^r` is `M = {F a : a ∈ Π J_i}` for nonzero ideals `J_i` and an invertible
`K`-matrix `F` (columns: a `K`-basis adapted to `M ≅ Π J_i`). -/
theorem frrR08_exists_steinitzFrame {r : ℕ} (M : Submodule (𝓞 K) (Fin r → K))
    [Module.Finite (𝓞 K) M] (hspan : Submodule.span K (M : Set (Fin r → K)) = ⊤) :
    ∃ (J : Fin r → Ideal (𝓞 K)) (F : Matrix (Fin r) (Fin r) K), (∀ i, J i ≠ ⊥) ∧ F.det ≠ 0 ∧
      ∀ v, v ∈ M ↔ ∃ x : Fin r → 𝓞 K, (∀ i, x i ∈ J i) ∧
        v = F *ᵥ fun i => algebraMap (𝓞 K) K (x i) := by
  classical
  obtain ⟨ι, hι, J, hJ, ⟨e⟩⟩ := exists_equiv_pi_ideals (R := 𝓞 K) M
  have ha : ∀ i, ∃ a : 𝓞 K, a ∈ J i ∧ a ≠ 0 := fun i =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hJ i)
  choose a haJ ha0 using ha
  have hak : ∀ i, algebraMap (𝓞 K) K (a i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr (ha0 i)
  let f : ι → (Fin r → K) := fun i =>
    (algebraMap (𝓞 K) K (a i))⁻¹ • ((e.symm (Pi.single i ⟨a i, haJ i⟩) : M) : Fin r → K)
  -- each coordinate line
  have hsingle : ∀ i (y : J i), ((e.symm (Pi.single i y) : M) : Fin r → K) =
      algebraMap (𝓞 K) K (y : 𝓞 K) • f i := by
    intro i y
    have h1 : (a i) • e.symm (Pi.single i y) = (y : 𝓞 K) • e.symm (Pi.single i ⟨a i, haJ i⟩) := by
      rw [← map_smul, ← map_smul]
      congr 1
      rw [← Pi.single_smul, ← Pi.single_smul]
      congr 1
      ext; simp [mul_comm]
    have h2 := congrArg (fun m : M => (m : Fin r → K)) h1
    simp only [Submodule.coe_smul, algebra_compatible_smul K (a i),
      algebra_compatible_smul K (y : 𝓞 K)] at h2
    simp only [f, smul_smul]
    rw [mul_comm, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (hak i), one_smul]
  have hsum : ∀ x : (i : ι) → J i, ((e.symm x : M) : Fin r → K) =
      ∑ i, algebraMap (𝓞 K) K (x i : 𝓞 K) • f i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => hsingle i (x i)
  -- linear independence
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰
      (Finset.univ.image c)
    have hd' : ∀ i, ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = (d : 𝓞 K) • c i := fun i =>
      hd (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
    choose y hy using hd'
    let P : 𝓞 K := ∏ j, a j
    have hP : algebraMap (𝓞 K) K P ≠ 0 := by
      simp only [P, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hak j
    have hPJ : ∀ i, P ∈ J i := fun i => by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      simp only [P]; rw [hq]; exact Ideal.mul_mem_right _ _ (haJ i)
    let x : (i : ι) → J i := fun i => ⟨y i * P, Ideal.mul_mem_left _ _ (hPJ i)⟩
    have hx : ((e.symm x : M) : Fin r → K) = 0 := by
      rw [hsum]
      have : ∀ i, algebraMap (𝓞 K) K ((x i : J i) : 𝓞 K) • f i =
          (algebraMap (𝓞 K) K (d : 𝓞 K) * algebraMap (𝓞 K) K P) • (c i • f i) := by
        intro i
        simp only [x, map_mul, hy, Algebra.smul_def]
        ring_nf
      simp only [this, ← Finset.smul_sum, hc, smul_zero]
    have hx0 : x = 0 := by
      have : e.symm x = 0 := Subtype.ext hx
      simpa using this
    intro i
    have hi := congrArg (fun z : (i : ι) → J i => ((z i : J i) : 𝓞 K)) hx0
    simp only [x, Pi.zero_apply, ZeroMemClass.coe_zero] at hi
    have hy0 : y i = 0 := (mul_eq_zero.mp hi).resolve_right (by
      intro h; exact hP (by rw [h, map_zero]))
    have := hy i
    rw [hy0, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (by
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
        (nonZeroDivisors.coe_ne_zero d))
  -- spanning
  have hM : ∀ v, v ∈ M ↔ ∃ x : (i : ι) → J i, v = ∑ i, algebraMap (𝓞 K) K (x i : 𝓞 K) • f i := by
    intro v
    constructor
    · intro hv
      exact ⟨e ⟨v, hv⟩, by rw [← hsum]; simp⟩
    · rintro ⟨x, rfl⟩
      rw [← hsum]; exact (e.symm x).2
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← hspan]
    refine Submodule.span_le.mpr fun v hv => ?_
    obtain ⟨x, rfl⟩ := (hM v).mp hv
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Basis ι K (Fin r → K) := Basis.mk hli hsp
  have hcard : Fintype.card ι = r := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  let eι : Fin r ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let F : Matrix (Fin r) (Fin r) K := Matrix.of fun k i => f (eι i) k
  refine ⟨fun i => J (eι i), F, fun i => hJ _, ?_, ?_⟩
  · have hcol : LinearIndependent K F.col := by
      have : F.col = f ∘ eι := by ext i k; rfl
      rw [this]; exact hli.comp _ eι.injective
    exact ((Matrix.isUnit_iff_isUnit_det F).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero
  · intro v
    have hFv : ∀ y : Fin r → K, F *ᵥ y = ∑ i, y i • f (eι i) := by
      intro y; ext k
      simp [F, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hM v]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => (x (eι i) : 𝓞 K), fun i => (x (eι i)).2, ?_⟩
      rw [hFv]
      exact (Fintype.sum_equiv eι _ _ fun i => rfl).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun j => ⟨x (eι.symm j), by simpa using hx (eι.symm j)⟩, ?_⟩
      rw [hFv]
      exact Fintype.sum_equiv eι _ _ fun i => by simp

end ArithCoh.Deligne.FRR
