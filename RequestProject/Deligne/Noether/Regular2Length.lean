import RequestProject.Deligne.Noether.Regular2Gr
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Hilbert–Samuel function of a 2-dimensional regular local ring (N13 / semistability)

`length_pow_succ`: `0 → κ^{d+1} → A/𝔪^{d+1} → A/𝔪^d → 0` is exact (the monomial map
`formMap` is injective by `coeff_mem_of_form_mem_pow_succ`), so `ℓ(A/𝔪^{d+1}) = d+1+ℓ(A/𝔪^d)`;
`length_quot_pow`: `ℓ(A/𝔪^n) = n(n+1)/2`.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {A : Type*} [CommRing A]

theorem monomial_mem_pow (x y : A) {d i : ℕ} (hi : i ≤ d) : x ^ i * y ^ (d - i) ∈ Ideal.span {x, y} ^ d := by
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (by simp) : x ∈ Ideal.span {x, y}) i)
    (Ideal.pow_mem_pow (Ideal.subset_span (by simp) : y ∈ Ideal.span {x, y}) (d - i))
  rwa [← pow_add, Nat.add_sub_cancel' hi] at h

/-- The degree-`d` monomial map `κ^{d+1} → A/(x,y)^{d+1}`, `(āᵢ) ↦ [Σ aᵢ xⁱ y^{d-i}]`. -/
noncomputable def formMap (x y : A) (d : ℕ) :
    (Fin (d + 1) → A ⧸ Ideal.span {x, y}) →ₗ[A] A ⧸ Ideal.span {x, y} ^ (d + 1) :=
  ∑ i : Fin (d + 1), (Submodule.liftQ (Ideal.span {x, y})
    ((Ideal.span {x, y} ^ (d + 1)).mkQ ∘ₗ LinearMap.mulRight A (x ^ (i : ℕ) * y ^ (d - i)))
    (by
      intro a ha
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha (monomial_mem_pow x y (Nat.lt_succ_iff.mp i.2)))) ∘ₗ
    LinearMap.proj i

theorem formMap_mk (x y : A) (d : ℕ) (a : Fin (d + 1) → A) :
    formMap x y d (fun i => Submodule.Quotient.mk (a i)) =
      Submodule.Quotient.mk (∑ i : Fin (d + 1), a i * (x ^ (i : ℕ) * y ^ (d - i))) := by
  rw [show (Submodule.Quotient.mk (∑ i : Fin (d + 1), a i * (x ^ (i : ℕ) * y ^ (d - i))) :
      A ⧸ Ideal.span {x, y} ^ (d + 1)) = (Ideal.span {x, y} ^ (d + 1)).mkQ
        (∑ i : Fin (d + 1), a i * (x ^ (i : ℕ) * y ^ (d - i))) from rfl, map_sum]
  simp only [formMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.liftQ_apply, LinearMap.mulRight_apply]
section Regular2

variable [IsDomain A] {x y : A}

/-- Exactness of `0 → κ^{d+1} → A/𝔪^{d+1} → A/𝔪^d → 0`, hence
`ℓ(A/𝔪^{d+1}) = (d+1) + ℓ(A/𝔪^d)`. -/
theorem length_pow_succ
    (hB : ∀ (m : ℕ) (b : A), b * y ^ m ∈ Ideal.span {x} → b ∈ Ideal.span {x}) (hx : x ≠ 0)
    (hI : (Ideal.span {x, y}).IsMaximal) (d : ℕ) :
    Module.length A (A ⧸ Ideal.span {x, y} ^ (d + 1)) =
      (d + 1 : ℕ) + Module.length A (A ⧸ Ideal.span {x, y} ^ d) := by
  set I : Ideal A := Ideal.span {x, y} with hIdef
  have hle : I ^ (d + 1) ≤ I ^ d := Ideal.pow_le_pow_right (Nat.le_succ d)
  let g := Submodule.factor hle
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  have hrep : ∀ v : Fin (d + 1) → A ⧸ I, ∃ a : Fin (d + 1) → A,
      v = fun i => Submodule.Quotient.mk (a i) :=
    fun v => ⟨fun i => (Submodule.Quotient.mk_surjective _ (v i)).choose,
      funext fun i => ((Submodule.Quotient.mk_surjective _ (v i)).choose_spec).symm⟩
  have hsum : ∀ a : Fin (d + 1) → A, (∑ i : Fin (d + 1), a i * (x ^ (i : ℕ) * y ^ (d - i))) =
      ∑ n ∈ Finset.range (d + 1),
        (if h : n < d + 1 then a ⟨n, h⟩ else 0) * x ^ n * y ^ (d - n) := by
    intro a
    rw [← Fin.sum_univ_eq_sum_range (fun n => (if h : n < d + 1 then a ⟨n, h⟩ else 0) *
      x ^ n * y ^ (d - n))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, dif_pos, Fin.eta]; ring
  have hf : Function.Injective (formMap x y d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨a, rfl⟩ := hrep v
    rw [formMap_mk, Submodule.Quotient.mk_eq_zero, hsum] at hv
    have hc := coeff_mem_of_form_mem_pow_succ hB hx d _ hv
    funext i
    have := hc i (Nat.lt_succ_iff.mp i.2)
    simp only [Fin.is_lt, dif_pos, Fin.eta] at this
    exact (Submodule.Quotient.mk_eq_zero _).mpr this
  have hex : Function.Exact (formMap x y d) g := by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk w = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hw
      obtain ⟨b, rfl⟩ := exists_form_of_mem_pow x y d w hw
      refine ⟨fun i => Submodule.Quotient.mk (b i), ?_⟩
      rw [formMap_mk, ← Fin.sum_univ_eq_sum_range (fun n => b n * x ^ n * y ^ (d - n))]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := hrep v
      rw [formMap_mk] at hv
      have hmem := (Submodule.Quotient.eq _).mp hv
      have hs : (∑ i : Fin (d + 1), a i * (x ^ (i : ℕ) * y ^ (d - i))) ∈ I ^ d :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (monomial_mem_pow x y (Nat.lt_succ_iff.mp i.2))
      have := Ideal.sub_mem _ hs (hle hmem)
      simpa using this
  rw [Module.length_eq_add_of_exact (formMap x y d) g hf hg hex, Module.length_pi_of_fintype]
  haveI : IsSimpleModule A (A ⧸ I) := isSimpleModule_iff_isCoatom.mpr hI.out
  simp [Module.length_eq_one]

/-- **Hilbert–Samuel function of a 2-dimensional regular local ring**:
`ℓ(A/𝔪^n) = n(n+1)/2`. -/
theorem length_quot_pow
    (hB : ∀ (m : ℕ) (b : A), b * y ^ m ∈ Ideal.span {x} → b ∈ Ideal.span {x}) (hx : x ≠ 0)
    (hI : (Ideal.span {x, y}).IsMaximal) (n : ℕ) :
    Module.length A (A ⧸ Ideal.span {x, y} ^ n) = ((n * (n + 1) / 2 : ℕ) : ℕ∞) := by
  induction n with
  | zero => simp [Module.length_eq_zero]
  | succ n ih =>
    rw [length_pow_succ hB hx hI n, ih, ← Nat.cast_add]
    congr 1
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
    ring

end Regular2

end ArithCoh.Deligne.Noether
