import RequestProject.Deligne.FRR.CPUKernel
import Mathlib.RingTheory.FiniteType

/-! # M5b-CPU (2): the point ideal is principal after one localization (worker wF3)

Pure commutative algebra. `R → A` of finite type, `j : A → B` with `B` generated over the field `Ω` by
`j(A)` and `j ∘ (R → A) = (Ω → B) ∘ ρ`; `Φ : B →ₐ[Ω] Ω`, `φ₀ = Φ ∘ j`.
* `frrCPU_adjoin_image_eq_top`: `B` is generated over `Ω` by `j(s)` for any generating set `s` of `A/R`.
* `frrCPU_exists_common_denominator`: if every `φ₀ a` is a simple root of some `P^ρ` (`P ∈ R[X]`) and
  `π` generates `ker φ₀` locally (`hloc`), there is one `g` with `Φ g ≠ 0` and
  `g·(j a − φ₀ a) ∈ (j π)` for all `a` in a finite generating set.
* **`frrCPU_ker_away_eq_span`**: for every localization `B_g` of `B` away from such a `g` and every
  `Ψ : B_g → S` with `Ψ(b/1) = 0 ↔ Φ b = 0`, `ker Ψ = (j π / 1)`.
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace ArithCoh.Deligne.FRR

variable {R A B Ω : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Field Ω]
  [Algebra Ω B]

/-- Generators of `A` over `R` push forward to generators of `B` over `Ω`. -/
theorem frrCPU_adjoin_image_eq_top (ρ : R →+* Ω) (j : A →+* B)
    (hj : ∀ r, j (algebraMap R A r) = algebraMap Ω B (ρ r))
    (hrange : Algebra.adjoin Ω (Set.range j) = ⊤) (s : Set A) (hs : Algebra.adjoin R s = ⊤) :
    Algebra.adjoin Ω (j '' s) = ⊤ := by
  rw [eq_top_iff, ← hrange, Algebra.adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap r => rw [hj]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- **One common denominator** for a finite set of generators. -/
theorem frrCPU_exists_common_denominator (ρ : R →+* Ω) (j : A →+* B)
    (hj : ∀ r, j (algebraMap R A r) = algebraMap Ω B (ρ r)) (Φ : B →ₐ[Ω] Ω) (π : A)
    (hloc : ∀ c, Φ (j c) = 0 → ∃ h u, Φ (j h) ≠ 0 ∧ h * c = π * u)
    (hsep : ∀ a : A, ∃ P : R[X], (P.map ρ).eval (Φ (j a)) = 0 ∧
      (derivative (P.map ρ)).eval (Φ (j a)) ≠ 0) (s : Finset A) :
    ∃ g : B, Φ g ≠ 0 ∧ ∀ a ∈ s, ∃ v : B, g * (j a - algebraMap Ω B (Φ (j a))) = j π * v := by
  classical
  have hgen : ∀ a : A, ∃ g v : B, Φ g ≠ 0 ∧ g * (j a - algebraMap Ω B (Φ (j a))) = j π * v :=
    fun a => by
      obtain ⟨P, h0, h1⟩ := hsep a
      exact frrCPU_generator_mem ρ j hj Φ π hloc a P h0 h1
  choose G V hG hGV using hgen
  refine ⟨∏ a ∈ s, G a, ?_, fun a ha => ⟨(∏ b ∈ s.erase a, G b) * V a, ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hG a
  · rw [← Finset.mul_prod_erase s G ha]
    calc G a * (∏ b ∈ s.erase a, G b) * (j a - algebraMap Ω B (Φ (j a)))
        = (∏ b ∈ s.erase a, G b) * (G a * (j a - algebraMap Ω B (Φ (j a)))) := by ring
      _ = j π * ((∏ b ∈ s.erase a, G b) * V a) := by rw [hGV]; ring

/-- **The point ideal on `B_g` is `(j π)`.** -/
theorem frrCPU_ker_away_eq_span (ρ : R →+* Ω) (j : A →+* B)
    (hj : ∀ r, j (algebraMap R A r) = algebraMap Ω B (ρ r))
    (hrange : Algebra.adjoin Ω (Set.range j) = ⊤) (Φ : B →ₐ[Ω] Ω) (π : A) (hπ : Φ (j π) = 0)
    (s : Finset A) (hs : Algebra.adjoin R (s : Set A) = ⊤) (g : B)
    (hg : ∀ a ∈ s, ∃ v : B, g * (j a - algebraMap Ω B (Φ (j a))) = j π * v)
    {Bg S : Type*} [CommRing Bg] [CommRing S] [Algebra B Bg] [IsLocalization.Away g Bg]
    (Ψ : Bg →+* S) (hΨ : ∀ b, Ψ (algebraMap B Bg b) = 0 ↔ Φ b = 0) :
    RingHom.ker Ψ = Ideal.span {algebraMap B Bg (j π)} := by
  rw [frrCPU_ker_localization (Submonoid.powers g) Ψ (RingHom.ker Φ)
      (fun b => (hΨ b).trans RingHom.mem_ker.symm),
    frrCPU_ker_eq_span Φ _ (frrCPU_adjoin_image_eq_top ρ j hj hrange _ hs), Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hg a ha
    obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Bg) g).exists_left_inv
    have e : algebraMap B Bg (j a - algebraMap Ω B (Φ (j a))) =
        algebraMap B Bg (j π) * (w * algebraMap B Bg v) := by
      calc algebraMap B Bg (j a - algebraMap Ω B (Φ (j a)))
          = w * algebraMap B Bg (g * (j a - algebraMap Ω B (Φ (j a)))) := by
            rw [map_mul, ← mul_assoc, hw, one_mul]
        _ = _ := by rw [hv, map_mul]; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, ← Ideal.map_span, ← frrCPU_ker_eq_span Φ _
      (frrCPU_adjoin_image_eq_top ρ j hj hrange _ hs)]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hπ)

end ArithCoh.Deligne.FRR
