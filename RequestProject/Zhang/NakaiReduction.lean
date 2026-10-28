import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Zhang (1992), proof of `1.5 ⇒ 1.3`: vanishing of `H¹`

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §1, proof of Theorems `1.5 ⇒ 1.3`, second claim: for `n ≫ 0`,
`H = H¹(X, L^{⊗ n} ⊗ M)` is a finite type `ℤ`-module on which
multiplication by every prime `p` is surjective (from the exact sequence
`0 → L^n ⊗ M → L^n ⊗ M → L^n ⊗ M|_{X_p} → 0` and vanishing of `H¹` on the
fibres), hence `p` is invertible on `H` for each `p` and `H = 0`.

We prove this algebraic step: a finitely generated `ℤ`-module on which
every prime acts surjectively is zero (`subsingleton_of_prime_smul_surjective`).
The geometric input (the exact sequence and fibrewise vanishing) is not
formalized.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Zhang

variable {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]

/-- **Zhang, proof of `1.5 ⇒ 1.3`.** A finitely generated `ℤ`-module on
which multiplication by every prime is surjective is zero. -/
theorem subsingleton_of_prime_smul_surjective
    (h : ∀ p : ℤ, Prime p → ∀ x : H, ∃ y : H, p • y = x) : Subsingleton H := by
  set A := Module.annihilator ℤ H with hA
  by_cases htop : A = ⊤
  · refine ⟨fun x y => ?_⟩
    have h1 : (1 : ℤ) ∈ A := htop ▸ Submodule.mem_top
    rw [hA, Module.mem_annihilator] at h1
    calc x = (1 : ℤ) • x := (one_smul ℤ x).symm
      _ = 0 := h1 x
      _ = (1 : ℤ) • y := (h1 y).symm
      _ = y := one_smul ℤ y
  · exfalso
    obtain ⟨M, hMmax, hAM⟩ := Ideal.exists_le_maximal A htop
    set p := Submodule.IsPrincipal.generator M with hp
    have hMp : M = Ideal.span {p} := (Ideal.span_singleton_generator M).symm
    have hp0 : p ≠ 0 := by
      intro h0
      have hbot : M = ⊥ := by rw [hMp, h0, Ideal.span_singleton_eq_bot]
      -- `⊥ < (2) < ⊤`, so `⊥` is not maximal in `ℤ`
      have h2 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
        rw [Ne, Ideal.span_singleton_eq_top]; decide
      have := hMmax.eq_of_le h2 (by rw [hbot]; exact bot_le)
      rw [hbot, eq_comm, Ideal.span_singleton_eq_bot] at this
      exact absurd this (by norm_num)
    have hprime : Prime p :=
      (Ideal.span_singleton_prime hp0).mp (hMp ▸ hMmax.isPrime)
    -- `H = M • H`
    have hle : (⊤ : Submodule ℤ H) ≤ M • ⊤ := by
      intro x _
      obtain ⟨y, rfl⟩ := h p hprime x
      exact Submodule.smul_mem_smul
        (show p ∈ M by rw [hMp]; exact Ideal.mem_span_singleton_self p)
        Submodule.mem_top
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      M ⊤ (Module.Finite.fg_top) hle
    have hrA : r ∈ A := by
      rw [hA, Module.mem_annihilator]
      exact fun x => hr x Submodule.mem_top
    have h1 : (1 : ℤ) ∈ M := by
      have := M.sub_mem (hAM hrA) hr1
      simpa using this
    exact hMmax.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

end ArithCoh.Zhang
