module

public import RequestProject.SerreLambda.RegularSequenceTopHom

/-!
# Vanishing below the top degree in the actual Hom complex

The degree-zero vanishing starts from genuine regularity of the first
equation. Positive-degree vanishing must likewise be proved, not inferred
from the already computed top quotient or the projective-dimension bound.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B]

/-- The positive-degree Hom cocycle condition retains both actual cone
components. -/
theorem equationHom_coprod_cycle_iff {n q : ℕ} (f : Fin (n + 1) → B)
    (a : EquationHomTerm B n (q + 1)) (b : EquationHomTerm B n q) :
    equationHomDifferential f (q + 1) (a.coprod b) = 0 ↔
      equationHomDifferential (fun j => f j.castSucc) (q + 1) a = 0 ∧
        equationHomDifferential (fun j => f j.castSucc) q b = f (Fin.last n) • a := by
  rw [equationHomDifferential_succ_succ]
  change ((equationHomDifferential (fun j => f j.castSucc) (q + 1) a).coprod
    (f (Fin.last n) • a - equationHomDifferential (fun j => f j.castSucc) q b) :
      (EquationTerm B n (q + 2) × EquationTerm B n (q + 1)) →ₗ[B] B) = 0 ↔ _
  rw [LinearMap.prod_ext_iff]
  simp only [LinearMap.coprod_inl, LinearMap.coprod_inr, LinearMap.zero_comp,
    sub_eq_zero]
  exact and_congr_right (fun _ => eq_comm)

/-- For a nonempty weakly regular equation family, the actual Hom complex
has no degree-zero cocycles except zero. -/
theorem equationHom_zero_cycle : ∀ {n} (f : Fin n → B),
    RegularEquationFamily n f → 0 < n → ∀ φ : EquationHomTerm B n 0,
      equationHomDifferential f 0 φ = 0 → φ = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf hn
    exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro f hf hn φ hφ
    cases n with
    | zero =>
      let ψ : B →ₗ[B] B := φ
      have hcoord : equationTopCoboundary f ψ = 0 := by
        change equationTopHomEquiv B 1 (equationHomDifferential f 0 φ) = 0
        rw [hφ, map_zero]
      rw [equationTopCoboundary_one] at hcoord
      have hempty : Set.range (fun j : Fin 0 => f j.castSucc) = ∅ := by
        ext x
        simp
      have hscalar : ψ 1 = 0 := by
        have hm := hf.2 (ψ 1) (by
          change ψ 1 * f 0 ∈ Ideal.span (Set.range (fun j : Fin 0 => f j.castSucc))
          rw [mul_comm, hcoord]
          exact Submodule.zero_mem _)
        simpa only [hempty, Ideal.span_empty, Submodule.mem_bot] using hm
      apply LinearMap.ext
      intro x
      change ψ x = 0
      simpa only [smul_eq_mul, mul_one, hscalar, mul_zero] using
        ψ.map_smul (show B from x) (1 : B)
    | succ n =>
      apply ih (fun j => f j.castSucc) hf.1 (Nat.zero_lt_succ n) φ
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun hφ (x, 0)
      change φ (equationDifferential (fun j => f j.castSucc) 0 x +
        f (Fin.last (n + 1)) • (0 : EquationTerm B (n + 1) 0)) = 0 at hx
      simpa only [smul_zero, add_zero] using hx

/-- Every positive-degree Hom cocycle strictly below the number of actual
regular equations is an actual Hom coboundary. At the last inductive degree,
the new equation's genuine regularity on the old quotient is used explicitly. -/
theorem equationHom_exact_below_top : ∀ {n} (f : Fin n → B),
    RegularEquationFamily n f → ∀ q, q + 1 < n →
      ∀ φ : EquationHomTerm B n (q + 1),
        equationHomDifferential f (q + 1) φ = 0 →
        ∃ ψ : EquationHomTerm B n q, equationHomDifferential f q ψ = φ := by
  intro n
  induction n with
  | zero =>
    intro f hf q hq
    exact False.elim (Nat.not_lt_zero _ hq)
  | succ n ih =>
    intro f hf q hq φ hφ
    let g : Fin n → B := fun j => f j.castSucc
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      (Module.dualProdDualEquivDual B (EquationTerm B n (q + 1))
        (EquationTerm B n q)).surjective φ
    obtain ⟨ha, hb⟩ := (equationHom_coprod_cycle_iff f a b).mp hφ
    change equationHomDifferential g (q + 1) a = 0 at ha
    change equationHomDifferential g q b = f (Fin.last n) • a at hb
    have hau : ∃ u : EquationHomTerm B n q, equationHomDifferential g q u = a := by
      by_cases he : q + 1 = n
      · subst n
        have hcoord : equationTopCoboundary g b =
            f (Fin.last (q + 1)) * equationTopHomEquiv B (q + 1) a := by
          change equationTopHomEquiv B (q + 1) (equationHomDifferential g q b) = _
          rw [hb, map_smul]
          rfl
        have hai : equationTopHomEquiv B (q + 1) a ∈ Ideal.span (Set.range g) := by
          apply hf.2
          rw [mul_comm, ← hcoord]
          exact (equationTopCoboundary_mem_iff g _).mp ⟨b, rfl⟩
        obtain ⟨u, hu⟩ := (equationTopCoboundary_mem_iff g _).mpr hai
        exact ⟨u, (equationTopHomEquiv B (q + 1)).injective hu⟩
      · exact ih g hf.1 q (by omega) a ha
    obtain ⟨u, hu⟩ := hau
    have hc : equationHomDifferential g q (b - f (Fin.last n) • u) = 0 := by
      rw [map_sub, map_smul, hb, hu, sub_self]
    cases q with
    | zero =>
      have hb' : b = f (Fin.last n) • u := sub_eq_zero.mp
        (equationHom_zero_cycle g hf.1 (by omega) _ hc)
      refine ⟨u, ?_⟩
      rw [equationHomDifferential_succ_zero]
      change (equationHomDifferential g 0 u).coprod (f (Fin.last n) • u) = a.coprod b
      rw [hu, hb']
    | succ q =>
      obtain ⟨v, hv⟩ := ih g hf.1 q (by omega) (b - f (Fin.last n) • u) hc
      refine ⟨u.coprod (-v), ?_⟩
      rw [equationHomDifferential_succ_succ]
      change (equationHomDifferential g (q + 1) u).coprod
        (f (Fin.last n) • u - equationHomDifferential g q (-v)) = a.coprod b
      rw [map_neg, hu, hv]
      congr 1
      abel

end ArithCoh.SerreLambda
