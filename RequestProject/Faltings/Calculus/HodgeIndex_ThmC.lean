module

/-
  HodgeIndex_ThmC.lean — Theorem 4c: (D,D) = −2[K:ℚ]·ĥ(Θ(D)).

  The paper's derivation (p.408–409): Riemann–Roch (Thm 3) gives the degree
  of the determinant bundle at E + nD as 2(D,D)n² + O(n); the hermitian
  identification with 𝒪(−Θ) equates this with −[K:ℚ] times the logarithmic
  height; comparing quadratic coefficients in n against the Néron–Tate
  growth yields the formula. The three growth facts are the named inputs.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Interfaces
public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma1b

namespace FaltingsCalculus

/-- Theorem 4c. -/
public theorem hodge4c {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : ArakelovPairing V} (I : NeronTateInput V P) :
    P.pair I.x I.x = -2 * I.Kdeg * I.nt := by
  have h : ∀ n : ℤ,
      (2 * P.pair I.x I.x + 4 * (I.Kdeg * I.nt)) * (n : ℝ) ^ 2
        + (I.c₁ + I.Kdeg * I.d₁) * (n : ℝ)
        + (I.c₀ + I.Kdeg * I.d₀) = 0 := by
    intro n
    have e1 := I.rrGrowth n
    have e2 := I.bundleId n
    have e3 := I.heightGrowth n
    linear_combination -e1 - (I.Kdeg) * e3 + e2
  have hA := quad_coeff_zero h
  linarith

end FaltingsCalculus
