module

/- Private source-only exact degree-application cut. Not compiled. -/
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast


/-!
# Genuine Euler-rank identity for a finite-field six-term exact sequence

The existing DRR/SheafLambdaExact machinery gives a six-term
cohomology sequence but only proves a Picard-class determinant
identity. In a vertical component calculation the actual DIMENSION
increment is needed, with H¹ retained.

Here is the elementary rank-nullity part, independent of every
geometric import: for a REAL sequence of six finite-dimensional
k-vector spaces

0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → 0

whose five maps are explicitly assumed exact, with the endpoint maps
respectively injective and surjective, derive

  dim B⁰ − dim B¹ =
    (dim A⁰ − dim A¹) + (dim C⁰ − dim C¹).

There are no assumed rank equalities, Euler equations, or determinant
isomorphisms. Each intermediate equality follows from Mathlib's
rank-nullity applied to the actual five maps. This module can be
instantiated with the EXISTING DRR long exact sheaf cohomology
sequence, without rebuilding it.

Source-only; no Lean/kernel check in this round.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace ArithCoh.Faltings.Calculus

/-- Rank-nullity proof of Euler additivity for an actual SIX-TERM
exact k-linear complex, with no H¹-vanishing assumption. -/
theorem originalFiniteField_sixTerm_eulerRank
    {k A0 B0 C0 A1 B1 C1 : Type*}
    [Field k]
    [AddCommGroup A0] [Module k A0] [FiniteDimensional k A0]
    [AddCommGroup B0] [Module k B0] [FiniteDimensional k B0]
    [AddCommGroup C0] [Module k C0] [FiniteDimensional k C0]
    [AddCommGroup A1] [Module k A1] [FiniteDimensional k A1]
    [AddCommGroup B1] [Module k B1] [FiniteDimensional k B1]
    [AddCommGroup C1] [Module k C1] [FiniteDimensional k C1]
    (f : A0 →ₗ[k] B0)
    (g : B0 →ₗ[k] C0)
    (δ : C0 →ₗ[k] A1)
    (h : A1 →ₗ[k] B1)
    (t : B1 →ₗ[k] C1)
    (hf : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgδ : LinearMap.range g = LinearMap.ker δ)
    (hδh : LinearMap.range δ = LinearMap.ker h)
    (hht : LinearMap.range h = LinearMap.ker t)
    (ht : Function.Surjective t) :
    (Module.finrank k B0 : ℤ) - (Module.finrank k B1 : ℤ) =
      ((Module.finrank k A0 : ℤ) - (Module.finrank k A1 : ℤ)) +
      ((Module.finrank k C0 : ℤ) - (Module.finrank k C1 : ℤ)) := by
  have ker_f : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  have range_t : LinearMap.range t = ⊤ := LinearMap.range_eq_top.mpr ht
  have eq_f := f.finrank_range_add_finrank_ker
  have eq_g := g.finrank_range_add_finrank_ker
  have eq_δ := δ.finrank_range_add_finrank_ker
  have eq_h := h.finrank_range_add_finrank_ker
  have eq_t := t.finrank_range_add_finrank_ker
  rw [ker_f, finrank_bot, add_zero] at eq_f
  rw [← hfg] at eq_g
  rw [← hgδ] at eq_δ
  rw [← hδh] at eq_h
  rw [range_t, finrank_top, ← hht] at eq_t
  have rankNat :
      Module.finrank k B0 + Module.finrank k A1 + Module.finrank k C1 =
        Module.finrank k A0 + Module.finrank k C0 + Module.finrank k B1 := by
    omega
  have rankInt := congrArg (fun n : ℕ => (n : ℤ)) rankNat
  push_cast at rankInt
  omega

end ArithCoh.Faltings.Calculus
