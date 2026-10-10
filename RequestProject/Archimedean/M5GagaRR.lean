module

public import Mathlib.Data.Int.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic

/-!
# Riemann–Roch for curves from Serre duality (M5 GAGA-RR)

This module proves the dimension identity needed for GAGA surjectivity:
for a smooth projective curve,
  **h⁰(X, L) − h¹(X, L) = deg(L) − g + 1** (Riemann–Roch).

## Route

Serre duality in dimension form, `h¹(L) = h⁰(K ⊗ L⁻¹)`, plus the standard
degree computation. The proof is factored as follows:

1. **Numerical core** (`riemannRoch_of_step`, proved): a ℤ-indexed Euler
   characteristic with unit steps (`χ(d+1) = χ(d) + 1`) and known base value
   (`χ(0) = 1 − g`) satisfies `χ(d) = d + 1 − g`. The argument: `δ(d) = χ(d) − d`
   is step-invariant, hence constant.
2. **Serre duality input** (`CurveRRData.serreDim`, named hypothesis): the
   dimension identity `h¹(L) = h⁰(dual L)`. The linear-algebra bridge from a
   *perfect pairing* to this dimension identity is proved
   (`finrank_eq_of_perfect_pairing`): a pairing nondegenerate on both sides
   between finite-dimensional spaces forces equal dimensions. The M5 Hodge
   pairing (`M5HodgeMetric`) is the H⁰-side metric input; the full analytic
   Serre pairing (harmonic H¹ representatives wedged against holomorphic
   sections of the dual bundle, cf. `complexFibreHolomorphicSheafH1HarmonicEquiv`)
   and its perfectness remain the named open analytic input.
3. **Degree data** (named hypotheses): `deg(dual L) = deg(K) − deg(L)`,
   `deg(K) = 2g − 2`, the skyscraper step `χ(L(P)) = χ(L) + 1`, and the fact
   that `χ` factors through the degree.

## What is proved vs. assumed

Proved here: `CurveRRData.riemannRoch` (the identity itself),
`CurveRRData.serreVanishing` (H¹ vanishes above the canonical degree),
`CurveRRData.h0_canonical_eq_genus` (h⁰(K) = g),
`CurveRRData.chi_dual_neg` (χ(dual L) = −χ(L)),
`finrank_eq_of_perfect_pairing`.

Named hypotheses (genuine geometric content, never `sorry`): the fields of
`CurveRRData` — Serre duality dimensions, the degree axioms, the twist step,
χ factoring through degree, and the normalizations. The complex-fibre
instantiation (an actual degree function and Serre pairing on the repo's
sheaf cohomology) is future work; `M5GagaOmega.M5GagaDimensionIdentity` records
the resulting dimension identity as the GAGA input.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

universe u

/-- Numerical Riemann–Roch data for a smooth projective curve.

`ι` indexes line bundles (divisor classes). The fields are the numerical data
plus the named geometric hypotheses:
- `serreDim`: Serre duality in dimension form (the open analytic input on the
  complex fibre; its linear-algebra core is `finrank_eq_of_perfect_pairing`);
- `degDual`, `degCanonical`: degree axioms;
- `chiStep`: the skyscraper sequence `0 → L → L(P) → ℂ_P → 0` raises both
  degree and Euler characteristic by 1;
- `chiFactor`: the Euler characteristic depends only on the degree
  (every line bundle is `𝒪(D)` for a divisor `D`);
- `h0vanish`: a bundle of negative degree has no nonzero sections;
- normalizations: `h0(𝒪) = 1`, `h1(𝒪) = g`, `dual(K) = 𝒪`. -/
structure CurveRRData (ι : Type u) where
  h0 : ι → ℕ
  h1 : ι → ℕ
  deg : ι → ℤ
  g : ℕ
  K : ι
  dual : ι → ι
  rep : ℤ → ι
  degRep : ∀ d, deg (rep d) = d
  chiStep : ∀ d : ℤ, (h0 (rep (d + 1)) : ℤ) - (h1 (rep (d + 1)) : ℤ)
    = ((h0 (rep d) : ℤ) - (h1 (rep d) : ℤ)) + 1
  chiFactor : ∀ L : ι, (h0 L : ℤ) - (h1 L : ℤ)
    = ((h0 (rep (deg L)) : ℤ) - (h1 (rep (deg L)) : ℤ))
  h0rep0 : h0 (rep 0) = 1
  h1rep0 : h1 (rep 0) = g
  serreDim : ∀ L : ι, h1 L = h0 (dual L)
  degDual : ∀ L : ι, deg (dual L) = deg K - deg L
  degCanonical : deg K = 2 * (g : ℤ) - 2
  dualK : dual K = rep 0
  h0vanish : ∀ L : ι, deg L < 0 → h0 L = 0

/-- Numerical core of Riemann–Roch: a ℤ-indexed Euler characteristic with unit
steps and known base value is determined. -/
theorem riemannRoch_of_step {χ : ℤ → ℤ} {g : ℕ}
    (hstep : ∀ d : ℤ, χ (d + 1) = χ d + 1)
    (hbase : χ 0 = 1 - (g : ℤ)) :
    ∀ d : ℤ, χ d = d + 1 - (g : ℤ) := by
  -- The difference δ(d) = χ(d) − d is step-invariant, hence constant.
  set δ : ℤ → ℤ := fun d => χ d - d with hδ
  have hδstep : ∀ d : ℤ, δ (d + 1) = δ d := by
    intro d
    have h := hstep d
    simp only [hδ]
    linarith
  have hδ0 : δ 0 = 1 - (g : ℤ) := by
    have h := hbase
    simp only [hδ] at h ⊢
    linarith
  have hpos : ∀ n : ℕ, δ (n : ℤ) = δ 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [e, hδstep, ih]
  have hneg : ∀ n : ℕ, δ (-(n : ℤ)) = δ 0 := by
    intro n
    induction n with
    | zero => simp [hδ]
    | succ k ih =>
      have e : (-(k : ℤ)) = (-(((k + 1 : ℕ) : ℤ))) + 1 := by push_cast; ring
      have h2 := hδstep (-(((k + 1 : ℕ) : ℤ)))
      rw [e] at ih
      rw [h2] at ih
      exact ih
  intro d
  have hδd : δ d = δ 0 := by
    by_cases hd : 0 ≤ d
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      exact hpos n
    · push_neg at hd
      have hd' : 0 ≤ -d := by linarith
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd'
      have e : d = -((n : ℤ)) := by linarith
      rw [e]
      exact hneg n
  simp only [hδ] at hδd ⊢
  linarith [hδ0, hδd]

/-- The Euler characteristic at each degree representative. -/
theorem CurveRRData.chiRep {ι : Type u} (D : CurveRRData ι) (d : ℤ) :
    (D.h0 (D.rep d) : ℤ) - (D.h1 (D.rep d) : ℤ) = d + 1 - (D.g : ℤ) := by
  have hbase : (D.h0 (D.rep 0) : ℤ) - (D.h1 (D.rep 0) : ℤ) = 1 - (D.g : ℤ) := by
    rw [D.h0rep0, D.h1rep0]
    simp
  exact riemannRoch_of_step (χ := fun d => (D.h0 (D.rep d) : ℤ) - (D.h1 (D.rep d) : ℤ))
    (fun d => D.chiStep d) hbase d

/-- Riemann–Roch for curves: h⁰(X, L) − h¹(X, L) = deg(L) − g + 1. -/
theorem CurveRRData.riemannRoch {ι : Type u} (D : CurveRRData ι) (L : ι) :
    (D.h0 L : ℤ) - (D.h1 L : ℤ) = D.deg L + 1 - (D.g : ℤ) := by
  rw [D.chiFactor L]
  exact D.chiRep (D.deg L)

/-- Serre duality implies vanishing of H¹ above the canonical degree. -/
theorem CurveRRData.serreVanishing {ι : Type u} (D : CurveRRData ι) (L : ι)
    (h : D.deg D.K < D.deg L) : D.h1 L = 0 := by
  rw [D.serreDim L]
  refine D.h0vanish _ ?_
  rw [D.degDual L]
  linarith [h]

/-- The Euler characteristic is negated by Serre duality. -/
theorem CurveRRData.chi_dual_neg {ι : Type u} (D : CurveRRData ι) (L : ι) :
    (D.h0 (D.dual L) : ℤ) - (D.h1 (D.dual L) : ℤ)
      = -(((D.h0 L : ℤ) - (D.h1 L : ℤ))) := by
  rw [D.riemannRoch (D.dual L), D.riemannRoch L, D.degDual L, D.degCanonical]
  ring

/-- The genus is h⁰ of the canonical bundle. -/
theorem CurveRRData.h0_canonical_eq_genus {ι : Type u} (D : CurveRRData ι) :
    D.h0 D.K = D.g := by
  have hrr := D.riemannRoch D.K
  have h1K : D.h1 D.K = 1 := by
    rw [D.serreDim D.K, D.dualK, D.h0rep0]
  rw [D.degCanonical, h1K, Nat.cast_one] at hrr
  have hcast : (D.h0 D.K : ℤ) = (D.g : ℤ) := by linarith [hrr]
  exact_mod_cast hcast

/-- Linear-algebra core of Serre duality: a bilinear pairing nondegenerate on
both sides between finite-dimensional complex vector spaces forces equal
dimensions. Applied to the Serre pairing
`H¹(X_σ, L) × H⁰(X_σ, K ⊗ L⁻¹) → ℂ`, this yields the dimension identity
`serreDim` needed above. -/
theorem finrank_eq_of_perfect_pairing
    {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (B : W →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hleft : ∀ w : W, (∀ v : V, B w v = 0) → w = 0)
    (hright : ∀ v : V, (∀ w : W, B w v = 0) → v = 0) :
    Module.finrank ℂ W = Module.finrank ℂ V := by
  have h1 : Module.finrank ℂ W ≤ Module.finrank ℂ V := by
    have hinj : Function.Injective B := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      have hw0 : w = 0 := hleft w (fun v => by
        have hvw := LinearMap.congr_fun hw v
        simpa using hvw)
      rw [hw0]
      exact Submodule.zero_mem _
    calc Module.finrank ℂ W ≤ Module.finrank ℂ (Module.Dual ℂ V) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℂ V := Subspace.dual_finrank_eq
  have h2 : Module.finrank ℂ V ≤ Module.finrank ℂ W := by
    have hinj : Function.Injective (LinearMap.flip B) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv0 : v = 0 := hright v (fun w => by
        have hvw := LinearMap.congr_fun hv w
        simpa using hvw)
      rw [hv0]
      exact Submodule.zero_mem _
  -- Note: flip B v w = B w v by LinearMap.flip_apply (simp).
    calc Module.finrank ℂ V ≤ Module.finrank ℂ (Module.Dual ℂ W) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℂ W := Subspace.dual_finrank_eq
  exact le_antisymm h1 h2

end ArithCoh.Archimedean
