import FaltingsModuliMinimal
import FaltingsArakelovPrincipal
import RequestProject.Deligne.FRR.E08Formal

/-! # E08: Faltings' Theorem 7(a), `⟨ω, ω⟩ = 0` in genus one

Faltings 1984, Theorem 7(a), p.419. Instantiation of the Deligne session's
`ArithCoh.Deligne.FRR.frrE08_formal_self_pair_zero` (`RequestProject/Deligne/FRR/E08Formal.lean`,
mumford-branch `3a47041c4`) on the moduli surface `X`, with
`K_X = frrCanonicalOmegaRel X.C X.regular X.dim` and the pairing `faltingsModuliPairing N X`.

Discharged here (hypotheses of `frrE08_formal_self_pair_zero`):
* `hmin` is `FaltingsModuliMinimal N X`;
* `hgen` is `FaltingsModuliHasGenus N X 1`, `hfr` is d1 `fibre_right` (`ArakelovPairingSpec.actual`);
* `hpos`, `hFvert`, `hcover`: A01 (`actualRRFibreDivisor`, `actualRRFibreDivisor_mult_pos`,
  `actualRRFibreDivisor_mem_support_iff`), with `F v = supp F_v`, `a v = toNat ∘ F_v`;
* `hA01`, `(F_v, K) = (2g − 2)·log q_v = 0`: from `𝔭^h = (π)`, `div π = h·F_𝔭`
  (`actualRRFiniteOrdDivisor_classPower`), `div̂ π = div π + Σ_w c_w(π) F_w`
  (`arakelovPrincipal_eq_sum`), `(K, F_w) = 0` at genus one, and **M5b for the constant
  functions** `π ∈ O_K` (`FaltingsTheorem7aConstantPrincipal`, named hypothesis);
* `hK`, `ht` (the decomposition `K = div̂ f + V + Σ_w c_w F_w`, `V` vertical): from the named
  hypothesis **A02** `FaltingsTheorem7aCanonicalPrincipal` (a rational `f` whose horizontal
  divisor is that of `K`), with `V = (K − div̂ f)_fin` and `c = (K − div̂ f)_∞`;
* `hP` (`(K, div̂ f) = 0`, M5b at that `f`) is part of the same named hypothesis.

`faltingsTheorem7a_of_balance`: both named hypotheses follow from A02 (horizontal part only) and
M5b in its FRR form `ArakelovPrincipalHorizontalBalance` (for every `f`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.RR
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Noether

/-- Every formal Arakelov divisor is `Σ_{p ∈ supp D_f} D_f(p)·p + Σ_w D_∞(w)·F_w`. -/
theorem faltingsTheorem7a_formal_expand {Pr IP : Type} [Fintype IP] [DecidableEq IP]
    (D : FormalArakelovDivisor Pr IP) :
    D = ∑ p ∈ D.1.support, D.1 p • finitePrime Pr IP p +
      ∑ w : IP, infiniteFibre Pr IP w (D.2 w) := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, finitePrime, includeFinite,
      infiniteFibre, includeInfinite, Finset.sum_const_zero, add_zero]
    conv_lhs => rw [← Finsupp.sum_single D.1]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · funext z
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, finitePrime, includeFinite,
      infiniteFibre, includeInfinite, smul_zero, Finset.sum_const_zero, zero_add,
      Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **M5b for constants** (named hypothesis): `(K_X, div̂ x) = 0` for every `x ∈ O_K \ 0`.
(A special case of M5b, `arakelovPrincipal_actualIntersection_eq_zero`, which is conditional on
`ArakelovPrincipalHorizontalBalance`.) -/
def FaltingsTheorem7aConstantPrincipal : Prop :=
  ∀ (x : 𝓞 K) (hx : x ≠ 0),
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X)
        (actualRRConstUnit X.C₀ x hx)) = 0

/-- **A02 + M5b at `f`** (named hypothesis): a rational function `f` whose divisor agrees with
`K_X` at every horizontal prime (`ω_{X_K} ≅ O_{X_K}` in genus one), and `(K_X, div̂ f) = 0`. -/
def FaltingsTheorem7aCanonicalPrincipal : Prop :=
  ∃ f : X.C₀.X.functionFieldˣ,
    (∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      (frrCanonicalOmegaRel X.C X.regular X.dim).1 p = actualRRFiniteOrdDivisor X.C₀ X.regular f p) ∧
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) = 0

/-- d1 `fibre_right` for `faltingsModuliPairing`. -/
theorem faltingsTheorem7a_fibre_right (D : RR.Divisor X.C₀) (w : InfinitePlace K) (t : ℝ) :
    (faltingsModuliPairing N X).pair D (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w t) =
      t * (faltingsModuliPairing N X).pair D
        (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) := by
  have h := ArakelovPairingSpec.actual_fibre_right X.C₀ X.regular X.dim X.smooth (N.P K X)
    (N.A K X) X.connected D w
  change (actualRRIntersection X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected).pair _ _ = t * (actualRRIntersection X.C₀ X.regular X.dim X.smooth (N.P K X)
      (N.A K X) X.connected).pair _ _
  rw [h, h]; ring

/-- At genus one, `(K_X, Σ_w c_w F_w) = 0`. -/
theorem faltingsTheorem7a_pair_infinite_zero (hgen : FaltingsModuliHasGenus N X 1)
    (c : InfinitePlace K → ℝ) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (∑ w : InfinitePlace K, infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (c w)) = 0 :=
  ArithCoh.Deligne.FRR.frrE08_pair_infiniteFibre_zero (faltingsModuliPairing N X) _
    (fun w => (w.mult : ℝ)) (faltingsTheorem7a_fibre_right N X _) hgen c

/-- **A01: `(F_𝔭, K_X) = 0`** at genus one, given M5b for constants. -/
theorem faltingsTheorem7a_fibre_pair_zero (hgen : FaltingsModuliHasGenus N X 1)
    (hconst : FaltingsTheorem7aConstantPrincipal N X) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (faltingsModuliPairing N X).pair (actualRRFibreDivisor X.C₀ X.regular 𝔭)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 := by
  obtain ⟨h, π, hh, hπ⟩ := actualRRFibre_exists_classPower 𝔭
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hπ
    exact pow_ne_zero h 𝔭.ne_bot hπ.symm
  have h0 := hconst π hπ0
  rw [arakelovPrincipal_eq_sum, actualRRFiniteOrdDivisor_classPower X.C₀ X.regular 𝔭 h π hπ hπ0,
    (faltingsModuliPairing N X).add_right, faltingsTheorem7a_pair_infinite_zero N X hgen,
    add_zero] at h0
  have hF : includeFinite (RR.Prime X.C₀) (InfinitePlace K)
      ((h : ℤ) • (actualRRFibreDivisor X.C₀ X.regular 𝔭).1) =
        (h : ℤ) • actualRRFibreDivisor X.C₀ X.regular 𝔭 := by
    apply Prod.ext
    · rfl
    · simp only [includeFinite, Prod.smul_snd, actualRRFibreDivisor_infinite, smul_zero]
  rw [hF] at h0
  have hlin : (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      ((h : ℤ) • actualRRFibreDivisor X.C₀ X.regular 𝔭) =
        (h : ℝ) * (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
          (actualRRFibreDivisor X.C₀ X.regular 𝔭) := by
    have := ArithCoh.Deligne.FRR.frrE08_pair_sum_left (faltingsModuliPairing N X)
      ({()} : Finset Unit) (fun _ => (h : ℤ)) (fun _ => actualRRFibreDivisor X.C₀ X.regular 𝔭)
      (frrCanonicalOmegaRel X.C X.regular X.dim)
    simp only [Finset.sum_singleton] at this
    rw [(faltingsModuliPairing N X).symm, this, (faltingsModuliPairing N X).symm]
    push_cast; ring
  rw [hlin] at h0
  rw [(faltingsModuliPairing N X).symm]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  exact (mul_eq_zero.mp h0).resolve_left hh'

/-- **E08, Faltings' Theorem 7(a)** (genus one): `⟨K_X, K_X⟩ = 0` for a minimal `X`, given the
named hypotheses A02 + M5b at `f` (`FaltingsTheorem7aCanonicalPrincipal`) and M5b for constants
(`FaltingsTheorem7aConstantPrincipal`). -/
theorem faltingsTheorem7a (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hA02 : FaltingsTheorem7aCanonicalPrincipal N X)
    (hconst : FaltingsTheorem7aConstantPrincipal N X) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 := by
  obtain ⟨f, hhor, hP⟩ := hA02
  set KX := frrCanonicalOmegaRel X.C X.regular X.dim with hKX
  set Pf := arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f with hPf
  set D := KX - Pf with hD
  have hK : KX = Pf + ∑ p ∈ D.1.support, D.1 p • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p +
      ∑ w : InfinitePlace K, infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (D.2 w) := by
    rw [add_assoc, ← faltingsTheorem7a_formal_expand D, hD, add_sub_cancel]
  have ht : ∀ p ∈ D.1.support, (X.C₀.f p.1).asIdeal ≠ ⊥ := by
    intro p hp hbot
    apply Finsupp.mem_support_iff.mp hp
    change KX.1 p - Pf.1 p = 0
    rw [hPf, arakelovPrincipal_fst, hKX, hhor p hbot, sub_self]
  refine ArithCoh.Deligne.FRR.frrE08_formal_self_pair_zero (faltingsModuliPairing N X) KX
    (fun w => (w.mult : ℝ)) (fun p => (X.C₀.f p.1).asIdeal ≠ ⊥)
    (fun 𝔭 : HeightOneSpectrum (𝓞 K) => (actualRRFibreDivisor X.C₀ X.regular 𝔭).1.support)
    (fun 𝔭 p => ((actualRRFibreDivisor X.C₀ X.regular 𝔭).1 p).toNat) (fun _ => 0)
    ?_ ?_ ?_ hmin (faltingsTheorem7a_fibre_right N X KX) hgen ?_ Pf D.1.support D.1 D.2 ht hK hP
  · intro 𝔭 p hp
    have := actualRRFibreDivisor_mult_pos X.C₀ X.regular 𝔭 p
      ((actualRRFibreDivisor_mem_support_iff X.C₀ X.regular 𝔭 p).mp hp)
    dsimp only
    omega
  · intro 𝔭 p hp
    exact actualRRFibreDivisor_vertical X.C₀ X.regular 𝔭 p hp
  · intro p hp
    exact ⟨⟨(X.C₀.f p.1).asIdeal, inferInstance, hp⟩,
      (actualRRFibreDivisor_mem_support_iff X.C₀ X.regular _ p).mpr rfl⟩
  · intro 𝔭
    have hsum : ∑ p ∈ (actualRRFibreDivisor X.C₀ X.regular 𝔭).1.support,
        ((((actualRRFibreDivisor X.C₀ X.regular 𝔭).1 p).toNat : ℕ) : ℤ) •
          finitePrime (RR.Prime X.C₀) (InfinitePlace K) p =
        actualRRFibreDivisor X.C₀ X.regular 𝔭 := by
      conv_rhs => rw [← actualRRFibre_hodgeDivisor_eq X.C₀ X.regular 𝔭]
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, finitePrime, includeFinite,
          Hodge.faltingsHodgeFibreDivisor, Finsupp.smul_single, smul_eq_mul, mul_one]
      · simp only [Prod.snd_sum, Prod.smul_snd, finitePrime, includeFinite,
          Hodge.faltingsHodgeFibreDivisor, smul_zero, Finset.sum_const_zero]
    rw [hsum, faltingsTheorem7a_fibre_pair_zero N X hgen hconst 𝔭]
    norm_num

/-- **Theorem 7(a) from A02 and FRR's M5b Prop**: the horizontal part of `K_X` is that of a
`div f`, and `ArakelovPrincipalHorizontalBalance` holds for every rational function. -/
theorem faltingsTheorem7a_of_balance (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hA02 : ∃ f : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      (frrCanonicalOmegaRel X.C X.regular X.dim).1 p = actualRRFiniteOrdDivisor X.C₀ X.regular f p)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 := by
  have hz : ∀ f : X.C₀.X.functionFieldˣ, (faltingsModuliPairing N X).pair
      (frrCanonicalOmegaRel X.C X.regular X.dim)
      (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) = 0 := fun f =>
    arakelovPrincipal_pair_eq_zero_right
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      f (hM5b f) _
  obtain ⟨f, hf⟩ := hA02
  exact faltingsTheorem7a N X hmin hgen ⟨f, hf, hz f⟩ (fun x hx => hz _)

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_of_balance
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_fibre_pair_zero
#print axioms ArithCoh.Deligne.FRR.frrE08_self_pair_zero
#print axioms ArithCoh.Deligne.FRR.frrE08_formal_self_pair_zero
#print axioms ArithCoh.Deligne.FRR.frrE08_pair_infiniteFibre_zero
