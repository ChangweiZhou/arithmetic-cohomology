import RequestProject.Mumford.UniversalWeierstrass.Deligne
import RequestProject.Infrastructure.AdjoinRootQuot
import Mathlib.RingTheory.Polynomial.Ideal
import RequestProject.Mumford.UniversalWeierstrass.Omega

/-!
# The ideals of the chart divisors, and their Cartier property (I2)

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §12 and the committed receipt.

M3 (`Deligne.lean`) proved only the inclusions `y − c ∈ J` and `z^{m+1} ∈ J`. This file proves
the equalities of ideals. Both ideals are principal on a non-zero-divisor, so both divisors are
effective Cartier divisors.

* `chartDivisor_J`: in general, `J = (ker ρ) · O(chart)`.
* `yLevelDivisor_J`: `J = (y − c)`; `yLevelDivisor_cartier`: `y − c` is a non-zero-divisor.
* `zPowDivisor_J`: `J = (z^{m+1})`; `zPowDivisor_cartier`: `z^{m+1}` is a non-zero-divisor.
-/

noncomputable section

open Polynomial ArithCoh.Infrastructure TensorProduct

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k]

section General

variable (p : k[X][X]) {A : Type*} [CommRing A] [Algebra k A] (ρ : k[X] →ₐ[k] A)

/-- **The ideal of a chart divisor** is the extension of `ker ρ`. -/
theorem chartDivisor_J (hp : p.Monic) (hρ : Function.Surjective ρ) {e : ℕ}
    (bA : Module.Basis (Fin e) k A) :
    (chartDivisor p ρ hp hρ bA).J = (RingHom.ker ρ.toRingHom).map (AdjoinRoot.of p) := by
  ext x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  change chartRestrict p ρ (AdjoinRoot.mk p g) = 0 ↔ _
  rw [chartRestrict_mk, AdjoinRoot.mk_eq_zero,
    mk_mem_map_ker_iff p ρ.toRingHom hρ]

end General

variable [Nontrivial k] (W : WeierstrassCurve k)

/-- **`J = (y − c)`** for the multisection `V(y − c)`. -/
theorem yLevelDivisor_J (c : k) :
    (yLevelDivisor W c).J = Ideal.span {AdjoinRoot.of (zPoly W) (X - C c)} := by
  rw [yLevelDivisor, chartDivisor_J]
  have : RingHom.ker (Polynomial.aeval (R := k) c).toRingHom = Ideal.span {X - C c} := by
    rw [← Polynomial.ker_evalRingHom]
    congr 1
  rw [this, Ideal.map_span, Set.image_singleton]

/-- **`V(y − c)` is an effective Cartier divisor**: its equation is a non-zero-divisor. -/
theorem yLevelDivisor_cartier (c : k) :
    AdjoinRoot.of (zPoly W) (X - C c) ∈ nonZeroDivisors (ZRing W) :=
  of_mem_nonZeroDivisors _ (zPoly_monic W)
    (Polynomial.mem_nonzeroDivisors_of_coeff_mem 1 (by
      rw [coeff_sub, coeff_X_one, coeff_C, if_neg one_ne_zero, sub_zero]
      exact one_mem _))

/-- **`J = (z^{m+1})`** for the divisor `3(m+1)·O`. -/
theorem zPowDivisor_J (m : ℕ) :
    (zPowDivisor W m).J = Ideal.span {AdjoinRoot.of (yPoly W) (X ^ (m + 1))} := by
  rw [zPowDivisor, chartDivisor_J]
  have : RingHom.ker (Polynomial.aeval (R := k)
      (AdjoinRoot.root (X ^ (m + 1) : k[X]))).toRingHom = Ideal.span {X ^ (m + 1)} := by
    have h : (Polynomial.aeval (R := k) (AdjoinRoot.root (X ^ (m + 1) : k[X]))).toRingHom =
        AdjoinRoot.mk (X ^ (m + 1)) := by
      ext g
      · simp
      · simp
    rw [h, AdjoinRoot.mk, Ideal.mk_ker]
  rw [this, Ideal.map_span, Set.image_singleton]

/-- **`3(m+1)·O = V(z^{m+1})` is an effective Cartier divisor.** -/
theorem zPowDivisor_cartier (m : ℕ) :
    AdjoinRoot.of (yPoly W) (X ^ (m + 1)) ∈ nonZeroDivisors (YRing W) :=
  of_mem_nonZeroDivisors _ (yPoly_monic W)
    (Polynomial.mem_nonzeroDivisors_of_coeff_mem (m + 1) (by
      rw [coeff_X_pow_self]; exact one_mem _))

/-! ### `⟨ω, ω⟩ ≅ 𝒪` -/

section Empty

variable {R : Type*} [CommRing R] [Algebra k R]

instance : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl

/-- The empty divisor `D = ∅` (`J = (1)`), of degree `0`. -/
def emptyDivisor : FiniteDivisor (k := k) R where
  J := ⊤
  d := 0
  basis := Module.Basis.empty _

/-- On the empty divisor the canonical element does not depend on the section:
`N_∅(m) = N_∅(m')`. -/
theorem pairingOf_empty {M : Type*} [AddCommGroup M] [Module R M] (m m' : M) :
    pairingOf (emptyDivisor (k := k) (R := R)) m = pairingOf (emptyDivisor (k := k) (R := R)) m' := by
  refine LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_
  simp only [pairingOf, normOf_apply]
  congr 1
  funext i
  exact i.elim0

/-- `⟨𝒪(∅), M⟩` is free of rank one on `N_∅(m)`, for any `m`. -/
theorem pairing_empty_generator {M : Type*} [AddCommGroup M] [Module R M] (m : M)
    (f : pairing (emptyDivisor (k := k) (R := R)) M) :
    ∃! c : k, f = c • pairingOf (emptyDivisor (k := k) (R := R)) m := by
  refine normOf_generator (emptyDivisor (k := k) (R := R)).basis _ ?_ f
  haveI hs : Subsingleton (R ⧸ (emptyDivisor (k := k) (R := R)).J) :=
    (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
  haveI : Subsingleton ((R ⧸ (emptyDivisor (k := k) (R := R)).J) ⊗[R] M) := by
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ z : (R ⧸ (emptyDivisor (k := k) (R := R)).J) ⊗[R] M, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 x, h0 y]
  constructor
  · intro a b _; exact Subsingleton.elim a b
  · intro y; exact ⟨0, Subsingleton.elim _ _⟩

end Empty

/-- **`⟨ω, ω⟩ ≅ 𝒪` canonically.** `ω` has the nowhere-vanishing global section
`η = (−ηZ, ηY)` (`omega_trivialization`), so `ω = 𝒪(div η)` with `div η = ∅`. In the norm
convention, `⟨ω, ω⟩ = ⟨𝒪(∅), ω⟩ = N_{∅/S}(ω|_∅)`, which is free of rank one on `N_∅(η)`. This
generator does not depend on the choice of the global generator, or of any section, because the
norm of the empty divisor is trivial (`deg ω = 0`). -/
theorem omega_omega_trivial :
    (∀ f : pairing (emptyDivisor (k := k) (R := ZRing W)) (cotangentDetLine (PZ W)),
      ∃! c : k, f = c • pairingOf (emptyDivisor (k := k) (R := ZRing W)) (ηZ W)) ∧
    (∀ η' : cotangentDetLine (PZ W),
      pairingOf (emptyDivisor (k := k) (R := ZRing W)) η' =
        pairingOf (emptyDivisor (k := k) (R := ZRing W)) (ηZ W)) :=
  ⟨fun f => pairing_empty_generator (ηZ W) f, fun η' => pairingOf_empty η' (ηZ W)⟩

end ArithCoh.UniversalWeierstrass
