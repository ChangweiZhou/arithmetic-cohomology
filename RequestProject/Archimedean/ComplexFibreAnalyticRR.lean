module

public import RequestProject.Archimedean.ComplexFibreAnalyticRREffective
public import RequestProject.Archimedean.ComplexFibreArakelovGenusTheta

/-!
# Analytic Riemann–Roch on `X_σ` (theta T9): summary

* `complexFibreAnalyticRiemannRochAt_of_nonneg` (proved, `ComplexFibreAnalyticRREffective`):
  RR for every effective divisor on a compact connected `X_σ`.
* `complexFibreAnalyticRiemannRochAt_of_nonneg_theta`: the same with the theta genus of a
  finite partition atlas (`complexFibreAnalyticGenus_eq_theta_genus`).
* **The isolated step for arbitrary divisors**, `ComplexFibreAnalyticRRDescent`: RR at `D`
  implies RR at `D - p`. Classically this is the jump identity
  `[h⁰(D) - h⁰(D - p)] + [h⁰(K - D + p) - h⁰(K - D)] = 1` at points where `D(p) ≤ 0`, which
  needs meromorphic one-forms with poles (Mittag-Leffler for forms), not built here.
* `complexFibreAnalyticRiemannRoch_of_descent`: the descent step and the effective case give
  RR for every divisor.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance analyticRRPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- **Theta T9 for effective divisors**, with the theta genus of the partition atlas. -/
theorem complexFibreAnalyticRiemannRochAt_of_nonneg_theta
    [ConnectedSpace (ComplexRationalPoint C σ)]
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (D : ComplexFibreAnalyticDivisor C σ) (hD : ∀ q, 0 ≤ D q) :
    (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) =
      complexFibreAnalyticDivisorDeg D -
        ArithCoh.Theta.genus (complexFibrePartitionHolAtlas C σ hSmooth P) + 1 := by
  rw [← complexFibreAnalyticGenus_eq_theta_genus C σ hSmooth P]
  exact (complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth D hD).2.2

/-- **The isolated step for arbitrary divisors**: Riemann–Roch descends from `D` to `D - p`. -/
def ComplexFibreAnalyticRRDescent : Prop :=
  ∀ (D : ComplexFibreAnalyticDivisor C σ) (p : ComplexRationalPoint C σ),
    ComplexFibreAnalyticRiemannRochAt C σ hSmooth D →
      ComplexFibreAnalyticRiemannRochAt C σ hSmooth (D - Finsupp.single p 1)

theorem complexFibreAnalyticRR_descent_nat (hdesc : ComplexFibreAnalyticRRDescent C σ hSmooth)
    (G : ComplexFibreAnalyticDivisor C σ) (hG : ComplexFibreAnalyticRiemannRochAt C σ hSmooth G)
    (a : ComplexRationalPoint C σ) :
    ∀ b : ℕ, ComplexFibreAnalyticRiemannRochAt C σ hSmooth (G - Finsupp.single a (b : ℤ)) := by
  intro b
  induction b with
  | zero => simpa using hG
  | succ b ih =>
    have h := hdesc _ a ih
    have heq : G - Finsupp.single a (b : ℤ) - Finsupp.single a 1 =
        G - Finsupp.single a ((b + 1 : ℕ) : ℤ) := by
      rw [sub_sub, ← Finsupp.single_add]
      push_cast
      rfl
    rwa [heq] at h

/-- **Analytic Riemann–Roch for every divisor**, from the descent step. -/
theorem complexFibreAnalyticRiemannRoch_of_descent [ConnectedSpace (ComplexRationalPoint C σ)]
    (hdesc : ComplexFibreAnalyticRRDescent C σ hSmooth) :
    ComplexFibreAnalyticRiemannRoch C σ hSmooth := by
  have key : ∀ (F : ComplexRationalPoint C σ →₀ ℕ) (E : ComplexFibreAnalyticDivisor C σ),
      (∀ q, 0 ≤ E q) → ComplexFibreAnalyticRiemannRochAt C σ hSmooth
        (E - F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero) := by
    intro F
    induction F using Finsupp.induction with
    | zero =>
      intro E hE
      simpa using complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth E hE
    | single_add a b F' _ _ ih =>
      intro E hE
      have h := complexFibreAnalyticRR_descent_nat C σ hSmooth hdesc _ (ih E hE) a b
      have heq : E - F'.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero - Finsupp.single a (b : ℤ) =
          E - (Finsupp.single a b + F').mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero := by
        ext q
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
          Pi.add_apply, Nat.cast_add]
        by_cases hq : q = a
        · subst hq
          simp
          ring
        · simp [Finsupp.single_eq_of_ne hq]
      rwa [heq] at h
  intro D
  have h := key ((-D).mapRange Int.toNat Int.toNat_zero)
    ((D.mapRange Int.toNat Int.toNat_zero).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero)
    (fun q => by simp)
  have heq : (D.mapRange Int.toNat Int.toNat_zero).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero -
      ((-D).mapRange Int.toNat Int.toNat_zero).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero = D := by
    ext q
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_neg,
      Pi.neg_apply]
    omega
  rwa [heq] at h

end ArithCoh.Archimedean
