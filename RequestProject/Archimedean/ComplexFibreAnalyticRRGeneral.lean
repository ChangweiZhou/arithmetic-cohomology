module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRNoDoubleJump
public import RequestProject.Archimedean.ComplexFibreAnalyticRR

/-!
# Analytic Riemann–Roch on `X_σ` for every divisor (genus `g ≥ 1`)

`complexFibreAnalyticRiemannRoch_of_genus_pos`: on a compact connected `X_σ` of positive
analytic genus, `h⁰(D) − h⁰(K − D) = deg D − g + 1` for every divisor `D`.

Route (the short route through a canonical divisor `K = div ω₀`):
* `χ(E) := h⁰(E) − h⁰(K − E)`; `dim Ω(E) = h⁰(K − E)`;
* `χ(E + p) ≤ χ(E) + 1` (jump bound plus no double jump, by the residue theorem);
* hence `χ − deg` is antitone; with effective RR, `χ(D) ≥ deg D + 1 − g`;
* `deg K = 2g − 2` (effective RR at `K`), and `χ(K − D) = −χ(D)` gives the reverse bound.

`complexFibreAnalyticRRDescent_of_genus_pos` discharges `ComplexFibreAnalyticRRDescent` for
`g ≥ 1`. The case `g = 0` is not treated here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance analyticRRGeneralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {C σ} in
theorem complexFibreAnalyticDivisorDeg_add (A B : ComplexFibreAnalyticDivisor C σ) :
    complexFibreAnalyticDivisorDeg (A + B) =
      complexFibreAnalyticDivisorDeg A + complexFibreAnalyticDivisorDeg B :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

variable {C σ} in
theorem complexFibreAnalyticDivisorDeg_sub (A B : ComplexFibreAnalyticDivisor C σ) :
    complexFibreAnalyticDivisorDeg (A - B) =
      complexFibreAnalyticDivisorDeg A - complexFibreAnalyticDivisorDeg B :=
  Finsupp.sum_sub_index (fun _ _ _ => rfl)

variable {C σ} in
theorem complexFibreAnalyticDivisorDeg_single (p : ComplexRationalPoint C σ) (n : ℤ) :
    complexFibreAnalyticDivisorDeg (Finsupp.single p n) = n :=
  Finsupp.sum_single_index rfl

/-- **Analytic Riemann–Roch for every divisor, `g ≥ 1`.** -/
theorem complexFibreAnalyticRiemannRoch_of_genus_pos [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) :
    ComplexFibreAnalyticRiemannRoch C σ hSmooth := by
  obtain ⟨ω₀, hω₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hg
  set Kd := complexFibreRRCanonicalDivisor hω₀ with hKd
  let h0 : ComplexFibreAnalyticDivisor C σ → ℤ := fun E =>
    (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) : ℤ)
  let χ : ComplexFibreAnalyticDivisor C σ → ℤ := fun E => h0 E - h0 (Kd - E)
  set g : ℤ := (complexFibreAnalyticGenus C σ hSmooth : ℤ)
  have homega : ∀ E, (Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) : ℤ) =
      h0 (Kd - E) := fun E => by
    simp only [h0]
    exact_mod_cast complexFibreAnalyticOmega_finrank_eq hω₀ E
  -- the jump bound
  have hjump : ∀ E p, χ (E + Finsupp.single p 1) ≤ χ E + 1 := by
    intro E p
    have ha := complexFibreAnalyticL_jump_le (hSmooth := hSmooth) E p
    have hb := complexFibreAnalyticL_jump_le (hSmooth := hSmooth) (Kd - E - Finsupp.single p 1) p
    have e1 : Kd - E - Finsupp.single p 1 + Finsupp.single p 1 = Kd - E := sub_add_cancel _ _
    have e2 : Kd - (E + Finsupp.single p 1) = Kd - E - Finsupp.single p 1 := sub_add_eq_sub_sub _ _ _
    change (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1)) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (Kd - (E + Finsupp.single p 1))) ≤
      (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (Kd - E)) + 1
    rw [e2]
    have hb' := hb
    rw [e1] at hb'
    by_contra hcon
    push_neg at hcon
    have hA : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) <
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1)) := by
      omega
    have hB : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (Kd - E - Finsupp.single p 1)) <
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (Kd - E - Finsupp.single p 1 + Finsupp.single p 1)) := by
      rw [e1]
      omega
    obtain ⟨f, hf⟩ := complexFibreAnalyticL_jump_exists E p hA
    obtain ⟨h, hh⟩ := complexFibreAnalyticL_jump_exists _ p hB
    exact complexFibreRR_no_double_jump hω₀ E p f hf h hh
  -- `χ - deg` is antitone
  have hmono : ∀ (F : ComplexRationalPoint C σ →₀ ℕ) (E : ComplexFibreAnalyticDivisor C σ),
      χ (E + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero) -
          complexFibreAnalyticDivisorDeg (E + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero) ≤
        χ E - complexFibreAnalyticDivisorDeg E := by
    intro F
    induction F using Finsupp.induction with
    | zero => intro E; simp
    | single_add a b F' _ _ ih =>
      intro E
      have hnat : ∀ (n : ℕ) (G : ComplexFibreAnalyticDivisor C σ),
          χ (G + Finsupp.single a (n : ℤ)) - complexFibreAnalyticDivisorDeg
            (G + Finsupp.single a (n : ℤ)) ≤ χ G - complexFibreAnalyticDivisorDeg G := by
        intro n
        induction n with
        | zero => intro G; simp
        | succ n ihn =>
          intro G
          have h1 := hjump (G + Finsupp.single a (n : ℤ)) a
          have h2 := ihn G
          have e : G + Finsupp.single a (n : ℤ) + Finsupp.single a 1 =
              G + Finsupp.single a ((n + 1 : ℕ) : ℤ) := by
            rw [add_assoc, ← Finsupp.single_add]
            push_cast
            rfl
          rw [e] at h1
          rw [complexFibreAnalyticDivisorDeg_add, complexFibreAnalyticDivisorDeg_single] at h2 ⊢
          push_cast at h1 h2 ⊢
          linarith
      have h1 := ih E
      have h2 := hnat b (E + F'.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero)
      have e : E + F'.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero + Finsupp.single a (b : ℤ) =
          E + (Finsupp.single a b + F').mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero := by
        rw [Finsupp.mapRange_add (fun _ _ => Nat.cast_add _ _), Finsupp.mapRange_single,
          add_assoc, add_comm (F'.mapRange _ _)]
      rw [e] at h2
      linarith
  -- effective divisors
  have heff : ∀ E, (∀ q, 0 ≤ E q) → χ E = complexFibreAnalyticDivisorDeg E - g + 1 := by
    intro E hE
    have h := (complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth E hE).2.2
    rw [homega] at h
    exact h
  have hKnn : ∀ q, 0 ≤ Kd q := complexFibreRRCanonicalDivisor_nonneg hω₀
  have hdegK : complexFibreAnalyticDivisorDeg Kd = 2 * g - 2 := by
    have h := heff Kd hKnn
    have h1 : h0 Kd = g := by
      have := homega 0
      rw [sub_zero] at this
      rw [← this]
      simp only [g]
      exact_mod_cast complexFibreAnalyticOmega_zero_finrank C σ hSmooth
    have h2 : h0 (Kd - Kd) = 1 := by
      rw [sub_self]
      simp only [h0]
      exact_mod_cast complexFibreAnalyticL_zero_finrank C σ hSmooth
    simp only [χ] at h
    linarith
  -- the lower bound for every divisor
  have hlower : ∀ D, complexFibreAnalyticDivisorDeg D - g + 1 ≤ χ D := by
    intro D
    let F : ComplexRationalPoint C σ →₀ ℕ := (-D).mapRange Int.toNat Int.toNat_zero
    let Dp : ComplexFibreAnalyticDivisor C σ :=
      (D.mapRange Int.toNat Int.toNat_zero).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero
    have e : D + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero = Dp := by
      ext q
      simp only [F, Dp, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply, Finsupp.coe_neg,
        Pi.neg_apply]
      omega
    have h1 := hmono F D
    rw [e] at h1
    have h2 := heff Dp (fun q => by simp [Dp])
    linarith
  intro D
  have hl := hlower D
  have hu := hlower (Kd - D)
  have hsym : χ (Kd - D) = -χ D := by
    simp only [χ, sub_sub_cancel]
    ring
  rw [hsym, complexFibreAnalyticDivisorDeg_sub, hdegK] at hu
  refine ⟨complexFibreAnalyticL_finiteDimensional D,
    complexFibreAnalyticOmega_finiteDimensional hω₀ D, ?_⟩
  rw [homega]
  change χ D = _
  linarith

/-- **The descent step holds for `g ≥ 1`.** -/
theorem complexFibreAnalyticRRDescent_of_genus_pos [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) :
    ComplexFibreAnalyticRRDescent C σ hSmooth :=
  fun D p _ => complexFibreAnalyticRiemannRoch_of_genus_pos C σ hSmooth hg _

/-- **Theta T9 on `X_σ` for every divisor (`g ≥ 1`)**, with the theta genus of a partition atlas. -/
theorem complexFibreAnalyticRiemannRoch_theta_of_genus_pos
    [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (D : ComplexFibreAnalyticDivisor C σ) :
    (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) =
      complexFibreAnalyticDivisorDeg D -
        ArithCoh.Theta.genus (complexFibrePartitionHolAtlas C σ hSmooth P) + 1 := by
  rw [← complexFibreAnalyticGenus_eq_theta_genus C σ hSmooth P]
  exact (complexFibreAnalyticRiemannRoch_of_genus_pos C σ hSmooth hg D).2.2

end ArithCoh.Archimedean
