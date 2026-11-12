import FaltingsTheorem5
import FaltingsR08CorollaryReduced

/-! # Theorem 5(a) through the corrected Corollary chain

`faltingsTheorem5a` (rr/FaltingsTheorem5.lean) consumes the Corollary to Theorem 3 through the OLD input
`FaltingsRRCorollaryInput` (free lattice and `covolume_eq`, unsuppliable for `K` with a real place).

* `faltingsTheorem5a_of_conclusion`: the same proof, with the Corollary's conclusion for every
  `ω̂ + r F_{w₀}` of positive square as the hypothesis.
* **`faltingsTheorem5a_of_R08_reduced`**: Theorem 5(a) from the corrected chain
  `faltingsRRCorollary_of_R08_reduced` (`hF`/`hdual`, `deg`, `rank_pos`, `rank_le` discharged; the
  degree hypothesis `deg (ω̂ + rF)_K = 2g − 2 > 0` proved here).
Beyond the Corollary, 5(a) needs exactly the inputs of 5(b) (`hmin`, `hgen`, `slot`, `hBC`, `hX'`)
and M5b (`hM5b`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsTheorem5RedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

set_option maxHeartbeats 4000000 in
/-- **C06 — Theorem 5(a)** (p.410), from the conclusion of the Corollary to Theorem 3: (ω̂, ω̂) ≥ 0 for g ≥ 2.
`faltingsTheorem5a` with `hIn` (the old, free-lattice input) replaced by the Corollary's conclusion `hCorr`. Inputs: those of 5(b), M5b
(`ArakelovPrincipalHorizontalBalance`, so (ω̂, div̂ f) = 0 and deg div̂ f = 0), and the inputs of
the Corollary to Theorem 3 (`FaltingsRRCorollaryInput`, `hμ1`) for every ω̂ + rF_w of positive
square. -/
theorem faltingsTheorem5a_of_conclusion (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsTheorem5BaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (w₀ : InfinitePlace K)
    (hCorr : ∀ r : ℝ, 0 < (faltingsModuliPairing N X).pair
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) →
      FaltingsRRCorollaryConclusion X.C X.regular X.smooth (N.P K X) (N.A K X)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hd : 0 < (w₀.mult : ℝ) * (2 * (g : ℝ) - 2) := by
    have : (0 : ℝ) < w₀.mult := by exact_mod_cast w₀.mult_pos
    nlinarith
  have hdegω := faltingsTheorem5_omega_degree N X slot hgen
  apply canonical_square_nonneg_of_rational_effective_bounds
    ((faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X))
    ((w₀.mult : ℝ) * (2 * (g : ℝ) - 2)) (g : ℝ) hd (by linarith)
  intro q hq
  have hsq : (faltingsModuliPairing N X).pair
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ))
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ)) =
      (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) +
        2 * (q : ℝ) * ((w₀.mult : ℝ) * (2 * (g : ℝ) - 2)) := by
    have h := faltingsHodge_fibreShift_square
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      (N.omegaHat K X) w₀ (q : ℝ)
    change (faltingsModuliPairing N X).pair _ _ = (faltingsModuliPairing N X).pair _ _ +
      2 * (q : ℝ) * (w₀.mult : ℝ) * faltingsHodgeDeg X (N.omegaHat K X) at h
    rw [h, hdegω]; ring
  have hpos : 0 < (faltingsModuliPairing N X).pair
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ))
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ)) := by
    rw [hsq]; exact hq
  have hCor := hCorr (q : ℝ) hpos
  unfold FaltingsRRCorollaryConclusion at hCor
  obtain ⟨n₀, hn₀⟩ := hCor
  obtain ⟨f, hf⟩ := hn₀ (n₀ + 1) (by omega)
  have h5b := faltingsTheorem5b N X hg hmin hgen slot hBC hX' _ hf
  have hprinc : (faltingsModuliPairing N X).pair (N.omegaHat K X)
      (RR.arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) = 0 :=
    RR.arakelovPrincipal_pair_eq_zero_right
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      f (hM5b f) (N.omegaHat K X)
  have hωF : (faltingsModuliPairing N X).pair (N.omegaHat K X)
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ)) =
      (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) +
        (q : ℝ) * ((w₀.mult : ℝ) * (2 * (g : ℝ) - 2)) := by
    rw [(faltingsModuliPairing N X).add_right, faltingsHodge_fibre_pair N X _ w₀ (q : ℝ), hdegω]
    ring
  have hdegF : faltingsHodgeDeg X (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ)) =
      0 := by
    simp [faltingsHodgeDeg, finiteGenericDegree, infiniteFibre, includeInfinite]
  have hdegP : faltingsHodgeDeg X
      (RR.arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) = 0 :=
    faltingsA02_principal_degree_zero N X f (hM5b f)
  rw [(faltingsModuliPairing N X).add_right, hprinc, add_zero, faltingsHodge_pair_nsmul_right,
    hωF, faltingsHodgeDeg_add, faltingsHodgeDeg_nsmul, faltingsHodgeDeg_add, hdegF, hdegP,
    hdegω] at h5b
  have hn : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hkey : (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
      (4 * (g : ℝ) * ((g : ℝ) - 1)) * (((n₀ + 1 : ℕ) : ℝ) * (2 * (g : ℝ) - 2 + 0) + 0) =
      ((n₀ + 1 : ℕ) : ℝ) * ((faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
        (2 * g)) := by
    field_simp; ring
  rw [hkey] at h5b
  exact le_of_mul_le_mul_left h5b hn


/-- **C06 — Theorem 5(a) through the corrected Corollary chain** (p.410): (ω̂, ω̂) ≥ 0 for g ≥ 2.
Inputs: those of 5(b), M5b, `hμ1`, and for every `ω̂ + rF_{w₀}` of positive square the reduced
Corollary input `FaltingsR08ReducedInput` (`faltingsRRCorollary_of_R08_reduced`). -/
theorem faltingsTheorem5a_of_R08_reduced (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsTheorem5BaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (w₀ : InfinitePlace K)
    (hR : ∀ r : ℝ, 0 < (faltingsModuliPairing N X).pair
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) →
      Nonempty (FaltingsR08ReducedInput X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
        (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r))) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) := by
  refine faltingsTheorem5a_of_conclusion N X hg hmin hgen slot hBC hX' hM5b hμ1 w₀ fun r hr => ?_
  have hdeg : 0 < Zeta.faltingsZetaDegree X.C₀ X.regular X.dim
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r).1 := by
    change 0 < faltingsHodgeDeg X (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
    have hdegF : faltingsHodgeDeg X (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) = 0 := by
      simp [faltingsHodgeDeg, finiteGenericDegree, infiniteFibre, includeInfinite]
    rw [faltingsHodgeDeg_add, hdegF, faltingsTheorem5_omega_degree N X slot hgen]
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  exact faltingsRRCorollary_of_R08_reduced X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred (frrCanonicalOmegaRel X.C X.regular X.dim)
    (frrCanonicalEOmega X.C X.regular X.dim) _ hdeg hμ1 hr (Classical.choice (hR r hr))

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_of_conclusion
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_of_R08_reduced
