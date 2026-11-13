import FaltingsHodgeIndex
import FaltingsRRCorollary
import FaltingsDeligneA02C01Imports
import RequestProject.Faltings.Calculus.CanonicalSquareNonnegativeReverse

/-! # Faltings 1984, Theorem 5 (p.410): (ω, ω) ≥ 0 and (ω, D) ≥ (ω, ω)·deg D/(4g(g−1))

On the moduli surface `X`, for ω̂ = `N.omegaHat K X` (ω_X with the Arakelov metric) and genus
g ≥ 2. Faltings' proof, as formalized:

* **C02 at ω̂** `faltingsTheorem5_section_adjunction`: (S, S) + (S, ω̂) = 0 for a section S,
  from the built conditional C02 `frrCanonicalSection_adjunction` and the slot fields of
  `FaltingsTheorem5CanonicalSlot` (δ(S) = 0 for ω̂).
* **C03** `faltingsTheorem5_C03`: ((2g−2)S − ω̂)² ≤ 0, since (2g−2)S − ω̂ has degree 0 and by
  "the previous theorem" (the last assertion of Theorem 4, `FaltingsHodgeIndexNonpos`).
* **C04** `faltingsTheorem5_C04`: (ω̂, ω̂) ≤ 4g(g−1)·(ω̂, S), "using these two results we easily
  derive the inequality" (the [src] lemma `canonical_section_bound_of_hodge`).
* **C05** `faltingsTheorem5_C05_vertical`, `…_horizontal`, `faltingsTheorem5b`: for a vertical
  component (ω̂, D) ≥ 0 (no exceptional curves: minimality, the numerical form of C01), for a
  horizontal prime by base change to sections and C04, and for a positive Arakelov divisor by
  additivity (archimedean fibres: (ω̂, F_w) = ε_w(2g−2) ≥ 0).
* **C06, Theorem 5(a)** `faltingsTheorem5a`: for real r with (ω̂ + rF)² > 0, the Corollary to
  Theorem 3 (`faltingsRRCorollary`) makes a multiple of ω̂ + rF linearly equivalent to a
  positive divisor; by 5(b), (ω̂, ω̂ + rF) ≥ (ω̂, ω̂)/2g; letting r tend to its bound gives
  (ω̂, ω̂) ≥ 0 (the [src] lemma `canonical_square_nonneg_of_rational_effective_bounds`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsTheorem5Topology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

theorem faltingsHodge_pair_nsmul_right {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) (n : ℕ) (a b : Dv) :
    I.pair a (n • b) = n * I.pair a b := by
  let L : Dv →+ ℝ := AddMonoidHom.mk' (I.pair a) (I.add_right a)
  change L (n • b) = _
  rw [map_nsmul, nsmul_eq_mul]
  rfl

/-- deg ω̂ = 2g − 2. -/
theorem faltingsTheorem5_omega_degree (slot : FaltingsTheorem5CanonicalSlot N X)
    (hgen : FaltingsModuliHasGenus N X g) :
    faltingsHodgeDeg X (N.omegaHat K X) = 2 * (g : ℝ) - 2 := by
  rw [slot.degree, faltingsHodge_canonical_degree N X hgen]

/-- **C02 at ω̂** (p.410, "by the adjunction formula (D + ω, D) = 0"). -/
theorem faltingsTheorem5_section_adjunction (slot : FaltingsTheorem5CanonicalSlot N X)
    (p : RR.Prime X.C₀) (hs : FaltingsTheorem5IsSection X p) :
    (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) +
      (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (N.omegaHat K X) = 0 := by
  obtain ⟨hp, hsec, hdeg⟩ := hs
  have h := frrCanonicalSection_adjunction X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected p hp (N.omegaHat K X) (N.eOmegaHat K X) hsec (slot.unitFrame p hp) (slot.a3 p hp)
  rw [slot.defect_zero p hp ⟨hp, hsec, hdeg⟩, add_zero] at h
  exact h

/-- **C03** (p.410): ((2g − 2)S − ω̂)² ≤ 0 for a section S, by the last assertion of
Theorem 4 ("(2g − 2)D − ω_X has degree 0, so by the previous theorem its square is
non-positive"). -/
theorem faltingsTheorem5_C03 (hg : 2 ≤ g) (hidx : FaltingsHodgeIndexNonpos N X)
    (slot : FaltingsTheorem5CanonicalSlot N X) (hgen : FaltingsModuliHasGenus N X g)
    (p : RR.Prime X.C₀) (hs : FaltingsTheorem5IsSection X p) :
    (faltingsModuliPairing N X).pair
      ((2 * (g - 1)) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p - N.omegaHat K X)
      ((2 * (g - 1)) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p - N.omegaHat K X) ≤ 0 := by
  apply hidx
  obtain ⟨hp, -, hdeg⟩ := hs
  rw [faltingsHodgeDeg_sub, faltingsHodgeDeg_nsmul, faltingsTheorem5_omega_degree N X slot hgen]
  have hS : faltingsHodgeDeg X (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) = 1 := by
    unfold faltingsHodgeDeg finiteGenericDegree finitePrime includeFinite
    rw [Finsupp.sum_single_index (by simp), hdeg]
    simp
  rw [hS]
  have : ((2 * (g - 1) : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; ring

/-- **C04 — Theorem 5(b) for sections** (p.410): (ω̂, ω̂) ≤ 4g(g − 1)·(ω̂, S). -/
theorem faltingsTheorem5_C04 (hg : 2 ≤ g) (hidx : FaltingsHodgeIndexNonpos N X)
    (slot : FaltingsTheorem5CanonicalSlot N X) (hgen : FaltingsModuliHasGenus N X g)
    (p : RR.Prime X.C₀) (hs : FaltingsTheorem5IsSection X p) :
    (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) ≤
      4 * (g : ℝ) * ((g : ℝ) - 1) *
        (faltingsModuliPairing N X).pair (N.omegaHat K X)
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) := by
  have h := canonical_section_bound_of_hodge (faltingsModuliPairing N X) (N.omegaHat K X)
    (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) (g - 1) (by omega)
    (faltingsTheorem5_section_adjunction N X slot p hs)
    (faltingsTheorem5_C03 N X hg hidx slot hgen p hs)
  have hc : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc] at h
  linarith

/-- **C05, vertical components** (p.410): (ω̂, D) ≥ 0 for a vertical prime D (D is no
exceptional curve of the first kind: minimality, the numerical form of C01). -/
theorem faltingsTheorem5_C05_vertical (hmin : FaltingsModuliMinimal N X)
    (slot : FaltingsTheorem5CanonicalSlot N X) (p : RR.Prime X.C₀)
    (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X)
      (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) := by
  rw [(faltingsModuliPairing N X).symm, slot.vertical p hp]
  exact hmin p hp

/-- The inputs on the base-changed surfaces X' (genus g, minimal): the last assertion of
Theorem 4 (`faltingsHodge_index_nonpos` proves it from H05–H07 and the vertical split) and the
canonical slot. -/
def FaltingsTheorem5SectionInputs (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∀ (K' : Type) [Field K'] [NumberField K'] (X' : FaltingsModuliSurface K'),
    FaltingsModuliHasGenus N X' g → FaltingsModuliMinimal N X' →
      FaltingsHodgeIndexNonpos N X' ∧ FaltingsTheorem5CanonicalSlot N X'

/-- **C05, horizontal primes** (p.410, "by extending basefields we are reduced to the case that
D = s(B)"): (ω̂, ω̂)·deg D/(4g(g − 1)) ≤ (ω̂, D). -/
theorem faltingsTheorem5_C05_horizontal (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (hBC : FaltingsTheorem5BaseChange g N)
    (hX' : FaltingsTheorem5SectionInputs g N) (p : RR.Prime X.C₀)
    (hp : (X.C₀.f p.1).asIdeal = ⊥) :
    (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
        (4 * (g : ℝ) * ((g : ℝ) - 1)) * RR.primeGenericDegree X.C₀ X.regular X.dim p ≤
      (faltingsModuliPairing N X).pair (N.omegaHat K X)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) := by
  obtain ⟨K', _, _, X', e, S, he, hgen', hmin', hsec, hcard, hsum, hsq⟩ :=
    hBC K X hgen hmin p hp
  obtain ⟨hidx', slot'⟩ := hX' K' X' hgen' hmin'
  have hC : 4 * (g : ℝ) * ((g : ℝ) - 1) > 0 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  have hsum' : (S.card : ℝ) * (faltingsModuliPairing N X').pair (N.omegaHat K' X')
      (N.omegaHat K' X') ≤ 4 * (g : ℝ) * ((g : ℝ) - 1) *
        ∑ s ∈ S, (faltingsModuliPairing N X').pair (N.omegaHat K' X')
          (finitePrime (RR.Prime X'.C₀) (InfinitePlace K') s) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s hs =>
      faltingsTheorem5_C04 N X' hg hidx' slot' hgen' s (hsec s hs)
  rw [hcard, hsq, hsum] at hsum'
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  have : e * (RR.primeGenericDegree X.C₀ X.regular X.dim p *
      (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X)) ≤
      e * ((faltingsModuliPairing N X).pair (N.omegaHat K X)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) * (4 * (g : ℝ) * ((g : ℝ) - 1))) := by
    nlinarith
  have := le_of_mul_le_mul_left this he
  linarith

/-- (a, D) = Σ_p D_p (a, p) + (a, Σ_w D_w F_w). -/
theorem faltingsTheorem5_pair_decompose (a D : RR.Divisor X.C₀) :
    (faltingsModuliPairing N X).pair a D =
      D.1.sum (fun p z => (z : ℝ) * (faltingsModuliPairing N X).pair a
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)) +
      (faltingsModuliPairing N X).pair a (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) D.2) :=
  by
  set I := faltingsModuliPairing N X
  have hD : D = includeFinite (RR.Prime X.C₀) (InfinitePlace K) D.1 +
      includeInfinite (RR.Prime X.C₀) (InfinitePlace K) D.2 := by
    ext <;> simp [includeFinite, includeInfinite]
  have hfin : ∀ z : RR.Prime X.C₀ →₀ ℤ,
      I.pair a (includeFinite (RR.Prime X.C₀) (InfinitePlace K) z) =
        z.sum (fun p n => (n : ℝ) * I.pair a (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simpa [includeFinite] using I.zero_right a
    | add f h hf hh =>
      have : includeFinite (RR.Prime X.C₀) (InfinitePlace K) (f + h) =
          includeFinite (RR.Prime X.C₀) (InfinitePlace K) f +
            includeFinite (RR.Prime X.C₀) (InfinitePlace K) h := by
        ext <;> simp [includeFinite]
      rw [this, I.add_right, hf, hh, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by push_cast; ring)]
    | single p n =>
      have : includeFinite (RR.Prime X.C₀) (InfinitePlace K) (Finsupp.single p n) =
          n • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p := by
        ext <;> simp [includeFinite, finitePrime]
      rw [this, faltingsHodge_pair_zsmul_right, Finsupp.sum_single_index (by simp)]
  conv_lhs => rw [hD]
  rw [I.add_right, hfin]

/-- **C05 / Theorem 5(b)** (p.410). For g ≥ 2, X minimal of genus g and every positive
(effective) Arakelov divisor D: (ω̂, D) ≥ (ω̂, ω̂)/(4g(g − 1))·deg D. -/
theorem faltingsTheorem5b (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsTheorem5BaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (D : RR.Divisor X.C₀) (hD : FaltingsArakelovPositive D) :
    (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
        (4 * (g : ℝ) * ((g : ℝ) - 1)) * faltingsHodgeDeg X D ≤
      (faltingsModuliPairing N X).pair (N.omegaHat K X) D := by
  set I := faltingsModuliPairing N X
  set c := I.pair (N.omegaHat K X) (N.omegaHat K X) / (4 * (g : ℝ) * ((g : ℝ) - 1))
  have hprime : ∀ p : RR.Prime X.C₀, c * RR.primeGenericDegree X.C₀ X.regular X.dim p ≤
      I.pair (N.omegaHat K X) (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) := by
    intro p
    by_cases hp : (X.C₀.f p.1).asIdeal = ⊥
    · exact faltingsTheorem5_C05_horizontal N X hg hmin hgen hBC hX' p hp
    · rw [RR.primeGenericDegree_vertical X.C₀ X.regular X.dim p hp, mul_zero]
      exact faltingsTheorem5_C05_vertical N X hmin slot p hp
  have hinf : 0 ≤ I.pair (N.omegaHat K X) (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) D.2) :=
    by
    have h := ArakelovPairingSpec.pair_includeInfinite
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      (N.omegaHat K X) D.2
    change I.pair _ _ = faltingsHodgeDeg X (N.omegaHat K X) * _ at h
    rw [h, faltingsTheorem5_omega_degree N X slot hgen]
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    apply mul_nonneg (by linarith)
    unfold archFibreMass
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (hD.2 w)
  rw [faltingsTheorem5_pair_decompose N X]
  have hdeg : c * faltingsHodgeDeg X D =
      D.1.sum (fun p z => (z : ℝ) * (c * RR.primeGenericDegree X.C₀ X.regular X.dim p)) := by
    unfold faltingsHodgeDeg finiteGenericDegree Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdeg]
  have hle : D.1.sum (fun p z => (z : ℝ) * (c * RR.primeGenericDegree X.C₀ X.regular X.dim p)) ≤
      D.1.sum (fun p z => (z : ℝ) * I.pair (N.omegaHat K X)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)) := by
    unfold Finsupp.sum
    exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (hprime p) (by exact_mod_cast hD.1 p)
  linarith

set_option maxHeartbeats 4000000 in
/-- **C06 — Theorem 5(a)** (p.410): (ω̂, ω̂) ≥ 0 for g ≥ 2. Inputs: those of 5(b), M5b
(`ArakelovPrincipalHorizontalBalance`, so (ω̂, div̂ f) = 0 and deg div̂ f = 0), and the inputs of
the Corollary to Theorem 3 (`FaltingsRRCorollaryInput`, `hμ1`) for every ω̂ + rF_w of positive
square. -/
theorem faltingsTheorem5a (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsTheorem5BaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (w₀ : InfinitePlace K)
    (hIn : ∀ r : ℝ, 0 < (faltingsModuliPairing N X).pair
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) →
      Nonempty (FaltingsRRCorollaryInput X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
        (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r))) :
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
  have hIn1 := hIn (q : ℝ) hpos
  have In := Classical.choice hIn1
  have hCor := faltingsRRCorollary X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) (frrCanonicalOmegaRel X.C X.regular X.dim)
    (frrCanonicalEOmega X.C X.regular X.dim) X.geomIrred
    (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ (q : ℝ)) hμ1 hpos In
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

end ArithCoh.Faltings.HodgeIndex
