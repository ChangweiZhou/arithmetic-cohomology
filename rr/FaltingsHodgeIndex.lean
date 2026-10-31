import FaltingsHodgeIndexInput
import FaltingsRRCorollaryChi
import FaltingsCanonicalCartierRiemannRoch
import RequestProject.Faltings.RRToHodgeReverse

/-! # Faltings 1984, Theorem 4(c), the last assertion of Theorem 4, H11, and 4(d) (one plus sign)

Faltings, *Calculus on arithmetic surfaces*, pp. 408–410, on the moduli surface
`X : FaltingsModuliSurface K`, the actual pairing `faltingsModuliPairing N X` and the actual
`χ = faltingsModuliChi N X`.

* **H08, Theorem 4(c)** `faltingsHodge_theorem4c`: for D ⟂ every V_v (deg D = 0),
  (D, D) = −2[K:ℚ]·ĥ(O(D)). Faltings' proof (p.409): evaluate the isometry
  λ(RΓ(ℒ)) ≅ O(−Θ) (H06) along the section n ↦ O(E + nD) of P (H05); by Riemann–Roch the left
  side has degree n²(D, D)/2 + O(n), the right side −[K:ℚ]·h_Θ(E + nD) = −[K:ℚ]·n²ĥ(D) + O(n)
  (H07); compare the n² coefficients. The comparison is the [src] lemma
  `hodge_height_identity_of_rr_theta`, fed with the built RR (`RR.riemannRoch`) and the
  additivity of κ_ω (`faltingsRRCor_kappa_add`, `…_nsmul`). Corollary:
  `faltingsHodge_perp_nonpos` ((D, D) ≤ 0, ĥ ≥ 0) and `faltingsHodge_perp_square_zero_iff`
  ((D, D) = 0 iff O(D) is torsion).
* **H10** (last assertion of Theorem 4) `faltingsHodge_index_nonpos`: ( , ) is negative
  semi-definite on the divisors perpendicular to a fibre (deg D = 0). Proof: m·D = y + D' with
  y vertical, D' ⟂ V (vertical split); (y, D') = 0, (y, y) ≤ 0 by 4(b) (built H04,
  `faltingsHodge_vertical_pair_nonpos`), (D', D') ≤ 0 by 4(c) (the [src] lemma
  `hodge_index_nonpos_of_vertical_orthogonal_decomposition`). Conclusion shape:
  `FaltingsHodgeIndexNonpos N X`.
* **H11** `faltingsHodge_numTrivial_torsion`, `faltingsHodge_numTrivial_finite`: a divisor
  perpendicular to all others is ⟂ V and has Néron–Tate height 0, hence O(D) is torsion
  (p.409–410); with H12 the classes of numerically trivial divisors form a finite set.
* **H09, one plus sign** `faltingsHodge_theorem4d_one_plus`: some divisor has positive square
  and for (x, x) > 0 the reverse Cauchy–Schwarz (x, x)(y, y) ≤ (x, y)² holds, i.e. no
  2-dimensional positive definite subspace. The count of minus signs is in
  `FaltingsHodgeIndexSignature`.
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

local instance faltingsHodgeIndexTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

/-- κ_ω on the moduli surface (for the canonical auxiliary divisor `frrCanonicalOmegaRel`). -/
def faltingsHodgeKappa (D : RR.Divisor X.C₀) : ℝ :=
  actualRRLineBundleCanonicalPairing X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
    D

/-- **R00 on the moduli surface** (the built Riemann–Roch theorem). -/
theorem faltingsHodge_riemannRoch (D : RR.Divisor X.C₀) :
    faltingsModuliChi N X D =
      ((faltingsModuliPairing N X).pair D D - faltingsHodgeKappa N X D) / 2 +
        faltingsModuliChi N X 0 :=
  RR.riemannRoch X.C X.regular X.dim X.smooth (N.P K X) (N.A K X) (N.ν0 K X) (N.ν0_hom K X)
    (N.ν0_pos K X) (frrCanonicalOmegaRel X.C X.regular X.dim)
    (frrCanonicalEOmega X.C X.regular X.dim) X.geomIrred D

theorem faltingsHodge_kappa_translate (E D : RR.Divisor X.C₀) (n : ℕ) :
    faltingsHodgeKappa N X (E + n • D) = faltingsHodgeKappa N X E + n * faltingsHodgeKappa N X D :=
  by
  unfold faltingsHodgeKappa
  rw [faltingsRRCor_kappa_add X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
      (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
      X.geomIrred E (n • D),
    faltingsRRCor_kappa_nsmul X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
      (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
      X.geomIrred D n]

theorem faltingsHodgeDeg_nsmul (D : RR.Divisor X.C₀) (n : ℕ) :
    faltingsHodgeDeg X (n • D) = n * faltingsHodgeDeg X D := by
  have h := map_nsmul (faltingsHodgeDegHom X) n D
  change faltingsHodgeDeg X (n • D) = n • faltingsHodgeDeg X D at h
  rw [h, nsmul_eq_mul]

theorem faltingsHodgeDeg_zsmul (D : RR.Divisor X.C₀) (n : ℤ) :
    faltingsHodgeDeg X (n • D) = n * faltingsHodgeDeg X D := by
  have h := map_zsmul (faltingsHodgeDegHom X) n D
  change faltingsHodgeDeg X (n • D) = n • faltingsHodgeDeg X D at h
  rw [h, zsmul_eq_mul]

theorem faltingsHodgeDeg_sub (D E : RR.Divisor X.C₀) :
    faltingsHodgeDeg X (D - E) = faltingsHodgeDeg X D - faltingsHodgeDeg X E :=
  map_sub (faltingsHodgeDegHom X) D E

/-! ### H08: Theorem 4(c) -/

/-- The p.409 comparison data along E + nD, packaged for the [src] lemmas: with
χ̃ := rrQuadratic I 0 χ(0) (= (x, x)/2 + χ(0)), H05 + H06 + RR give
χ̃(E + nD) = c' − [K:ℚ]·h̃(n) for h̃(n) = h_Θ(E + nD) − nκ_ω(D)/(2[K:ℚ]), and H07 gives
|h̃(n) − n²ĥ(O(D))| ≤ B'(n + 1). -/
theorem faltingsHodge_theta_along (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    ∃ (E : RR.Divisor X.C₀) (c B : ℝ) (ht : ℕ → ℝ),
      (∀ n : ℕ, rrQuadratic (faltingsModuliPairing N X) 0 (faltingsModuliChi N X 0) (E + n • D) =
        c - (Module.finrank ℚ K : ℝ) * ht n) ∧
      ∀ n : ℕ, |ht n - (n : ℝ) ^ 2 * T.neronTate (faltingsHodgeCls N X D)| ≤
        B * ((n : ℝ) + 1) := by
  obtain ⟨E, hE, hEP⟩ := h05.exists_base
  obtain ⟨c, hc⟩ := h06
  obtain ⟨B, hB⟩ := h07.quadratic_part E D hE hEP hD hdeg
  set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdK
  have hdK0 : 0 < dK := by rw [hdK]; exact_mod_cast Module.finrank_pos
  set k := faltingsHodgeKappa N X D
  set ht : ℕ → ℝ := fun n => T.thetaHeight (T.pt (E + n • D)) - n * k / (2 * dK) with hht
  refine ⟨E, c + faltingsHodgeKappa N X E / 2, B + |k| / (2 * dK), ht, fun n => ?_, fun n => ?_⟩
  · have hdegn : faltingsHodgeDeg X (E + n • D) = (g : ℝ) - 1 := by
      rw [faltingsHodgeDeg_add, faltingsHodgeDeg_nsmul, hdeg, mul_zero, add_zero, hE]
    have hP := h05.section_mem E D hE hEP hD hdeg n
    have hchi := hc (E + n • D) hdegn hP
    rw [faltingsHodge_riemannRoch, faltingsHodge_kappa_translate] at hchi
    simp only [rrQuadratic, sub_zero, hht]
    field_simp
    linarith
  · have h1 := hB n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk : |(n : ℝ) * k / (2 * dK)| ≤ |k| / (2 * dK) * ((n : ℝ) + 1) := by
      rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos (by positivity : (0 : ℝ) < 2 * dK),
        div_mul_eq_mul_div, mul_comm |k|]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [abs_nonneg k]
    calc |ht n - (n : ℝ) ^ 2 * T.neronTate (faltingsHodgeCls N X D)|
        = |(T.thetaHeight (T.pt (E + n • D)) - (n : ℝ) ^ 2 *
            T.neronTate (faltingsHodgeCls N X D)) - (n : ℝ) * k / (2 * dK)| := by
          simp only [hht]; ring_nf
      _ ≤ |T.thetaHeight (T.pt (E + n • D)) - (n : ℝ) ^ 2 *
            T.neronTate (faltingsHodgeCls N X D)| + |(n : ℝ) * k / (2 * dK)| := abs_sub _ _
      _ ≤ B * ((n : ℝ) + 1) + |k| / (2 * dK) * ((n : ℝ) + 1) := add_le_add h1 hk
      _ = _ := by ring

/-- **H08 — Faltings 1984, Theorem 4(c).** If D ⟂ V_v for every v (in particular deg D = 0),
then (D, D) = −2[K:ℚ]·ĥ(O(D)), ĥ the Néron–Tate height of the class of O(D) in
Jac(X_K)(K). Inputs: H05, H06 (Theorem 1 in family form), H07. -/
theorem faltingsHodge_theorem4c (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) := by
  obtain ⟨E, c, B, ht, h1, h2⟩ := faltingsHodge_theta_along N X T h05 h06 h07 D hD hdeg
  exact hodge_height_identity_of_rr_theta (faltingsModuliPairing N X) 0 E D
    (rrQuadratic (faltingsModuliPairing N X) 0 (faltingsModuliChi N X 0))
    (faltingsModuliChi N X 0) _ ht _ c B (by exact_mod_cast Module.finrank_pos) (fun _ => rfl)
    h1 h2

/-- Theorem 4(c), sign: (D, D) ≤ 0 for D ⟂ V. -/
theorem faltingsHodge_perp_nonpos (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D ≤ 0 := by
  rw [faltingsHodge_theorem4c N X T h05 h06 h07 D hD hdeg]
  have := h07.nonneg (faltingsHodgeCls N X D)
  have h0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Theorem 4(c), radical: for D ⟂ V, (D, D) = 0 iff O(D) is torsion in Jac(X_K)(K). -/
theorem faltingsHodge_perp_square_zero_iff (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (h06 : FaltingsHodgeThetaIsometry T)
    (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D = 0 ↔ IsOfFinAddOrder (faltingsHodgeCls N X D) := by
  rw [faltingsHodge_theorem4c N X T h05 h06 h07 D hD hdeg, ← h07.eq_zero_iff]
  have h0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  constructor
  · intro h
    have : (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h0.ne'
  · intro h; rw [h, mul_zero]

/-! ### H10: negative semi-definite on the divisors perpendicular to a fibre -/

/-- The conclusion shape of the last assertion of Theorem 4: ( , ) ≤ 0 on deg = 0. -/
def FaltingsHodgeIndexNonpos : Prop :=
  ∀ D : RR.Divisor X.C₀, faltingsHodgeDeg X D = 0 → (faltingsModuliPairing N X).pair D D ≤ 0

theorem faltingsHodge_pair_vertical_sum_left
    {T : Finset (HeightOneSpectrum (𝓞 K))}
    {F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v}
    (z : FaltingsHodgeVerticalIndex T F → ℤ) (D : RR.Divisor X.C₀)
    (hD : FaltingsHodgePerp N X D) :
    (faltingsModuliPairing N X).pair
      (∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1) D = 0 := by
  rw [faltingsHodge_pair_sum_left]
  exact Finset.sum_eq_zero fun x _ => by rw [hD _ ((F x.1.1).vertical x.2), mul_zero]

theorem faltingsHodgeDeg_vertical_sum
    {T : Finset (HeightOneSpectrum (𝓞 K))}
    {F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v}
    (z : FaltingsHodgeVerticalIndex T F → ℤ) :
    faltingsHodgeDeg X (∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1) = 0 := by
  have h := map_sum (faltingsHodgeDegHom X)
    (fun x => z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1) Finset.univ
  change faltingsHodgeDeg X _ = ∑ x, faltingsHodgeDeg X _ at h
  rw [h]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [faltingsHodgeDeg_zsmul]
  have h0 := RR.primeGenericDegree_vertical X.C₀ X.regular X.dim x.2.1 ((F x.1.1).vertical x.2)
  unfold faltingsHodgeDeg finiteGenericDegree finitePrime includeFinite
  rw [Finsupp.sum_single_index (by simp), h0]
  simp

/-- **H10 — the last assertion of Theorem 4** (p.408): ( , ) is negative semi-definite on the
divisors perpendicular to one (or any) fibre, i.e. deg D = 0 ⇒ (D, D) ≤ 0. Inputs: the A01
fibres `F` (for 4(b)), the vertical split, H05, H06, H07. -/
theorem faltingsHodge_index_nonpos
    (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v)
    (hsplit : FaltingsHodgeVerticalSplit N X F)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) :
    FaltingsHodgeIndexNonpos N X := by
  intro D hdeg
  obtain ⟨m, hm, S, z, hperp⟩ := hsplit D hdeg
  set y := ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 with hy
  set I := faltingsModuliPairing N X
  have hdeg' : faltingsHodgeDeg X (m • D - y) = 0 := by
    rw [faltingsHodgeDeg_sub, faltingsHodgeDeg_nsmul, hdeg, hy, faltingsHodgeDeg_vertical_sum]
    ring
  -- (y, y) ≤ 0: Theorem 4(b) (built H04)
  have hV : I.pair y y ≤ 0 := by
    have h := faltingsHodge_vertical_pair_nonpos
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      S F z 0
    have hz : includeInfinite (RR.Prime X.C₀) (InfinitePlace K) (0 : InfinitePlace K → ℝ) = 0 :=
      rfl
    rw [hz, add_zero] at h
    exact h
  -- Theorem 4(c) data along D' = m•D − y, and the [src] decomposition lemma
  obtain ⟨E, c, B, ht, h1, h2⟩ := faltingsHodge_theta_along N X T h05 h06 h07 (m • D - y)
    hperp hdeg'
  have hmain := hodge_index_nonpos_of_vertical_orthogonal_decomposition I 0 E (m • D)
    (m • D - y) y (rrQuadratic I 0 (faltingsModuliChi N X 0)) (faltingsModuliChi N X 0)
    (Module.finrank ℚ K : ℝ) ht _ c B (by abel)
    (by rw [I.symm]; exact faltingsHodge_pair_vertical_sum_left N X z _ hperp) hV
    (by exact_mod_cast Module.finrank_pos) (fun _ => rfl) h1 h2
    ((h07.nonneg _))
  have hsq : I.pair (m • D) (m • D) = (m : ℝ) ^ 2 * I.pair D D :=
    faltingsRRCor_additivePair_nsmul I D m
  rw [hsq] at hmain
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### H11: numerically trivial divisors are torsion -/

theorem faltingsHodge_fibre_pair (D : RR.Divisor X.C₀) (w : InfinitePlace K) (t : ℝ) :
    (faltingsModuliPairing N X).pair D (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w t) =
      t * (w.mult : ℝ) * faltingsHodgeDeg X D :=
  ArakelovPairingSpec.actual_fibre_right X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected D w t

/-- A numerically trivial divisor is ⟂ V and has degree 0. -/
theorem faltingsHodge_numTrivial_perp (D : RR.Divisor X.C₀)
    (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    FaltingsHodgePerp N X D ∧ faltingsHodgeDeg X D = 0 := by
  refine ⟨fun p _ => by rw [(faltingsModuliPairing N X).symm]; exact h _, ?_⟩
  let w : InfinitePlace K := Classical.arbitrary _
  have h1 := h (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1)
  rw [faltingsHodge_fibre_pair, one_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast w.mult_pos.ne')

/-- **H11** (pp.409–410). A divisor perpendicular to all others is perpendicular to V and has
Néron–Tate height 0, so O(D) is a torsion point of Jac(X_K)(K). -/
theorem faltingsHodge_numTrivial_torsion (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (h06 : FaltingsHodgeThetaIsometry T)
    (h07 : FaltingsHodgeNeronTate T) (D : RR.Divisor X.C₀)
    (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) := by
  obtain ⟨hp, hd⟩ := faltingsHodge_numTrivial_perp N X D h
  exact (faltingsHodge_perp_square_zero_iff N X T h05 h06 h07 D hp hd).mp (h D)

/-- **H11 + H12** (p.408): the classes in Jac(X_K)(K) of the numerically trivial divisors lie
in the torsion subgroup, hence form a finite set. -/
theorem faltingsHodge_numTrivial_finite (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (h06 : FaltingsHodgeThetaIsometry T)
    (h07 : FaltingsHodgeNeronTate T) (h12 : FaltingsHodgeMordellWeil N X) :
    Set.Finite {x : FaltingsHodgePic0 N X | ∃ D : RR.Divisor X.C₀,
      (∀ y, (faltingsModuliPairing N X).pair D y = 0) ∧ faltingsHodgeCls N X D = x} := by
  have hfin : ((AddCommGroup.torsion (FaltingsHodgePic0 N X) : AddSubgroup _) :
      Set (FaltingsHodgePic0 N X)).Finite := Set.finite_coe_iff.mp h12.1
  refine hfin.subset ?_
  rintro x ⟨D, hD, rfl⟩
  exact (AddCommGroup.mem_torsion _ _).mpr (faltingsHodge_numTrivial_torsion N X T h05 h06 h07 D hD)

/-! ### H09: one plus sign -/

/-- Degrees are integers. -/
theorem faltingsHodgeDeg_int (D : RR.Divisor X.C₀) : ∃ z : ℤ, faltingsHodgeDeg X D = z := by
  have hp : ∀ p : RR.Prime X.C₀, ∃ n : ℤ, RR.primeGenericDegree X.C₀ X.regular X.dim p = n := by
    intro p
    by_cases hp : (X.C₀.f p.1).asIdeal = ⊥
    · exact ⟨_, (RR.primeGenericDegree_eq_unitRank X.C₀ X.regular X.dim p hp).trans
        (Int.cast_natCast _).symm⟩
    · exact ⟨0, by rw [RR.primeGenericDegree_vertical X.C₀ X.regular X.dim p hp, Int.cast_zero]⟩
  choose zp hzp using hp
  refine ⟨D.1.sum fun p a => a * zp p, ?_⟩
  unfold faltingsHodgeDeg finiteGenericDegree Finsupp.sum
  push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [hzp]

theorem faltingsHodge_pair_zsmul_left {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) (z : ℤ) (a b : Dv) :
    I.pair (z • a) b = z * I.pair a b := by
  let L : Dv →+ ℝ := AddMonoidHom.mk' (fun a => I.pair a b) (fun a a' => I.add_left a a' b)
  change L (z • a) = _
  rw [map_zsmul, zsmul_eq_mul]
  rfl

theorem faltingsHodge_pair_zsmul_right {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) (z : ℤ) (a b : Dv) :
    I.pair a (z • b) = z * I.pair a b := by
  rw [I.symm, faltingsHodge_pair_zsmul_left, I.symm]

/-- deg K_X = 2g − 2 from the genus. -/
theorem faltingsHodge_canonical_degree (hgen : FaltingsModuliHasGenus N X g) :
    faltingsHodgeDeg X (frrCanonicalOmegaRel X.C X.regular X.dim) = 2 * (g : ℝ) - 2 := by
  let w : InfinitePlace K := Classical.arbitrary _
  have h := hgen w
  rw [faltingsHodge_fibre_pair, one_mul] at h
  have hw : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_pos.ne'
  exact mul_left_cancel₀ hw h

/-- **H09 — Theorem 4(d), the plus sign** (p.408). For g ≥ 2 some divisor has positive square,
and if (x, x) > 0 then (x, x)(y, y) ≤ (x, y)² for every y: the intersection form has exactly
one plus sign. Input: the last assertion of Theorem 4 (`FaltingsHodgeIndexNonpos`, proved by
`faltingsHodge_index_nonpos`). -/
theorem faltingsHodge_theorem4d_one_plus (hidx : FaltingsHodgeIndexNonpos N X) (hg : 2 ≤ g)
    (hgen : FaltingsModuliHasGenus N X g) :
    (∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
    ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
      (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
        (faltingsModuliPairing N X).pair x y ^ 2 := by
  set I := faltingsModuliPairing N X
  refine ⟨?_, fun x y hx => ?_⟩
  · have hK := faltingsHodge_canonical_degree N X hgen
    have hdeg : 0 < finiteGenericDegree (RR.primeGenericDegree X.C₀ X.regular X.dim)
        (frrCanonicalOmegaRel X.C X.regular X.dim).1 := by
      change 0 < faltingsHodgeDeg X _
      rw [hK]
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    obtain ⟨t₀, ht⟩ := faltingsHodge_exists_positive_square
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      (frrCanonicalOmegaRel X.C X.regular X.dim) (Classical.arbitrary _) hdeg
    exact ⟨_, ht t₀ le_rfl⟩
  · obtain ⟨a, ha⟩ := faltingsHodgeDeg_int X x
    obtain ⟨b, hb⟩ := faltingsHodgeDeg_int X y
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := hidx x (by rw [ha, Int.cast_zero])
      linarith
    set u := a • y - b • x with hu
    have hdu : faltingsHodgeDeg X u = 0 := by
      rw [hu, faltingsHodgeDeg_sub, faltingsHodgeDeg_zsmul, faltingsHodgeDeg_zsmul, ha, hb]
      ring
    have hu0 := hidx u hdu
    have hexp : I.pair u u = (a : ℝ) ^ 2 * I.pair y y - 2 * a * b * I.pair x y +
        (b : ℝ) ^ 2 * I.pair x x := by
      rw [hu, (I).sub_left, I.sub_right, I.sub_right, faltingsHodge_pair_zsmul_left,
        faltingsHodge_pair_zsmul_left, faltingsHodge_pair_zsmul_left,
        faltingsHodge_pair_zsmul_left, faltingsHodge_pair_zsmul_right,
        faltingsHodge_pair_zsmul_right, faltingsHodge_pair_zsmul_right,
        faltingsHodge_pair_zsmul_right, I.symm y x]
      ring
    rw [hexp] at hu0
    have ha2 : (0 : ℝ) < (a : ℝ) ^ 2 := by
      have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
      positivity
    have key : (a : ℝ) ^ 2 * (I.pair x x * I.pair y y) ≤ (a : ℝ) ^ 2 * I.pair x y ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) * I.pair x y - b * I.pair x x)]
    exact le_of_mul_le_mul_left key ha2

end ArithCoh.Faltings.HodgeIndex
