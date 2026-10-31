import FaltingsHodgeIndexInput                 -- `FaltingsHodgeFibreDegree`, `faltingsHodgeDeg`
import FaltingsRRFibreDivisorHodge             -- `RR.actualRRNativeRestrictionDegree_divisorSheaf`
import RequestProject.Deligne.FRR.HodgeFibreDegree

/-! # `FaltingsHodgeFibreDegree`: reduction to horizontal primes; false for rescaled fibres (worker wF2)

FRR names at gifted-allen 152785fc7 (rr/FaltingsHodgeIndexInput.lean:226).
* **`faltingsHodgeFibreDegree_iff_horizontal N X F`**: for EVERY fibre input `F`,
  `FaltingsHodgeFibreDegree N X F` holds iff `(F_v, q) = log N(v)·deg q` for every finite place `v`
  and every HORIZONTAL prime `q`. The vertical primes and the archimedean part are proved here:
  for `q` over `v`, `(F_v, q) = (q, F_v) = Σ_j (q, C_j) a_j = 0` (FRR's
  `faltingsHodge_fibreMatrix_row_zero`), for `q` over `v' ≠ v` every `(C_j, q) = 0`
  (`faltingsHodge_pair_vertical_distinct_places`), `deg q = 0` (`RR.primeGenericDegree_vertical`),
  and `(C_j, (0, r)) = 0` (`faltingsHodge_pair_vertical_includeInfinite`). The linear extension is
  `ArithCoh.Deligne.FRR.frrHFD_of_primes` (compiled core).
* **`faltingsHodgeFullFibreInput_double F`**: the same components with multiplicities `2 a_C` is a
  valid `FaltingsHodgeFullFibreInput` (`O(2F_v)|_C` has native degree `2·0`).
* **`faltingsHodgeFibreDegree_not_double N X F hgen hg`** (FALSITY of the row for arbitrary `F`):
  if `FaltingsModuliHasGenus N X g` with `g ≠ 1`, then `FaltingsHodgeFibreDegree` fails for `F` or
  for its double. (Witness `D = frrCanonicalOmegaRel`, `deg D = 2g − 2 ≠ 0`; `log N(v) > 0`.)
  So `F` in `faltingsHodge_theorem4d` must be the actual fibre (`RR.actualRRFibreHodgeInput`), and
  the row is a statement about the actual multiplicities.

OPEN (exactly): the horizontal identity for `F = RR.actualRRFibreHodgeInput`:
`(F_v, q) = log N(v)·deg q` for horizontal `q` ("conservation of number"; equivalently
`Σ_C a_C·deg(O(q)|_C) = rank_{𝓞_K} H⁰(q̄, O)`). It is the constant case `f = ϖ` (`𝔭^h = (ϖ)`) of
M5b's `ArakelovPrincipalFiniteNormFormula` (items R1, R4 of that row; R3 is proved), or, given
`hM5b` at `f = ϖ`, the evaluation `c_w(ϖ) = −log |ϖ|_w` (needs `ComplexRationalPoint` nonempty).

UNCOMPILED (FRR closure ~2100 modules); the math core is compiled
(`RECEIPT_2026-10-31_HFD_fibre_degree.txt`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField IsDedekindDomain ArithCoh.Archimedean
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Hodge
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsHodgeFibreDegreeTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

/-- `F_v = Σ_{C} a_C · C` (FRR's own proof of `faltingsHodge_fibre_eq_sum`). -/
theorem faltingsHodgeFD_fibre_eq_sum {v : HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) :
    F.fibre = ∑ c ∈ F.components,
      (F.multiplicity c : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) c := by
  refine Prod.ext ?_ ?_
  · simp [faltingsHodgeFibreDivisor, finitePrime, includeFinite, Prod.fst_sum]
  · simp [faltingsHodgeFibreDivisor, finitePrime, includeFinite, Prod.snd_sum]

/-- `(Σ_c a_c • c, E) = Σ_c a_c (c, E)`. -/
theorem faltingsHodgeFD_pair_fibre {v : HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) (E : RR.Divisor X.C₀) :
    (faltingsModuliPairing N X).pair F.fibre E = ∑ c ∈ F.components,
      (F.multiplicity c : ℝ) *
        (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) c) E := by
  let I := faltingsModuliPairing N X
  let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (fun a => I.pair a E) (fun a b => I.add_left a b E)
  change φ F.fibre = _
  rw [faltingsHodgeFD_fibre_eq_sum X F, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

theorem faltingsHodgeFD_place {v : HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) (c : RR.Prime X.C₀)
    (hc : c ∈ F.components) : (X.C₀.f c.1).asIdeal ≠ ⊥ := by
  rw [(F.mem_components c).mp hc]; exact v.ne_bot

/-- **Reduction to horizontal primes**, for every fibre input `F`. -/
theorem faltingsHodgeFibreDegree_iff_horizontal
    (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) :
    FaltingsHodgeFibreDegree N X F ↔
      ∀ (v : HeightOneSpectrum (𝓞 K)) (q : RR.Prime X.C₀), (X.C₀.f q.1).asIdeal = ⊥ →
        (faltingsModuliPairing N X).pair (F v).fibre
            (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q) =
          Real.log (Ideal.absNorm v.asIdeal : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim q := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  constructor
  · intro h v q _
    have := h v (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q)
    rw [this]
    congr 1
    change (Finsupp.single q (1 : ℤ)).sum (fun p a => (a : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim p) = _
    rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]
  · intro hhor v D
    let I := faltingsModuliPairing N X
    let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (I.pair (F v).fibre) (I.add_right _)
    have hinf : ∀ r : InfinitePlace K → ℝ, φ (0, r) = 0 := fun r => by
      change I.pair (F v).fibre (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r) = 0
      rw [faltingsHodgeFD_pair_fibre N X]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [show I.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) c)
          (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r) = 0 from
        faltingsHodge_pair_vertical_includeInfinite SA c (faltingsHodgeFD_place X (F v) c hc) r,
        mul_zero]
    have hprime : ∀ q, φ (Finsupp.single q 1, 0) =
        Real.log (Ideal.absNorm v.asIdeal : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim q := by
      intro q
      change I.pair (F v).fibre (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q) = _
      by_cases hq : (X.C₀.f q.1).asIdeal = ⊥
      · exact hhor v q hq
      rw [RR.primeGenericDegree_vertical X.C₀ X.regular X.dim q hq, mul_zero, I.symm]
      -- `(q, F_v) = Σ_c a_c (q, c)`
      have hexp : I.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q) (F v).fibre =
          ∑ c ∈ (F v).components, (F v).multiplicity c *
            I.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q)
              (finitePrime (RR.Prime X.C₀) (InfinitePlace K) c) := by
        rw [I.symm, faltingsHodgeFD_pair_fibre N X]
        exact Finset.sum_congr rfl fun c _ => by rw [I.symm]
      rw [hexp]
      by_cases hqv : (X.C₀.f q.1).asIdeal = v.asIdeal
      · have hqc : q ∈ (F v).components := ((F v).mem_components q).mpr hqv
        have hrow := faltingsHodge_fibreMatrix_row_zero SA (F v) ⟨q, hqc⟩
        unfold faltingsHodgeFibreMatrix FaltingsHodgeFullFibreInput.mult at hrow
        rw [← hrow, ← Finset.sum_coe_sort (F v).components]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      · refine Finset.sum_eq_zero fun c hc => ?_
        rw [show I.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) q)
            (finitePrime (RR.Prime X.C₀) (InfinitePlace K) c) = 0 from
          faltingsHodge_pair_vertical_distinct_places SA q c hq
            (faltingsHodgeFD_place X (F v) c hc)
            (by rw [((F v).mem_components c).mp hc]; exact hqv), mul_zero]
    exact ArithCoh.Deligne.FRR.frrHFD_of_primes φ (RR.primeGenericDegree X.C₀ X.regular X.dim)
      _ hprime hinf D

/-! ### Failure of the row for an arbitrary fibre input -/

/-- The fibre input with doubled multiplicities (same components). -/
def faltingsHodgeFullFibreInput_double {v : HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) :
    FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v where
  components := F.components
  mem_components := F.mem_components
  multiplicity := fun c => 2 * F.multiplicity c
  multiplicity_pos := fun c hc => Nat.mul_pos two_pos (F.multiplicity_pos c hc)
  restrictionDegree_zero := by
    intro c hc hmem
    have h0 := F.restrictionDegree_zero c hc hmem
    rw [RR.actualRRNativeRestrictionDegree_divisorSheaf] at h0 ⊢
    have hd : (faltingsHodgeFibreDivisor X.C₀ F.components (fun c => 2 * F.multiplicity c)).1 =
        (2 : ℤ) • (faltingsHodgeFibreDivisor X.C₀ F.components F.multiplicity).1 := by
      simp [faltingsHodgeFibreDivisor, Finset.smul_sum, Finsupp.smul_single]
    rw [hd, Finsupp.sum_smul_index' (fun q => by simp)]
    simp only [smul_eq_mul, mul_assoc]
    rw [Finsupp.sum, ← Finset.mul_sum]
    rw [Finsupp.sum] at h0
    rw [h0, mul_zero]

theorem faltingsHodgeFullFibreInput_double_fibre {v : HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) :
    (faltingsHodgeFullFibreInput_double X F).fibre = (2 : ℤ) • F.fibre := by
  refine Prod.ext ?_ ?_
  · simp [faltingsHodgeFullFibreInput_double, faltingsHodgeFibreDivisor, Finset.smul_sum,
      Finsupp.smul_single]
  · simp [faltingsHodgeFullFibreInput_double, faltingsHodgeFibreDivisor]

/-- `deg K = 2g − 2` from `FaltingsModuliHasGenus`. -/
theorem faltingsHodgeFD_canonical_degree (hgen : FaltingsModuliHasGenus N X g) :
    faltingsHodgeDeg X (frrCanonicalOmegaRel X.C X.regular X.dim) = 2 * (g : ℝ) - 2 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h := hgen w
  have hr := ArakelovPairingSpec.actual_fibre_right X.C₀ X.regular X.dim X.smooth (N.P K X)
    (N.A K X) X.connected (frrCanonicalOmegaRel X.C X.regular X.dim) w 1
  have hw : (0 : ℝ) < w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  have h2 := hr.symm.trans h
  rw [one_mul] at h2
  exact mul_left_cancel₀ hw.ne' h2

/-- **`FaltingsHodgeFibreDegree` is false for an arbitrary fibre input**: it fails for `F` or for
its double, as soon as `g ≠ 1`. -/
theorem faltingsHodgeFibreDegree_not_double (hgen : FaltingsModuliHasGenus N X g) (hg : g ≠ 1)
    (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v) :
    ¬ (FaltingsHodgeFibreDegree N X F ∧
      FaltingsHodgeFibreDegree N X (fun v => faltingsHodgeFullFibreInput_double X (F v))) := by
  rintro ⟨h, h'⟩
  obtain ⟨v⟩ := ArithCoh.Deligne.FRR.frrHFD_nonempty_place K
  have hL : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
  have hdeg := ArithCoh.Deligne.FRR.frrHFD_not_both
    (fun D => (faltingsModuliPairing N X).pair (F v).fibre D)
    (fun D => (faltingsModuliPairing N X).pair (faltingsHodgeFullFibreInput_double X (F v)).fibre D)
    (faltingsHodgeDeg X) _ hL
    (fun D => by
      simp only
      rw [faltingsHodgeFullFibreInput_double_fibre X (F v)]
      let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (fun a => (faltingsModuliPairing N X).pair a D)
        (fun a b => (faltingsModuliPairing N X).add_left a b D)
      change φ ((2 : ℤ) • (F v).fibre) = 2 * φ (F v).fibre
      rw [map_zsmul, zsmul_eq_mul]; norm_num)
    (h v) (h' v) (frrCanonicalOmegaRel X.C X.regular X.dim)
  rw [faltingsHodgeFD_canonical_degree N X hgen] at hdeg
  exact hg (by exact_mod_cast (by linarith : (g : ℝ) = 1))

end ArithCoh.Faltings.HodgeIndex
