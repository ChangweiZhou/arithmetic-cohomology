import RequestProject.Deligne.Noether.N12Content
import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket

/-! # N12: the per-curve statement at free λ-fields

`N12PerCurve` depends on the line only through its lattice and metric (`n12PerCurve_congr`).
`n12MumfordLine` is the consumer's `faltingsMumfordLine` body `(λ₁^{⊗13}).tensor λ₂.dual`.

* `n12PerCurve_nodeLine`: the node line `O(Σ n_v v)` with metric `exp(d)` satisfies the
  condition with `s = 1`, `c = 0`, whenever `n` has finite support.
* `n12PerCurve_freeLambda_iff`: with `λ₁ = 𝟙` and `λ₂ = n12FreeLambda2 n d` (the dual node
  line), the condition holds iff `n` has finite support. So at λ-fields chosen from `(n, d)` the
  row says nothing about `δ` and nothing about Mumford's isomorphism: its content lies entirely
  in the definition of the canonical λ-lines (Theorem-1 metrized Hodge determinants), which the
  consumer's `FaltingsModuliNormalization` leaves as free slots.
-/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K]

/-- The condition depends only on the lattice and the metric. -/
theorem n12PerCurve_congr {L L' : MetrizedFractionalLine K} (hl : L.lattice = L'.lattice)
    (hm : ∀ w, L.logMetric w = L'.logMetric w) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) (c : ℝ) : N12PerCurve L n d c ↔ N12PerCurve L' n d c := by
  unfold N12PerCurve n12SectionOrd n12SectionLogNorm
  simp_rw [hl, hm]


/-- `O(Σ n_v v)` with metric `exp(d)`: the target metrized line of N12 at `c = 0`. -/
def n12NodeLine (n : HeightOneSpectrum (𝓞 K) → ℕ) (d : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K where
  lattice := (n12NodeIdeal n)⁻¹
  lattice_ne_zero := inv_ne_zero (n12NodeIdeal_ne_zero n)
  logMetric w := -d w

/-- The node line satisfies the condition with `s = 1`, `c = 0`. -/
theorem n12PerCurve_nodeLine {n : HeightOneSpectrum (𝓞 K) → ℕ}
    (hn : (Function.support n).Finite) (d : InfinitePlace K → ℝ) :
    N12PerCurve (n12NodeLine n d) n d 0 := by
  refine (n12PerCurve_iff _ n d 0).mpr ⟨hn, 1, one_ne_zero, ?_, fun w => ?_⟩
  · simp only [n12NodeLine, FractionalIdeal.spanSingleton_one, one_mul]
  · simp only [n12NodeLine, map_one, Real.log_one]
    ring

/-- The Mumford line `λ₁^{⊗13} ⊗ λ₂^∨` (the consumer's `faltingsMumfordLine`, same body). -/
def n12MumfordLine (lam1 lam2 : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (lam1.tensorPower 13).tensor lam2.dual

/-- `𝟙^{⊗k}` has lattice `1` and metric `0`. -/
theorem n12_tensorPower_unit (k : ℕ) :
    ((MetrizedFractionalLine.unit : MetrizedFractionalLine K).tensorPower k).lattice = 1 ∧
      ∀ w, ((MetrizedFractionalLine.unit : MetrizedFractionalLine K).tensorPower k).logMetric
        w = 0 := by
  induction k with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    refine ⟨?_, fun w => ?_⟩
    · change _ * _ = _
      rw [ih.1]
      exact one_mul 1
    · change _ + _ = _
      rw [ih.2 w]
      exact add_zero 0

/-- `𝟙^{⊗13} ⊗ T^{∨∨}` has the lattice and metric of `T`. -/
theorem n12PerCurve_mumford_unit_dual (T : MetrizedFractionalLine K)
    (n : HeightOneSpectrum (𝓞 K) → ℕ) (d : InfinitePlace K → ℝ) (c : ℝ) :
    N12PerCurve (n12MumfordLine MetrizedFractionalLine.unit T.dual) n d c ↔
      N12PerCurve T n d c := by
  refine n12PerCurve_congr ?_ (fun w => ?_) n d c
  · change _ * (T.lattice⁻¹)⁻¹ = _
    rw [(n12_tensorPower_unit 13).1, inv_inv, one_mul]
  · change _ + -(-T.logMetric w) = _
    rw [(n12_tensorPower_unit 13).2 w, neg_neg, zero_add]

open scoped Classical in
/-- **Free λ-fields.** The second λ-line chosen so that the Mumford line IS the node line. -/
def n12FreeLambda2 (n : HeightOneSpectrum (𝓞 K) → ℕ) (d : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K :=
  if (Function.support n).Finite then (n12NodeLine n d).dual else MetrizedFractionalLine.unit

/-- **The statement is trivial at free λ-fields.** With `λ₁ = 𝟙` and `λ₂ = n12FreeLambda2`,
the per-curve N12 condition (with `c = 0`) holds iff the node count has finite support. -/
theorem n12PerCurve_freeLambda_iff (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) :
    N12PerCurve (n12MumfordLine MetrizedFractionalLine.unit (n12FreeLambda2 n d)) n d 0 ↔
      (Function.support n).Finite := by
  refine ⟨n12PerCurve_support_finite, fun hn => ?_⟩
  have h : n12FreeLambda2 n d = (n12NodeLine n d).dual := if_pos hn
  rw [h, n12PerCurve_mumford_unit_dual]
  exact n12PerCurve_nodeLine hn d

end ArithCoh.Deligne.Noether
