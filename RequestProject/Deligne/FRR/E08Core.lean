import RequestProject.Faltings.RRVariation

/-! # E08 (Theorem 7(a)), the intersection-theoretic core (worker wF1)

Over any `AdditiveIntersection` (the structure FRR's `faltingsModuliPairing` and
`ArakelovPairingSpec` extend; `RequestProject/Faltings/RRVariation.lean` is byte-identical on both
branches):

* `frrE08_pair_sum_left`: `(Σ zᵢ eᵢ, K) = Σ zᵢ (eᵢ, K)`.
* **Step (i)** `frrE08_component_orthogonal`: if the fibre `F_v = Σ_{i∈s} aᵢ Cᵢ` (`aᵢ > 0`) has
  `(F_v, K) = 0` and every component has `(Cᵢ, K) ≥ 0` (FRR's numerical minimality
  `FaltingsModuliMinimal`), then `(Cᵢ, K) = 0` for every component.
* **E08** `frrE08_self_pair_zero`: if `K = P + V + W` with `(K, P) = 0` (P principal, M5b),
  `V = Σ_{j∈t} zⱼ Cⱼ` vertical, each `Cⱼ` a component of some fibre as in step (i), and `(K, W) = 0`
  (W = Σ c_w F_w, `fibre_right` with `deg K_K = 2g − 2 = 0`), then `(K, K) = 0`.

The inputs `(F_v, K) = (2g − 2)·log q_v = 0`, the decomposition `K = div f + V + Σ c_w F_w` (A02),
and `(K, div f) = 0` (M5b) are hypotheses of the statements here and stay OPEN on the FRR side.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Deligne.FRR

open ArithCoh.Faltings

variable {Dv : Type*} [AddCommGroup Dv] (I : AdditiveIntersection Dv)

/-- Pairing against `K` on the left, as an additive map. -/
def frrE08PairLeft (K : Dv) : Dv →+ ℝ :=
  AddMonoidHom.mk' (fun a => I.pair a K) (fun a b => I.add_left a b K)

/-- `(Σ zᵢ eᵢ, K) = Σ zᵢ (eᵢ, K)`. -/
theorem frrE08_pair_sum_left {ι : Type*} (s : Finset ι) (z : ι → ℤ) (e : ι → Dv) (K : Dv) :
    I.pair (∑ i ∈ s, z i • e i) K = ∑ i ∈ s, (z i : ℝ) * I.pair (e i) K := by
  change frrE08PairLeft I K (∑ i ∈ s, z i • e i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  rfl

/-- **Step (i): every fibre component is orthogonal to `K`.** -/
theorem frrE08_component_orthogonal {ι : Type*} (s : Finset ι) (a : ι → ℕ) (e : ι → Dv)
    (K : Dv) (hpos : ∀ i ∈ s, 0 < a i) (hmin : ∀ i ∈ s, 0 ≤ I.pair (e i) K)
    (hF : I.pair (∑ i ∈ s, (a i : ℤ) • e i) K = 0) : ∀ i ∈ s, I.pair (e i) K = 0 := by
  rw [frrE08_pair_sum_left] at hF
  have hnn : ∀ i ∈ s, 0 ≤ ((a i : ℤ) : ℝ) * I.pair (e i) K := fun i hi =>
    mul_nonneg (by exact_mod_cast (hpos i hi).le) (hmin i hi)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hF
  intro i hi
  have ha : ((a i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (hpos i hi).ne'
  exact (mul_eq_zero.mp (h0 i hi)).resolve_left ha

/-- **E08: `(K, K) = 0`** from the decomposition `K = P + V + W` (see the module docstring). -/
theorem frrE08_self_pair_zero {ι : Type*} (e : ι → Dv) (K P W : Dv) (t : Finset ι) (z : ι → ℤ)
    (hK : K = P + ∑ j ∈ t, z j • e j + W) (hP : I.pair K P = 0) (hW : I.pair K W = 0)
    (hfib : ∀ j ∈ t, ∃ (s : Finset ι) (a : ι → ℕ), j ∈ s ∧ (∀ i ∈ s, 0 < a i) ∧
      (∀ i ∈ s, 0 ≤ I.pair (e i) K) ∧ I.pair (∑ i ∈ s, (a i : ℤ) • e i) K = 0) :
    I.pair K K = 0 := by
  have hV : ∀ j ∈ t, I.pair (e j) K = 0 := by
    intro j hj
    obtain ⟨s, a, hjs, hpos, hmin, hF⟩ := hfib j hj
    exact frrE08_component_orthogonal I s a e K hpos hmin hF j hjs
  have hVK : I.pair (∑ j ∈ t, z j • e j) K = 0 := by
    rw [frrE08_pair_sum_left]
    exact Finset.sum_eq_zero fun j hj => by rw [hV j hj, mul_zero]
  have hKK : I.pair K K = I.pair K (P + ∑ j ∈ t, z j • e j + W) := congrArg (I.pair K) hK
  rw [hKK, I.add_right, I.add_right, hP, hW, I.symm, hVK]
  ring

end ArithCoh.Deligne.FRR
