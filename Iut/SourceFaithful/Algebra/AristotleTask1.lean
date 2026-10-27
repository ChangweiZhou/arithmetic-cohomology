import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Gate A, Task 1: pinned theta convention, quotient multiplier, normalized family

Pinned convention (no other theta choice is used):

* `theta q v = ∑' n : ℤ, q ^ (n (n+1) / 2) * v ^ n`,
* `thetaOdd q v = v * theta q (-v^2)`,
* `H u = thetaOdd q (u ^ N)`, `D u = theta c (-u)`, `q = c ^ (2N)`,
* `P u = H u ^ 2 / (u ^ (2N) * D u ^ (4N))`.

Everything here is over an arbitrary Hausdorff topological field; the functional equations are
consequences of `tsum` reindexing and hold *without* any summability hypothesis (an
unsummable `tsum` is `0` on both sides).  In the intended application `K` is a complete
ultrametric field of characteristic `0` and the series converge for `0 < |q| < 1`.

* `theta_shift` : `θ_q(q v) = (q v)⁻¹ θ_q(v)`.
* `H_shift` : `H(c u) = (-c^(-N)) u^(-2N) H(u)`;  `D_shift` : `D(c u) = (-c⁻¹) u⁻¹ D(u)`.
* `P_shift` : **`P(c u) = P(u)`** — the multiplier of `P` is `1` (correcting the earlier report).
* `P_eq_hfun_sq`, `hfun_shift` : `P = h²` with `h = H/(u^N D^(2N))` and `h(c u) = -h(u)`
  (Task 1d: the square root of `P` lives on the sign line, not on `E_c`).
* `conv_recurrence` : the convolution `d = a * a` has recurrence `A² d_(j+4N) = c^j d_j`.
* `normalized_hasSum`, `normalized_recurrence` : `e_j = d_(j+2N)` is globally summable with
  `∑ e_j u^j = u^(-2N) H(u)^2` and `c^(-4N) e_(j+4N) = c^j e_j`.
* `P_eq_poly` : application of the (externally checked, here hypothesised as a black-box
  theorem statement `SpanTheorem`) coordinate-span theorem to the constructed family `e`.
-/



namespace GateAKernels.Task1

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

/-- Pinned theta: `θ_q(v) = ∑_{n ∈ ℤ} q^(n(n+1)/2) v^n`. -/
noncomputable def theta (q v : K) : K := ∑' n : ℤ, q ^ (n * (n + 1) / 2) * v ^ n

/-- Pinned odd theta: `θodd_q(v) = v θ_q(-v²)`. -/
noncomputable def thetaOdd (q v : K) : K := v * theta q (-v ^ 2)

/-- `H(u) = θodd_q(u^N)`. -/
noncomputable def Hfun (q : K) (N : ℕ) (u : K) : K := thetaOdd q (u ^ N)

/-- `D(u) = θ_c(-u)`. -/
noncomputable def Dfun (c u : K) : K := theta c (-u)

/-- `P(u) = H(u)² / (u^(2N) D(u)^(4N))`. -/
noncomputable def Pfun (c q : K) (N : ℕ) (u : K) : K :=
  Hfun q N u ^ 2 / (u ^ (2 * N) * Dfun c u ^ (4 * N))

/-- Exponent bookkeeping: `(n+1)(n+2)/2 = n(n+1)/2 + (n+1)`. -/
theorem tri_succ (n : ℤ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]

/-- **Pinned functional equation** `θ_q(q v) = (q v)⁻¹ θ_q(v)`. -/
theorem theta_shift (q v : K) (hq : q ≠ 0) (hv : v ≠ 0) :
    theta q (q * v) = (q * v)⁻¹ * theta q v := by
  unfold theta
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  rw [tri_succ, zpow_add₀ hq, zpow_add₀ hv, mul_zpow, zpow_one, zpow_add_one₀ hq]
  field_simp

/-- `H(c u) = (-c^(-N)) u^(-2N) H(u)` when `c^(2N) = q`. -/
theorem H_shift (c q : K) (N : ℕ) (hc : c ≠ 0) (hcq : c ^ (2 * N) = q) (u : K) (hu : u ≠ 0) :
    Hfun q N (c * u) = (-(c ^ N)⁻¹) * (u ^ (2 * N))⁻¹ * Hfun q N u := by
  have hq : q ≠ 0 := hcq ▸ pow_ne_zero _ hc
  unfold Hfun thetaOdd
  have e : -((c * u) ^ N) ^ 2 = q * (-(u ^ N) ^ 2) := by
    rw [← hcq]; ring
  rw [e, theta_shift q _ hq (by simp [hu])]
  rw [← hcq]
  field_simp
  ring

/-- `D(c u) = (-c⁻¹) u⁻¹ D(u)`. -/
theorem D_shift (c u : K) (hc : c ≠ 0) (hu : u ≠ 0) :
    Dfun c (c * u) = (-c⁻¹) * u⁻¹ * Dfun c u := by
  unfold Dfun
  rw [show -(c * u) = c * (-u) by ring, theta_shift c _ hc (neg_ne_zero.mpr hu)]
  field_simp

/-- **Task 1a.** With the pinned convention, `P(c u) = P(u)`: the quotient multiplier is `1`. -/
theorem P_shift (c q : K) (N : ℕ) (hc : c ≠ 0) (hcq : c ^ (2 * N) = q) (u : K) (hu : u ≠ 0) :
    Pfun c q N (c * u) = Pfun c q N u := by
  unfold Pfun
  rw [H_shift c q N hc hcq u hu, D_shift c u hc hu]
  by_cases hD : Dfun c u = 0
  · simp [hD]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · simp [zero_pow (by omega : 4 * N ≠ 0)]
  · have key : (-c⁻¹ * u⁻¹ * Dfun c u) ^ (4 * N)
        = (c ^ (4 * N))⁻¹ * (u ^ (4 * N))⁻¹ * Dfun c u ^ (4 * N) := by
      rw [show (-c⁻¹ * u⁻¹ * Dfun c u) = -(c⁻¹ * u⁻¹ * Dfun c u) by ring,
        Even.neg_pow ⟨2 * N, by ring⟩]
      simp [mul_pow, inv_pow]
    rw [key]
    field_simp
    ring

/-- The square root `h(u) = H(u) / (u^N D(u)^(2N))` of `P` (so `P = h²`). -/
noncomputable def hfun (c q : K) (N : ℕ) (u : K) : K := Hfun q N u / (u ^ N * Dfun c u ^ (2 * N))

omit [IsTopologicalRing K] [T2Space K] in
theorem P_eq_hfun_sq (c q : K) (N : ℕ) (u : K) : Pfun c q N u = hfun c q N u ^ 2 := by
  unfold Pfun hfun; rw [div_pow]; ring

/-- **Task 1d (sign line).** `h(c u) = -h(u)`: the square root of `P` is anti-invariant under
`u ↦ c u` (it is invariant only under `u ↦ c² u`). -/
theorem hfun_shift (c q : K) (N : ℕ) (hc : c ≠ 0) (hcq : c ^ (2 * N) = q) (u : K) (hu : u ≠ 0) :
    hfun c q N (c * u) = -hfun c q N u := by
  unfold hfun
  rw [H_shift c q N hc hcq u hu, D_shift c u hc hu]
  have key : (-c⁻¹ * u⁻¹ * Dfun c u) ^ (2 * N)
      = (c ^ (2 * N))⁻¹ * (u ^ (2 * N))⁻¹ * Dfun c u ^ (2 * N) := by
    rw [show (-c⁻¹ * u⁻¹ * Dfun c u) = -(c⁻¹ * u⁻¹ * Dfun c u) by ring,
      Even.neg_pow ⟨N, by ring⟩]
    simp [mul_pow, inv_pow]
  rw [key]
  by_cases hD : Dfun c u = 0
  · rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · simp [hD, zero_pow (by omega : 2 * N ≠ 0)]
  · field_simp
    ring

/-! ## Task 1b: coefficient construction -/

/-- Convolution square `d_j = ∑_i a_i a_(j-i)`. -/
noncomputable def convSq (a : ℤ → K) (j : ℤ) : K := ∑' i : ℤ, a i * a (j - i)

/-- Recurrence of the convolution square: from `A a_(j+2N) = c^j a_j` get
`A² d_(j+4N) = c^j d_j` (no summability needed). -/
theorem conv_recurrence (a : ℤ → K) (A c : K) (N : ℕ) (hc : c ≠ 0)
    (ha : ∀ j, A * a (j + 2 * N) = c ^ j * a j) (j : ℤ) :
    A ^ 2 * convSq a (j + 4 * N) = c ^ j * convSq a j := by
  unfold convSq
  rw [← tsum_mul_left, ← tsum_mul_left, ← (Equiv.addRight ((2 * N : ℕ) : ℤ)).tsum_eq]
  congr 1
  funext i
  simp only [Equiv.coe_addRight]
  have h1 := ha i
  have h2 := ha (j - i)
  push_cast at *
  have e : j + 4 * N - (i + 2 * N) = j - i + 2 * N := by ring
  rw [e]
  calc A ^ 2 * (a (i + 2 * N) * a (j - i + 2 * N))
      = (A * a (i + 2 * N)) * (A * a (j - i + 2 * N)) := by ring
    _ = (c ^ i * a i) * (c ^ (j - i) * a (j - i)) := by rw [h1, h2]
    _ = c ^ j * (a i * a (j - i)) := by
        rw [show j = i + (j - i) by ring, zpow_add₀ hc]; ring_nf

/-- The normalized family `e_j = d_(j+2N)`. -/
def normalized (d : ℤ → K) (N : ℕ) (j : ℤ) : K := d (j + 2 * N)

omit [T2Space K] in
/-- **Task 1b (value).** If `∑ d_j u^j = H(u)²`, then `∑ e_j u^j = u^(-2N) H(u)²`. -/
theorem normalized_hasSum (d : ℤ → K) (N : ℕ) (u S : K) (hu : u ≠ 0)
    (hd : HasSum (fun j : ℤ => d j * u ^ j) S) :
    HasSum (fun j : ℤ => normalized d N j * u ^ j) ((u ^ (2 * N))⁻¹ * S) := by
  have h := (hd.mul_left ((u ^ (2 * N))⁻¹))
  rw [← (Equiv.addRight ((2 * N : ℕ) : ℤ)).hasSum_iff] at h
  convert! h using 1
  funext j
  simp only [Function.comp_apply, Equiv.coe_addRight, normalized]
  push_cast
  rw [zpow_add₀ hu]
  field_simp
  norm_cast

omit [T2Space K] in
/-- **Task 1b (summability).** Global summability transfers to `e`. -/
theorem normalized_summable (d : ℤ → K) (N : ℕ) (u : K) (hu : u ≠ 0)
    (hd : Summable (fun j : ℤ => d j * u ^ j)) :
    Summable (fun j : ℤ => normalized d N j * u ^ j) :=
  (normalized_hasSum d N u _ hu hd.hasSum).summable

omit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] in
/-- **Task 1b (recurrence).** From `A² d_(j+4N) = c^j d_j` with `A = -c^(-N)` get
`c^(-4N) e_(j+4N) = c^j e_j`. -/
theorem normalized_recurrence (d : ℤ → K) (c : K) (N : ℕ) (hc : c ≠ 0)
    (hd : ∀ j, (-(c ^ N)⁻¹) ^ 2 * d (j + 4 * N) = c ^ j * d j) (j : ℤ) :
    (c ^ (4 * N))⁻¹ * normalized d N (j + 4 * N) = c ^ j * normalized d N j := by
  unfold normalized
  have h := hd (j + 2 * N)
  rw [show j + 2 * N + 4 * N = j + 4 * N + 2 * N by ring, zpow_add₀ hc] at h
  have h2 : (c ^ (4 * N))⁻¹ * d (j + 4 * N + 2 * N)
      = (c ^ (2 * N))⁻¹ * ((-(c ^ N)⁻¹) ^ 2 * d (j + 4 * N + 2 * N)) := by
    field_simp; ring
  rw [h2, h]
  have : (c : K) ^ ((2 * N : ℕ) : ℤ) = c ^ (2 * N) := zpow_natCast _ _
  push_cast at this
  rw [this]
  field_simp

/-! ## Task 1c: application of the coordinate-span theorem -/

/-- Statement of the externally checked coordinate-span theorem, for given Tate coordinate
functions `X Y`: every globally summable weight-`k` family with multiplier `((-c)⁻¹)^k`
(`k > 0`) has value divided by `D^k` equal to a polynomial in `X, Y` off `c^ℤ`.
This is a *statement*, used only as a hypothesis standing for that already-proved theorem. -/
def SpanTheorem (c : K) (X Y : K → K) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ f : ℤ → K, (∀ u : K, u ≠ 0 → Summable (fun j : ℤ => f j * u ^ j)) →
    (∀ j : ℤ, ((-c)⁻¹) ^ k * f (j + k) = c ^ j * f j) →
    ∃ F : MvPolynomial (Fin 2) K, ∀ u : K, u ≠ 0 → (∀ n : ℤ, u ≠ c ^ n) →
      (∑' j : ℤ, f j * u ^ j) / Dfun c u ^ k = MvPolynomial.eval ![X u, Y u] F

/-- **Task 1c.** Applying the span theorem to the constructed family `e = normalized d N`
gives an actual polynomial `F` with `P(u) = F(X_c(u), Y_c(u))` on the off-orbit domain. -/
theorem P_eq_poly (c q : K) (N : ℕ) (hN : 0 < N) (hc : c ≠ 0) (X Y : K → K)
    (hspan : SpanTheorem c X Y) (d : ℤ → K)
    (hd : ∀ u : K, u ≠ 0 → HasSum (fun j : ℤ => d j * u ^ j) (Hfun q N u ^ 2))
    (hrec : ∀ j, (-(c ^ N)⁻¹) ^ 2 * d (j + 4 * N) = c ^ j * d j) :
    ∃ F : MvPolynomial (Fin 2) K, ∀ u : K, u ≠ 0 → (∀ n : ℤ, u ≠ c ^ n) →
      Pfun c q N u = MvPolynomial.eval ![X u, Y u] F := by
  obtain ⟨F, hF⟩ := hspan (4 * N) (by omega) (normalized d N)
    (fun u hu => normalized_summable d N u hu (hd u hu).summable)
    (fun j => by
      have h := normalized_recurrence d c N hc hrec j
      push_cast
      rw [inv_pow, neg_pow, ← h]
      have : (-1 : K) ^ (4 * N) = 1 := by rw [pow_mul]; norm_num
      rw [this, one_mul])
  refine ⟨F, fun u hu hoff => ?_⟩
  rw [← hF u hu hoff, (normalized_hasSum d N u _ hu (hd u hu)).tsum_eq, Pfun]
  field_simp

/-- **Task 1b+1c from the coefficient level.** For a coefficient family `a` with
`A a_(j+2N) = c^j a_j`, `A = -c^(-N)`, whose convolution square represents `H²` (the locally
checked convolution theorem), the polynomial evaluation formula for `P` holds; the recurrence
of `d = a * a` is derived here, not assumed. -/
theorem P_eq_poly_of_coeff (c q : K) (N : ℕ) (hN : 0 < N) (hc : c ≠ 0) (X Y : K → K)
    (hspan : SpanTheorem c X Y) (a : ℤ → K)
    (ha : ∀ j, (-(c ^ N)⁻¹) * a (j + 2 * N) = c ^ j * a j)
    (hd : ∀ u : K, u ≠ 0 → HasSum (fun j : ℤ => convSq a j * u ^ j) (Hfun q N u ^ 2)) :
    ∃ F : MvPolynomial (Fin 2) K, ∀ u : K, u ≠ 0 → (∀ n : ℤ, u ≠ c ^ n) →
      Pfun c q N u = MvPolynomial.eval ![X u, Y u] F :=
  P_eq_poly c q N hN hc X Y hspan (convSq a) hd (conv_recurrence a _ c N hc ha)

end GateAKernels.Task1

#print axioms GateAKernels.Task1.tri_succ
#print axioms GateAKernels.Task1.theta_shift
#print axioms GateAKernels.Task1.H_shift
#print axioms GateAKernels.Task1.D_shift
#print axioms GateAKernels.Task1.P_shift
#print axioms GateAKernels.Task1.P_eq_hfun_sq
#print axioms GateAKernels.Task1.hfun_shift
#print axioms GateAKernels.Task1.conv_recurrence
#print axioms GateAKernels.Task1.normalized_hasSum
#print axioms GateAKernels.Task1.normalized_summable
#print axioms GateAKernels.Task1.normalized_recurrence
#print axioms GateAKernels.Task1.P_eq_poly
#print axioms GateAKernels.Task1.P_eq_poly_of_coeff
