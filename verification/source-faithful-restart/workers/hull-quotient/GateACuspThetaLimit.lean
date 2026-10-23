import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gate A3: the adic limit of the truncated cusp theta product

Abstract adic algebra for the passage `n → ∞` left open in `GateACuspLocalEquation`.

Let `A` be `J`-adically complete (the completed node ring) and `B` be `J'`-adically complete
(the completed overlap ring). Let `f g : A →+* B` be the two restriction maps of one node to
an overlap (forward and inversion/backward branch), with node coordinates `x y`, parameter
`ρ ∈ J`, and overlap coordinate `t ∈ Bˣ`, satisfying the original node relations

  `f x = t`, `f y = ρ t⁻¹`, `g x = ρ t`, `g y = t⁻¹`.

For `0 < M` this module
* constructs the infinite theta correction `∏_{k ≥ 1} (1 - ρ^{kM} x^M)(1 - ρ^{kM} y^M)` as the
  unique `J`-adic limit of the partial products (`thetaCorrection`, `thetaCorrection_spec`,
  `thetaCorrection_unique`) and shows it is a unit of `A` (`thetaCorrection_isUnit`);
* defines the cusp theta section `cuspTheta = (x^M - 1)(y^M - 1) · thetaCorrection`;
* proves its EXACT transition law across the node (`cuspTheta_transition`):

  `f (cuspTheta) = - t^M * g (cuspTheta)`.

So the overlap units `(1 - ρ^M t^{±M})` and the truncation errors of the Laurent identity
disappear in the limit; no error term remains.

SCOPE: pure adic algebra. The specialization to the actual original node/overlap rings is a
separate module. Identification with EtTh's `s1`/`L_N` is not claimed here.
-/

noncomputable section

namespace Iut.SourceFaithful.GateACuspThetaLimit

section Limit

variable {A : Type*} [CommRing A] (J : Ideal A)

/-- Successive differences in `J^(n+1)` give the Cauchy condition. -/
theorem sub_mem_pow_of_succ (p : ℕ → A) (hp : ∀ n, p (n + 1) - p n ∈ J ^ (n + 1))
    {m n : ℕ} (hmn : m ≤ n) : p n - p m ∈ J ^ m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 : p (n + 1) - p n ∈ J ^ m :=
      Ideal.pow_le_pow_right (by omega) (hp n)
    have := Ideal.add_mem _ h1 ih
    simpa using this

theorem exists_limit [IsPrecomplete J A] (p : ℕ → A)
    (hp : ∀ n, p (n + 1) - p n ∈ J ^ (n + 1)) :
    ∃ L : A, ∀ n, p n - L ∈ J ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := J) (M := A) inferInstance
    (f := p) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      rw [← neg_sub]
      exact Submodule.neg_mem _ (sub_mem_pow_of_succ J p hp hmn))
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this

theorem eq_of_forall_sub_mem [IsHausdorff J A] {a b : A} (h : ∀ n, a - b ∈ J ^ n) :
    a = b := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus (I := J) inferInstance
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact h n

theorem isUnit_one_sub [IsAdicComplete J A] {a : A} (ha : a ∈ J) : IsUnit (1 - a) := by
  have h := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot J ha) (-1)
  simpa [sub_eq_add_neg, add_comm] using h

theorem isUnit_of_sub_one_mem [IsAdicComplete J A] {a : A} (ha : a - 1 ∈ J) : IsUnit a := by
  have := isUnit_one_sub J (Submodule.neg_mem _ ha)
  simpa using this

end Limit

section Theta

variable {A : Type*} [CommRing A] (J : Ideal A) (x y ρ : A) (M : ℕ)

/-- The `k`-th theta factor `(1 - ρ^{kM} x^M)(1 - ρ^{kM} y^M)`. -/
def thetaFactor (k : ℕ) : A :=
  (1 - ρ ^ (k * M) * x ^ M) * (1 - ρ ^ (k * M) * y ^ M)

/-- The truncated correction `∏_{k=1}^n`. -/
def partialCorrection (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, thetaFactor x y ρ M (k + 1)

/-- The polynomial cusp equation `(x^M - 1)(y^M - 1)`. -/
def cuspPoly : A := (x ^ M - 1) * (y ^ M - 1)

variable {M}

theorem rho_pow_mem (hρ : ρ ∈ J) (hM : 0 < M) (k : ℕ) : ρ ^ (k * M) ∈ J ^ k := by
  have h := Ideal.pow_mem_pow hρ (k * M)
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right k hM) h

theorem thetaFactor_sub_one_mem (hρ : ρ ∈ J) (hM : 0 < M) (k : ℕ) :
    thetaFactor x y ρ M k - 1 ∈ J ^ k := by
  have hr := rho_pow_mem J ρ hρ hM k
  have : thetaFactor x y ρ M k - 1 =
      ρ ^ (k * M) * (ρ ^ (k * M) * x ^ M * y ^ M - x ^ M - y ^ M) := by
    simp only [thetaFactor]; ring
  rw [this]
  exact Ideal.mul_mem_right _ _ hr

theorem partialCorrection_succ_sub_mem (hρ : ρ ∈ J) (hM : 0 < M) (n : ℕ) :
    partialCorrection x y ρ M (n + 1) - partialCorrection x y ρ M n ∈ J ^ (n + 1) := by
  have : partialCorrection x y ρ M (n + 1) - partialCorrection x y ρ M n =
      partialCorrection x y ρ M n * (thetaFactor x y ρ M (n + 1) - 1) := by
    simp only [partialCorrection, Finset.prod_range_succ]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (thetaFactor_sub_one_mem J x y ρ hρ hM (n + 1))

variable [IsAdicComplete J A]

/-- The infinite theta correction `∏_{k≥1} (1 - ρ^{kM} x^M)(1 - ρ^{kM} y^M)`, the `J`-adic
limit of the partial products. -/
def thetaCorrection (hρ : ρ ∈ J) (hM : 0 < M) : A :=
  Classical.choose (exists_limit J (partialCorrection x y ρ M)
    (partialCorrection_succ_sub_mem J x y ρ hρ hM))

theorem thetaCorrection_spec (hρ : ρ ∈ J) (hM : 0 < M) (n : ℕ) :
    partialCorrection x y ρ M n - thetaCorrection J x y ρ hρ hM ∈ J ^ n :=
  Classical.choose_spec (exists_limit J (partialCorrection x y ρ M)
    (partialCorrection_succ_sub_mem J x y ρ hρ hM)) n

/-- The limit is unique: any `J`-adic limit of the partial products is `thetaCorrection`. -/
theorem thetaCorrection_unique (hρ : ρ ∈ J) (hM : 0 < M) {L : A}
    (hL : ∀ n, partialCorrection x y ρ M n - L ∈ J ^ n) :
    L = thetaCorrection J x y ρ hρ hM := by
  apply eq_of_forall_sub_mem J
  intro n
  have := Ideal.sub_mem _ (thetaCorrection_spec J x y ρ hρ hM n) (hL n)
  simpa using this

/-- The theta correction is a unit of the complete node ring. -/
theorem thetaCorrection_isUnit (hρ : ρ ∈ J) (hM : 0 < M) :
    IsUnit (thetaCorrection J x y ρ hρ hM) := by
  apply isUnit_of_sub_one_mem J
  have h1 := thetaCorrection_spec J x y ρ hρ hM 1
  have h2 := thetaFactor_sub_one_mem J x y ρ hρ hM 1
  simp only [partialCorrection, Finset.range_one, Finset.prod_singleton, zero_add,
    pow_one] at h1 h2
  have := Ideal.sub_mem _ h2 h1
  simpa using this

/-- The cusp theta section `(x^M - 1)(y^M - 1) · ∏_{k≥1}(1 - ρ^{kM}x^M)(1 - ρ^{kM}y^M)`. -/
def cuspTheta (hρ : ρ ∈ J) (hM : 0 < M) : A :=
  cuspPoly x y M * thetaCorrection J x y ρ hρ hM

end Theta

section Transition

variable {A B : Type*} [CommRing A] [CommRing B] (J : Ideal A) (J' : Ideal B)
  (f g : A →+* B) (x y ρ : A) (t : Bˣ) {M : ℕ}

theorem map_pow_mem (f : A →+* B) (hf : J.map f ≤ J') {a : A} {n : ℕ} (ha : a ∈ J ^ n) :
    f a ∈ J' ^ n := by
  have h : f a ∈ (J ^ n).map f := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hf n h

/-- Forward images of the theta factors. -/
theorem forward_thetaFactor (hfx : f x = t) (hfy : f y = f ρ * t⁻¹) (k : ℕ) :
    f (thetaFactor x y ρ M k) =
      (1 - f ρ ^ (k * M) * (t : B) ^ M) *
        (1 - f ρ ^ ((k + 1) * M) * ((t⁻¹ : Bˣ) : B) ^ M) := by
  simp only [thetaFactor, map_mul, map_sub, map_one, map_pow, hfx, hfy, mul_pow]
  congr 2
  rw [← mul_assoc, ← pow_add]; congr 2; ring

/-- Backward (inversion-branch) images of the theta factors. -/
theorem backward_thetaFactor (hgx : g x = g ρ * t) (hgy : g y = t⁻¹) (k : ℕ) :
    g (thetaFactor x y ρ M k) =
      (1 - g ρ ^ ((k + 1) * M) * (t : B) ^ M) *
        (1 - g ρ ^ (k * M) * ((t⁻¹ : Bˣ) : B) ^ M) := by
  simp only [thetaFactor, map_mul, map_sub, map_one, map_pow, hgx, hgy, mul_pow]
  congr 2
  rw [← mul_assoc, ← pow_add]; congr 2; ring

theorem t_pow_mul_inv_pow : ((t : B) ^ M) * ((t⁻¹ : Bˣ) : B) ^ M = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

/-- Exact truncated transition in `B`, with overlap factors kept. -/
theorem truncated_transition (hfg : f ρ = g ρ) (hfx : f x = t) (hfy : f y = f ρ * t⁻¹)
    (hgx : g x = g ρ * t) (hgy : g y = t⁻¹) (n : ℕ) :
    f (cuspPoly x y M * partialCorrection x y ρ M n) *
        ((1 - f ρ ^ M * (t : B) ^ M) * (1 - f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M)) *
        (1 - f ρ ^ ((n + 1) * M) * (t : B) ^ M) =
      -(t : B) ^ M * g (cuspPoly x y M * partialCorrection x y ρ M n) *
        ((1 - f ρ ^ M * (t : B) ^ M) * (1 - f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M)) *
        (1 - f ρ ^ ((n + 1) * M) * ((t⁻¹ : Bˣ) : B) ^ M) := by
  have huv : ((t : B) ^ M) * ((t⁻¹ : Bˣ) : B) ^ M = 1 := t_pow_mul_inv_pow t
  have hcf : f (cuspPoly x y M) =
      ((t : B) ^ M - 1) * (f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M - 1) := by
    simp only [cuspPoly, map_mul, map_sub, map_one, map_pow, hfx, hfy, mul_pow]
  have hcg : g (cuspPoly x y M) =
      (f ρ ^ M * (t : B) ^ M - 1) * (((t⁻¹ : Bˣ) : B) ^ M - 1) := by
    simp only [cuspPoly, map_mul, map_sub, map_one, map_pow, hgx, hgy, mul_pow, hfg]
  induction n with
  | zero =>
    simp only [partialCorrection, Finset.range_zero, Finset.prod_empty, mul_one, zero_add,
      one_mul, hcf, hcg]
    linear_combination -((1 - f ρ ^ M * (t : B) ^ M) ^ 2 *
      (1 - f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M) ^ 2) * huv
  | succ n ih =>
    have hf := forward_thetaFactor f x y ρ t (M := M) hfx hfy (n + 1)
    have hg := backward_thetaFactor g x y ρ t (M := M) hgx hgy (n + 1)
    rw [← hfg] at hg
    simp only [partialCorrection, Finset.prod_range_succ, map_mul] at ih ⊢
    rw [hf, hg]
    linear_combination (1 - f ρ ^ ((n + 1 + 1) * M) * ((t⁻¹ : Bˣ) : B) ^ M) *
      (1 - f ρ ^ ((n + 1 + 1) * M) * (t : B) ^ M) * ih

variable [IsAdicComplete J A] [IsAdicComplete J' B]

/-- **Exact cusp-theta transition across the node**: in the complete overlap ring,
`f (cuspTheta) = -t^M · g (cuspTheta)`, with NO remaining error or overlap factor. -/
theorem cuspTheta_transition (hρ : ρ ∈ J) (hM : 0 < M)
    (hf : J.map f ≤ J') (hg : J.map g ≤ J') (hfg : f ρ = g ρ)
    (hfx : f x = t) (hfy : f y = f ρ * t⁻¹) (hgx : g x = g ρ * t) (hgy : g y = t⁻¹) :
    f (cuspTheta J x y ρ hρ hM) = -(t : B) ^ M * g (cuspTheta J x y ρ hρ hM) := by
  have hr : f ρ ∈ J' := hf (Ideal.mem_map_of_mem f hρ)
  have hrM : f ρ ^ M ∈ J' := Ideal.pow_mem_of_mem _ hr _ hM
  have hc : IsUnit ((1 - f ρ ^ M * (t : B) ^ M) * (1 - f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M)) :=
    (isUnit_one_sub J' (J'.mul_mem_right _ hrM)).mul
      (isUnit_one_sub J' (J'.mul_mem_right _ hrM))
  apply hc.mul_left_injective
  apply eq_of_forall_sub_mem J'
  intro n
  have hpL : cuspPoly x y M * partialCorrection x y ρ M n - cuspTheta J x y ρ hρ hM ∈
      J ^ n := by
    have : cuspPoly x y M * partialCorrection x y ρ M n - cuspTheta J x y ρ hρ hM =
        cuspPoly x y M *
          (partialCorrection x y ρ M n - thetaCorrection J x y ρ hρ hM) := by
      simp only [cuspTheta]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (thetaCorrection_spec J x y ρ hρ hM n)
  have hX := map_pow_mem J J' f hf hpL
  have hY := map_pow_mem J J' g hg hpL
  rw [map_sub] at hX hY
  have hrn : f ρ ^ ((n + 1) * M) ∈ J' ^ n :=
    Ideal.pow_le_pow_right (by omega) (rho_pow_mem J' (f ρ) hr hM (n + 1))
  have htr := truncated_transition f g x y ρ t (M := M) hfg hfx hfy hgx hgy n
  set p := cuspPoly x y M * partialCorrection x y ρ M n
  set L := cuspTheta J x y ρ hρ hM
  set c := (1 - f ρ ^ M * (t : B) ^ M) * (1 - f ρ ^ M * ((t⁻¹ : Bˣ) : B) ^ M)
  set u := (t : B) ^ M
  set v := ((t⁻¹ : Bˣ) : B) ^ M
  set e := f ρ ^ ((n + 1) * M)
  have key : f L * c - -u * g L * c =
      -((f p - f L) * c) - u * ((g p - g L) * c) +
        f p * c * (e * u) + u * (g p * c * (e * v)) := by
    linear_combination htr
  rw [key]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hX)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hY)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hrn)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hrn))

end Transition

end Iut.SourceFaithful.GateACuspThetaLimit

#print axioms Iut.SourceFaithful.GateACuspThetaLimit.thetaCorrection_unique
#print axioms Iut.SourceFaithful.GateACuspThetaLimit.thetaCorrection_isUnit
#print axioms Iut.SourceFaithful.GateACuspThetaLimit.cuspTheta_transition
