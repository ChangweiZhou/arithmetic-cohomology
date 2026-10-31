module

public import FaltingsZetaFixedClassLattice
public import RequestProject.Faltings.Calculus.DivisorZetaHaarBallPacking
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Z08 (Z lane, milestone M21a): sums over a `K*`-stable subvariety converge for `Re s > m/r`

Faltings 1984, §8, p.421 [p✓]: "Similar estimates show that the sum converges for
`Re(s) > (1/r)m`, if we sum only over those `f` which lie in some algebraic subvarieties
(defined over `K`) of `Γ(X ⊗_B K, O(D₀+E))` of dimension `m`, which is stable under `K*`."

## What is proved here (the lattice half)

* `faltingsZeta_card_le_of_finite_projection`: if a map `π : V → W` (with `‖π x‖ ≤ L‖x‖`) sends a
  set `S` to a `μ`-separated set and has fibres of size `≤ δ` on `S`, then
  `#{x ∈ S | ‖x‖ ≤ R} ≤ δ·(1 + 2(LR + 1)/μ)^{dim W}`. The packing step reuses the `[src]` Haar
  packing theorem `haar_separated_finset_card_le_pow`.
* `faltingsZetaWeightSeries_summable_of_count_le`: a one-sided count `N(T) ≤ A·T^m` (`T ≥ 1`)
  already gives absolute convergence of `Σ w^{−s}` for `Re s > m` (Mellin/Abel identity of
  `FaltingsZetaFixedClassLattice`).
* `faltingsZeta_subvariety_summable`: the p.421 statement on unit orbits. If the orbits whose
  sections lie in the subvariety have representatives `rep q ∈ S` with `κ‖rep q‖^d ≤ exp λ(q)`
  (`d = [K:ℚ]`; the balanced-representative comparison of the `[src]` files
  DivisorZetaBalancedUnitOrbits / DivisorZetaActualUnitEpstein), and `S` projects as above to a
  space of real dimension `m·d`, then `Σ_q exp(−s·r·λ(q))` converges absolutely for
  `Re s > m/r`.
* `faltingsZeta_fibre_bound_transfer`: the fibre bound over `K` transfers to the real embedding.

## The isolated algebraic input

`FaltingsZetaSubvarietyFiniteProjection K` is linear Noether normalization with a uniform fibre
bound: for an infinite field `K` and an ideal `I ⊆ K[X₁,…,Xₙ]` with `dim K[X]/I = m`, there is a
`K`-linear `π : Kⁿ → K^m` whose fibres on the `K`-points `V(I)(K)` are finite of size `≤ δ`.
(Proof sketch, not formalized: Noether normalization by generic linear forms; `K[X]/I` is then a
finite `K[y]`-module with `δ` generators, so each fibre algebra has dimension `≤ δ`, hence at
most `δ` `K`-points.) `K*`-stability is not needed for this statement; it is what makes the
subvariety a union of lines through `0`, which the unit-orbit sum uses.

No heat-operator spectral zeta (`Arch/*Zeta*`) is used (decision 9).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ArithCoh.Faltings.Zeta

/-! ## The isolated algebraic half -/

/-- Linear Noether normalization with a uniform fibre bound on `K`-points (isolated input of
Z08; true for infinite `K`, not proved here). -/
def FaltingsZetaSubvarietyFiniteProjection (K : Type*) [Field K] : Prop :=
  ∀ (n m : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (m : WithBot ℕ∞) →
    ∃ (π : (Fin n → K) →ₗ[K] (Fin m → K)) (δ : ℕ), ∀ y : Fin m → K,
      ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).Finite ∧
      ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).ncard ≤ δ

/-- Fibre bounds over `K` transfer along compatible injective embeddings into real spaces. -/
theorem faltingsZeta_fibre_bound_transfer {A B V W : Type*}
    (Z : Set A) (πK : A → B) (ι : A → V) (ι' : B → W) (πR : V → W)
    (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hcomm : ∀ x, πR (ι x) = ι' (πK x)) (δ : ℕ)
    (hfib : ∀ y : B, ({x | x ∈ Z ∧ πK x = y} : Set A).Finite ∧
      ({x | x ∈ Z ∧ πK x = y} : Set A).ncard ≤ δ) (y : W) :
    ({v | v ∈ ι '' Z ∧ πR v = y} : Set V).Finite ∧
      ({v | v ∈ ι '' Z ∧ πR v = y} : Set V).ncard ≤ δ := by
  by_cases hy : ∃ b, ι' b = y
  · obtain ⟨b, rfl⟩ := hy
    have hEq : ({v | v ∈ ι '' Z ∧ πR v = ι' b} : Set V) = ι '' {x | x ∈ Z ∧ πK x = b} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hv⟩
        exact ⟨x, ⟨hx, hι' (by rw [← hcomm]; exact hv)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hcomm x⟩
    rw [hEq]
    refine ⟨(hfib b).1.image ι, ?_⟩
    rw [Set.ncard_image_of_injective _ hι]
    exact (hfib b).2
  · have hEq : ({v | v ∈ ι '' Z ∧ πR v = y} : Set V) = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, _, rfl⟩ hv
      exact hy ⟨πK x, by rw [← hcomm]; exact hv⟩
    rw [hEq]
    exact ⟨Set.finite_empty, by simp⟩

/-! ## Counting through a finite projection -/

section Count

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A `μ`-separated subset of `W` inside the ball of radius `R'` has at most
`(1 + 2R'/μ)^{dim W}` points; in particular it is finite. -/
theorem faltingsZeta_separated_finite_card_le (P : Set W) (μ R' : ℝ) (hμ : 0 < μ)
    (hR' : 0 ≤ R')
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → μ ≤ dist x y) (hbd : ∀ x ∈ P, ‖x‖ < R') :
    P.Finite ∧ (P.ncard : ℝ) ≤ (1 + 2 * R' / μ) ^ Module.finrank ℝ W := by
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  have hUnit := ArithCoh.Faltings.Calculus.genuineHaar_unitBall_real_pos
    (Measure.addHaar : Measure W)
  have hFin : ∀ F : Finset W, (F : Set W) ⊆ P →
      (F.card : ℝ) ≤ (1 + 2 * R' / μ) ^ Module.finrank ℝ W := by
    intro F hF
    exact ArithCoh.Faltings.Calculus.haar_separated_finset_card_le_pow
      (Measure.addHaar : Measure W) F μ R' hμ hR'
      (fun x hx y hy hxy => hsep x (hF hx) y (hF hy) hxy) (fun x hx => hbd x (hF hx)) hUnit
  have hP : P.Finite := by
    by_contra hInf
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R' / μ) ^ Module.finrank ℝ W)
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf n
    have := hFin F hF
    rw [hcard] at this
    linarith
  refine ⟨hP, ?_⟩
  have h := hFin hP.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ hP] at h

/-- **Counting through a finite projection.** -/
theorem faltingsZeta_card_le_of_finite_projection
    (S : Set V) (π : V → W) (L : ℝ) (hL : 0 ≤ L) (hπ : ∀ x, ‖π x‖ ≤ L * ‖x‖)
    (μ : ℝ) (hμ : 0 < μ) (hsep : ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → μ ≤ dist (π x) (π y))
    (δ : ℕ)
    (hfib : ∀ y : W, ({x | x ∈ S ∧ π x = y} : Set V).Finite ∧
      ({x | x ∈ S ∧ π x = y} : Set V).ncard ≤ δ)
    (R : ℝ) (hR : 0 ≤ R) :
    ({x | x ∈ S ∧ ‖x‖ ≤ R} : Set V).Finite ∧
      (({x | x ∈ S ∧ ‖x‖ ≤ R} : Set V).ncard : ℝ) ≤
        δ * (1 + 2 * (L * R + 1) / μ) ^ Module.finrank ℝ W := by
  classical
  set B : Set V := {x | x ∈ S ∧ ‖x‖ ≤ R} with hBdef
  have hImg := faltingsZeta_separated_finite_card_le (π '' B) μ (L * R + 1) hμ
    (by positivity)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hsep x hx.1 y hy.1 hxy)
    (by
      rintro _ ⟨x, hx, rfl⟩
      calc ‖π x‖ ≤ L * ‖x‖ := hπ x
        _ ≤ L * R := mul_le_mul_of_nonneg_left hx.2 hL
        _ < L * R + 1 := by linarith)
  have hB : B.Finite := by
    have hsub : B ⊆ ⋃ y ∈ π '' B, ({x | x ∈ S ∧ π x = y} : Set V) := by
      intro x hx
      simp only [Set.mem_iUnion]
      exact ⟨π x, ⟨x, hx, rfl⟩, hx.1, rfl⟩
    exact (hImg.1.biUnion (fun y _ => (hfib y).1)).subset hsub
  refine ⟨hB, ?_⟩
  have hcard := Finset.card_le_mul_card_image hB.toFinset π δ (by
    intro y _
    have hsub : ({a ∈ hB.toFinset | π a = y} : Finset V) ⊆ (hfib y).1.toFinset := by
      intro a ha
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at ha ⊢
      exact ⟨ha.1.1, ha.2⟩
    calc ({a ∈ hB.toFinset | π a = y} : Finset V).card ≤ (hfib y).1.toFinset.card :=
          Finset.card_le_card hsub
      _ = ({x | x ∈ S ∧ π x = y} : Set V).ncard :=
          (Set.ncard_eq_toFinset_card _ (hfib y).1).symm
      _ ≤ δ := (hfib y).2)
  have hImgCard : (hB.toFinset.image π).card = (π '' B).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hImg.1]
    congr 1
    ext y
    simp
  rw [Set.ncard_eq_toFinset_card _ hB]
  calc (hB.toFinset.card : ℝ) ≤ ((δ * (hB.toFinset.image π).card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = δ * ((π '' B).ncard : ℝ) := by rw [hImgCard]; push_cast; ring
    _ ≤ δ * (1 + 2 * (L * R + 1) / μ) ^ Module.finrank ℝ W :=
        mul_le_mul_of_nonneg_left hImg.2 (Nat.cast_nonneg _)

end Count

/-! ## One-sided Abelian convergence -/

section Abelian

variable {ι : Type*} {w : ι → ℝ}

/-- `N(T) ≤ A·T^m` for `T ≥ 1` gives absolute convergence of `Σ w^{−s}` for `Re s > m`. -/
theorem faltingsZetaWeightSeries_summable_of_count_le
    (hw : FaltingsZetaLocallyFiniteWeights w) {m A : ℝ} (hm : 0 < m)
    (hA : ∀ T : ℝ, 1 ≤ T → faltingsZetaCount w T ≤ A * T ^ m)
    {s : ℂ} (hs : m < s.re) :
    Summable (fun i => ‖((w i : ℝ) : ℂ) ^ (-s)‖) := by
  refine faltingsZetaWeightSeries_summable hw hm ?_ hs
  refine Asymptotics.IsBigO.of_bound |A| ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hT0 : (0:ℝ) ≤ T := by linarith
  rw [faltingsZetaCountC, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (faltingsZetaCount_nonneg T), abs_of_nonneg (Real.rpow_nonneg hT0 _)]
  exact (hA T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg hT0 _))

end Abelian

/-! ## The p.421 statement on unit orbits -/

section Orbits

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Z08, lattice half.** Orbits `q` (any index type) with heights `λ(q)`, injective
representatives `rep q ∈ S ⊆ V` with `κ·‖rep q‖^d ≤ exp λ(q)`, and a finite projection of `S`
(fibres `≤ δ`, `μ`-separated image) to a real space of dimension `m·d`: then
`Σ_q exp(−s·r·λ(q))` converges absolutely for `Re s > m/r`. -/
theorem faltingsZeta_subvariety_summable {Q : Type*}
    (lam : Q → ℝ) (rep : Q → V) (hrep : Function.Injective rep)
    (S : Set V) (hS : ∀ q, rep q ∈ S)
    (κ : ℝ) (hκ : 0 < κ) (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hcomp : ∀ q, κ * ‖rep q‖ ^ d ≤ Real.exp (lam q))
    (π : V → W) (L : ℝ) (hL : 0 ≤ L) (hπ : ∀ x, ‖π x‖ ≤ L * ‖x‖)
    (μ : ℝ) (hμ : 0 < μ) (hsep : ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → μ ≤ dist (π x) (π y))
    (δ : ℕ)
    (hfib : ∀ y : W, ({x | x ∈ S ∧ π x = y} : Set V).Finite ∧
      ({x | x ∈ S ∧ π x = y} : Set V).ncard ≤ δ)
    (hdim : Module.finrank ℝ W = m * d)
    {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : (m : ℝ) / r < s.re) :
    Summable (fun q => ‖Complex.exp (-(s * r) * lam q)‖) := by
  set wq : Q → ℝ := fun q => Real.exp (lam q) with hwq
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  -- radius attached to a weight bound `T`
  let rad : ℝ → ℝ := fun T => (T / κ) ^ ((d : ℝ)⁻¹)
  have hrad : ∀ q (T : ℝ), wq q ≤ T → ‖rep q‖ ≤ rad T := by
    intro q T hq
    have h1 : ‖rep q‖ ^ d ≤ T / κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      exact (hcomp q).trans hq
    have h0 : 0 ≤ ‖rep q‖ := norm_nonneg _
    calc ‖rep q‖ = (‖rep q‖ ^ d) ^ ((d : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_inv_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ rad T := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hsubset : ∀ T : ℝ, rep '' {q | wq q ≤ T} ⊆ {x | x ∈ S ∧ ‖x‖ ≤ max (rad T) 0} := by
    rintro T _ ⟨q, hq, rfl⟩
    exact ⟨hS q, (hrad q T hq).trans (le_max_left _ _)⟩
  have hFinite : FaltingsZetaLocallyFiniteWeights wq := by
    refine ⟨fun q => Real.exp_pos _, fun T => ?_⟩
    have hB := (faltingsZeta_card_le_of_finite_projection S π L hL hπ μ hμ hsep δ hfib
      (max (rad T) 0) (le_max_right _ _)).1
    exact Set.Finite.of_finite_image (hB.subset (hsubset T)) hrep.injOn
  -- the count bound `N(T) ≤ A·T^m`
  set A : ℝ := δ * (1 + 2 * (L * (1 / κ) ^ ((d : ℝ)⁻¹) + 1) / μ) ^ (m * d) with hAdef
  have hCount : ∀ T : ℝ, 1 ≤ T → faltingsZetaCount wq T ≤ A * T ^ (m : ℝ) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hradT : rad T = (1 / κ) ^ ((d : ℝ)⁻¹) * T ^ ((d : ℝ)⁻¹) := by
      show (T / κ) ^ ((d : ℝ)⁻¹) = _
      rw [div_eq_mul_one_div T κ, mul_comm, Real.mul_rpow (by positivity) hT0.le]
    have hradNonneg : 0 ≤ rad T := by positivity
    have hB := faltingsZeta_card_le_of_finite_projection S π L hL hπ μ hμ hsep δ hfib
      (max (rad T) 0) (le_max_right _ _)
    rw [max_eq_left hradNonneg] at hB
    have hle : ({q | wq q ≤ T} : Set Q).ncard ≤
        ({x | x ∈ S ∧ ‖x‖ ≤ rad T} : Set V).ncard := by
      rw [← Set.ncard_image_of_injective _ hrep]
      refine Set.ncard_le_ncard ?_ hB.1
      have := hsubset T
      rwa [max_eq_left hradNonneg] at this
    have hTd : 1 ≤ T ^ ((d : ℝ)⁻¹) := Real.one_le_rpow hT (by positivity)
    set c1 : ℝ := (1 / κ) ^ ((d : ℝ)⁻¹) with hc1
    have hc1nn : 0 ≤ c1 := by positivity
    have hbase : 1 + 2 * (L * rad T + 1) / μ ≤
        (1 + 2 * (L * c1 + 1) / μ) * T ^ ((d : ℝ)⁻¹) := by
      rw [hradT]
      have hx : 0 ≤ T ^ ((d : ℝ)⁻¹) - 1 := by linarith
      have hμ' : 0 < μ := hμ
      rw [div_add_div_same, add_div, add_div] at *
      have e1 : 1 + 2 * (L * (c1 * T ^ (d:ℝ)⁻¹)) / μ + 2 * 1 / μ ≤
          (1 + 2 * (L * c1) / μ + 2 * 1 / μ) * T ^ (d:ℝ)⁻¹ := by
        have : 2 * (L * (c1 * T ^ (d:ℝ)⁻¹)) / μ = (2 * (L * c1) / μ) * T ^ (d:ℝ)⁻¹ := by ring
        rw [this]
        have h2 : 0 ≤ 2 * 1 / μ := by positivity
        nlinarith
      simpa [mul_add, add_mul] using e1
    have hpow := pow_le_pow_left₀ (by positivity) hbase (m * d)
    have hTm : (T ^ ((d : ℝ)⁻¹)) ^ (m * d) = T ^ (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      congr 1
      push_cast
      field_simp
    rw [mul_pow, hTm] at hpow
    calc faltingsZetaCount wq T = (({q | wq q ≤ T} : Set Q).ncard : ℝ) := rfl
      _ ≤ (({x | x ∈ S ∧ ‖x‖ ≤ rad T} : Set V).ncard : ℝ) := by exact_mod_cast hle
      _ ≤ δ * (1 + 2 * (L * rad T + 1) / μ) ^ Module.finrank ℝ W := hB.2
      _ = δ * (1 + 2 * (L * rad T + 1) / μ) ^ (m * d) := by rw [hdim]
      _ ≤ δ * ((1 + 2 * (L * c1 + 1) / μ) ^ (m * d) * T ^ (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = A * T ^ (m : ℝ) := by rw [hAdef]; ring
  have hs' : (m : ℝ) < (s * r).re := by
    have hre : (s * r).re = s.re * r := by simp
    rw [hre]; rwa [div_lt_iff₀ hr] at hs
  refine (faltingsZetaWeightSeries_summable_of_count_le hFinite (by exact_mod_cast hm) hCount
    hs').congr ?_
  intro q
  rw [faltingsZeta_exp_eq_cpow]

end Orbits

end ArithCoh.Faltings.Zeta
