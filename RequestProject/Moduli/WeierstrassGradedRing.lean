module

public import RequestProject.Moduli.WeierstrassTestFamily
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The graded Weierstrass coordinate ring

This file builds the ℕ-graded ring needed for the `Proj` construction of the
universal Weierstrass curve.

## Mathematical content

The homogeneous Weierstrass equation
  `W = Y²Z + a₁XYZ + a₃YZ² − X³ − a₂X²Z − a₄XZ² − a₆Z³`
is homogeneous of degree 3 in the *standard* grading (every monomial has total
degree 3). So the universal Weierstrass curve is `Proj` of the graded quotient
`RUniv[X,Y,Z] ⧸ (W)` with the standard grading — no weighted grading is needed
(the weights `(2,3,1)` govern the `𝔾ₘ`-action on the *coefficients*, i.e. the
moduli interpretation, not the `Proj` grading).

This file provides:
- `WPoly := MvPolynomial (Fin 3) RUniv`, with `X = X 0`, `Y = X 1`, `Z = X 2`;
- `wgrade : ℕ → Submodule RUniv WPoly`, the standard grading
  (`MvPolynomial.homogeneousSubmodule`);
- the `GradedRing wgrade` instance (graded one/mul + direct-sum decomposition
  via `MvPolynomial.homogeneousComponent` / `sum_homogeneousComponent`);
- the homogeneous Weierstrass polynomial `W` and the homogeneity of the
  principal ideal `(W)`.

The graded *quotient* (needed for `Proj` of the curve itself) is in
`WeierstrassScheme.lean`, since Mathlib 4.28.0 has no `GradedRing` instance for
quotients by homogeneous ideals.

## References
- `RequestProject/Moduli/WeierstrassTestFamily.lean` (`RUniv`, the discriminant)
- `RequestProject/Mumford/WeierstrassDiscriminant.lean` (the fixture)
-/

@[expose] public section

noncomputable section

open MvPolynomial

universe u

namespace ArithCoh.Moduli

/-! ## The polynomial ring and its standard grading -/

/-- The homogeneous coordinate ring `RUniv[X,Y,Z]`, with `X = X 0`, `Y = X 1`,
    `Z = X 2`. -/
abbrev WPoly : Type := MvPolynomial (Fin 3) RUniv

/-- The standard grading on `WPoly`: degree-`n` homogeneous polynomials. -/
def wgrade : ℕ → Submodule RUniv WPoly :=
  MvPolynomial.homogeneousSubmodule (Fin 3) RUniv

theorem mem_wgrade_iff (n : ℕ) (p : WPoly) :
    p ∈ wgrade n ↔ p.IsHomogeneous n :=
  MvPolynomial.mem_homogeneousSubmodule n p

instance wgrade_one : SetLike.GradedOne wgrade where
  one_mem := by
    rw [mem_wgrade_iff]
    exact MvPolynomial.isHomogeneous_one _ _

instance wgrade_mul : SetLike.GradedMul wgrade where
  mul_mem := by
    intro i j gi gj hi hj
    rw [mem_wgrade_iff] at hi hj ⊢
    exact hi.mul hj

/-! ## The direct-sum decomposition -/

/-- The decomposition map: split a polynomial into its homogeneous components. -/
def wgradeDecompose : WPoly →+ DirectSum ℕ fun n => ↥(wgrade n) where
  toFun p := ∑ n ∈ Finset.range (p.totalDegree + 1),
    DirectSum.of (fun n => wgrade n) n
      ⟨MvPolynomial.homogeneousComponent n p,
       MvPolynomial.homogeneousComponent_mem n p⟩
  map_zero' := by
    simp only [MvPolynomial.totalDegree_zero, zero_add, Finset.range_one,
      Finset.sum_singleton]
    have h0 : MvPolynomial.homogeneousComponent 0 (0 : WPoly) = 0 := map_zero _
    simp only [h0]
    exact map_zero _
  map_add' := by
    intro p q
    -- Work over a common range `N = max (deg p + 1) (deg q + 1)`.
    classical
    set N := max (p.totalDegree + 1) (q.totalDegree + 1) with hN
    have hpN : p.totalDegree + 1 ≤ N := Nat.le_max_left _ _
    have hqN : q.totalDegree + 1 ≤ N := Nat.le_max_right _ _
    have hdeg : (p + q).totalDegree + 1 ≤ N := by
      have h := MvPolynomial.totalDegree_add p q
      omega
    -- Auxiliary: homogeneous components vanish above the total degree.
    have hvan : ∀ (r : WPoly) (n : ℕ), r.totalDegree < n →
        MvPolynomial.homogeneousComponent n r = 0 := by
      intro r n hn
      rw [MvPolynomial.homogeneousComponent_apply]
      apply Finset.sum_eq_zero
      intro d hd
      exfalso
      rw [Finset.mem_filter] at hd
      have hle : d.degree ≤ r.totalDegree := MvPolynomial.le_totalDegree hd.1
      omega
    have hexpand : ∀ (r : WPoly) (M : ℕ), r.totalDegree + 1 ≤ M →
        (∑ n ∈ Finset.range (r.totalDegree + 1),
          DirectSum.of (fun n => wgrade n) n
            (⟨MvPolynomial.homogeneousComponent n r,
              MvPolynomial.homogeneousComponent_mem n r⟩ : wgrade n))
        = ∑ n ∈ Finset.range M,
          DirectSum.of (fun n => wgrade n) n
            (⟨MvPolynomial.homogeneousComponent n r,
              MvPolynomial.homogeneousComponent_mem n r⟩ : wgrade n) := by
      intro r M hM
      rw [← Finset.sum_subset (Finset.range_mono hM)]
      intro n _ hn
      rw [Finset.mem_range] at hn
      push_neg at hn
      have h0 : MvPolynomial.homogeneousComponent n r = 0 := hvan r n (by omega)
      simp only [h0]
      exact map_zero _
    rw [hexpand (p + q) N hdeg, hexpand p N hpN, hexpand q N hqN]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hsub : (⟨MvPolynomial.homogeneousComponent n (p + q),
          MvPolynomial.homogeneousComponent_mem n (p + q)⟩ : ↥(wgrade n))
        = ⟨MvPolynomial.homogeneousComponent n p,
          MvPolynomial.homogeneousComponent_mem n p⟩
        + ⟨MvPolynomial.homogeneousComponent n q,
          MvPolynomial.homogeneousComponent_mem n q⟩ :=
      Subtype.ext (map_add _ _ _)
    rw [hsub, map_add]

/-- Unfolding equation for `wgradeDecompose`. -/
theorem wgradeDecompose_apply (p : WPoly) :
    wgradeDecompose p
      = ∑ n ∈ Finset.range (p.totalDegree + 1),
        DirectSum.of (fun n => ↥(wgrade n)) n
          ⟨MvPolynomial.homogeneousComponent n p,
           MvPolynomial.homogeneousComponent_mem n p⟩ := rfl

/-- The graded ring structure on the standard grading. -/
instance wgrade_decomposition : DirectSum.Decomposition wgrade where
  decompose' := ⇑wgradeDecompose
  left_inv := by
    -- left inverse: recomposing the components gives back the polynomial
    intro p
    show DirectSum.coeAddMonoidHom wgrade (wgradeDecompose p) = p
    rw [wgradeDecompose_apply, map_sum]
    calc ∑ n ∈ Finset.range (p.totalDegree + 1),
            DirectSum.coeAddMonoidHom wgrade
              (DirectSum.of (fun n => ↥(wgrade n)) n
                ⟨MvPolynomial.homogeneousComponent n p,
                 MvPolynomial.homogeneousComponent_mem n p⟩)
        = ∑ n ∈ Finset.range (p.totalDegree + 1),
            MvPolynomial.homogeneousComponent n p := by
          apply Finset.sum_congr rfl
          intro n _
          rw [DirectSum.coeAddMonoidHom_of]
      _ = p := MvPolynomial.sum_homogeneousComponent p
  right_inv :=
    have hzero : wgradeDecompose (DirectSum.coeAddMonoidHom wgrade 0)
        = (0 : DirectSum ℕ fun n => ↥(wgrade n)) := by
      simp only [map_zero]
    have hof : ∀ (n : ℕ) (b : ↥(wgrade n)),
        wgradeDecompose (DirectSum.coeAddMonoidHom wgrade (DirectSum.of _ n b))
          = DirectSum.of _ n b := by
      intro n b
      obtain ⟨q, hq⟩ := b
      by_cases hq0 : q = 0
      · subst hq0
        rw [DirectSum.coeAddMonoidHom_of]
        have hz : (⟨(0 : WPoly), hq⟩ : ↥(wgrade n)) = 0 := Subtype.ext rfl
        rw [hz]
        show wgradeDecompose (0 : WPoly)
          = DirectSum.of (fun n => ↥(wgrade n)) n (0 : ↥(wgrade n))
        rw [map_zero, map_zero]
      · -- `coeAddMonoidHom (of n ⟨q,hq⟩) = q`
        have hcoe : DirectSum.coeAddMonoidHom wgrade
            (DirectSum.of (fun n => wgrade n) n (⟨q, hq⟩ : wgrade n)) = q :=
          DirectSum.coeAddMonoidHom_of _ _ _
        rw [hcoe, wgradeDecompose_apply]
        -- homogeneous components of a homogeneous element
        have hcomp : ∀ m : ℕ, MvPolynomial.homogeneousComponent m q =
            if m = n then q else 0 := by
          intro m
          have hqh : q.IsHomogeneous n := (mem_wgrade_iff n q).mp hq
          by_cases hmn : m = n
          · rw [if_pos hmn, hmn, MvPolynomial.homogeneousComponent_apply]
            have hsupp : ∀ d ∈ q.support, d.degree = n := by
              intro d hd
              have hne : MvPolynomial.coeff d q ≠ 0 :=
                Finsupp.mem_support_iff.mp hd
              have h2 := hqh hne
              rw [Finsupp.degree_eq_weight_one]
              exact h2
            have hfil : q.support.filter (fun d => d.degree = n) = q.support :=
              Finset.filter_true_of_mem hsupp
            rw [hfil]
            exact (MvPolynomial.as_sum q).symm
          · rw [if_neg hmn, MvPolynomial.homogeneousComponent_apply]
            apply Finset.sum_eq_zero
            intro d hd
            rw [Finset.mem_filter] at hd
            have hdeg : d.degree = n := by
              have hne : MvPolynomial.coeff d q ≠ 0 :=
                Finsupp.mem_support_iff.mp hd.1
              have h2 := hqh hne
              rw [Finsupp.degree_eq_weight_one]
              exact h2
            exact absurd (hd.2.symm.trans hdeg) hmn
        -- only the `m = n` term survives
        have hmem : n ∈ Finset.range (q.totalDegree + 1) := by
          rw [Finset.mem_range]
          have htd : q.totalDegree = n :=
            MvPolynomial.IsHomogeneous.totalDegree
              ((mem_wgrade_iff n q).mp hq) hq0
          omega
        -- the `n`-th summand equals the target
        have hmain : DirectSum.of (fun n => wgrade n) n
            ⟨MvPolynomial.homogeneousComponent n q,
             MvPolynomial.homogeneousComponent_mem n q⟩
            = DirectSum.of _ n ⟨q, hq⟩ := by
          congr 1
          apply Subtype.ext
          show MvPolynomial.homogeneousComponent n q = q
          rw [hcomp n, if_pos rfl]
        -- all other summands vanish
        have hvan : ∀ m ∈ Finset.range (q.totalDegree + 1), m ≠ n →
            DirectSum.of (fun n => wgrade n) m
              ⟨MvPolynomial.homogeneousComponent m q,
               MvPolynomial.homogeneousComponent_mem m q⟩ = 0 := by
          intro m _ hmn
          have h0 : MvPolynomial.homogeneousComponent m q = 0 := by
            rw [hcomp m, if_neg hmn]
          have hsub : (⟨MvPolynomial.homogeneousComponent m q,
              MvPolynomial.homogeneousComponent_mem m q⟩ : ↥(wgrade m)) = 0 := by
            apply Subtype.ext
            show MvPolynomial.homogeneousComponent m q = 0
            exact h0
          rw [hsub, map_zero]
        rw [← hmain]
        apply Finset.sum_eq_single n hvan
        intro hcon
        exact absurd hmem hcon
    have hadd : ∀ x y : DirectSum ℕ fun n => ↥(wgrade n),
        wgradeDecompose (DirectSum.coeAddMonoidHom wgrade x) = x →
        wgradeDecompose (DirectSum.coeAddMonoidHom wgrade y) = y →
        wgradeDecompose (DirectSum.coeAddMonoidHom wgrade (x + y)) = x + y := by
      intro x y hx hy
      rw [map_add, map_add, hx, hy]
    fun x => DirectSum.induction_on x hzero hof hadd

instance wgrade_gradedRing : GradedRing wgrade where

/-! ## The homogeneous Weierstrass polynomial -/

/-- The variable `X`. -/
def wX : WPoly := MvPolynomial.X 0

/-- The variable `Y`. -/
def wY : WPoly := MvPolynomial.X 1

/-- The variable `Z`. -/
def wZ : WPoly := MvPolynomial.X 2

/-- The homogeneous Weierstrass polynomial
    `W = Y²Z + a₁XYZ + a₃YZ² − X³ − a₂X²Z − a₄XZ² − a₆Z³`,
    homogeneous of degree 3 in the standard grading. -/
def weierstrassHomog : WPoly :=
  wY ^ 2 * wZ + MvPolynomial.C a₁ * wX * wY * wZ
    + MvPolynomial.C a₃ * wY * wZ ^ 2
    - wX ^ 3 - MvPolynomial.C a₂ * wX ^ 2 * wZ
    - MvPolynomial.C a₄ * wX * wZ ^ 2 - MvPolynomial.C a₆ * wZ ^ 3

/-- Each variable is homogeneous of degree 1. -/
theorem wX_homog : wX.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
theorem wY_homog : wY.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
theorem wZ_homog : wZ.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _

/-- `W` is homogeneous of degree 3: every monomial has total degree 3. -/
theorem weierstrassHomog_isHomogeneous : weierstrassHomog.IsHomogeneous 3 := by
  have hC : ∀ c : RUniv, (MvPolynomial.C c : WPoly).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C _ _
  -- the seven monomials, each homogeneous of degree 3
  have m1 : (wY ^ 2 * wZ : WPoly).IsHomogeneous 3 := by
    rw [pow_two]
    have h := (wY_homog.mul wY_homog).mul wZ_homog
    simpa using h
  have m2 : (MvPolynomial.C a₁ * wX * wY * wZ : WPoly).IsHomogeneous 3 := by
    have h := ((hC a₁).mul wX_homog).mul wY_homog |>.mul wZ_homog
    simpa using h
  have m3 : (MvPolynomial.C a₃ * wY * wZ ^ 2 : WPoly).IsHomogeneous 3 := by
    rw [pow_two]
    have h := ((hC a₃).mul wY_homog).mul (wZ_homog.mul wZ_homog)
    simpa using h
  have m4 : (wX ^ 3 : WPoly).IsHomogeneous 3 := by
    rw [pow_succ, pow_two]
    have h := (wX_homog.mul wX_homog).mul wX_homog
    simpa using h
  have m5 : (MvPolynomial.C a₂ * wX ^ 2 * wZ : WPoly).IsHomogeneous 3 := by
    rw [pow_two]
    have h := ((hC a₂).mul (wX_homog.mul wX_homog)).mul wZ_homog
    simpa using h
  have m6 : (MvPolynomial.C a₄ * wX * wZ ^ 2 : WPoly).IsHomogeneous 3 := by
    rw [pow_two]
    have h := ((hC a₄).mul wX_homog).mul (wZ_homog.mul wZ_homog)
    simpa using h
  have m7 : (MvPolynomial.C a₆ * wZ ^ 3 : WPoly).IsHomogeneous 3 := by
    rw [pow_succ, pow_two]
    have h := (hC a₆).mul ((wZ_homog.mul wZ_homog).mul wZ_homog)
    simpa using h
  unfold weierstrassHomog
  exact (((m1.add m2).add m3).sub m4).sub m5 |>.sub m6 |>.sub m7

/-- The homogeneous Weierstrass ideal `(W)`. -/
def weierstrassIdeal : Ideal WPoly := Ideal.span {weierstrassHomog}

/-- The Weierstrass ideal is homogeneous. -/
theorem weierstrassIdeal_isHomogeneous :
    Ideal.IsHomogeneous wgrade weierstrassIdeal := by
  rw [weierstrassIdeal]
  apply Ideal.homogeneous_span
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨3, (mem_wgrade_iff 3 _).mpr weierstrassHomog_isHomogeneous⟩

end ArithCoh.Moduli
