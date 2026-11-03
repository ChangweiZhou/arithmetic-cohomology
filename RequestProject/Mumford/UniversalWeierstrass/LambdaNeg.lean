import RequestProject.Mumford.UniversalWeierstrass.LambdaN
import RequestProject.Mumford.UniversalWeierstrass.ZeroSection

/-!
# `H⁰`, `H¹` and `λ` of `𝒪(−m·O)`, `m ≥ 1`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §27 and the committed receipt.

`L = 𝒪(−m·O)` is trivial on `D₊Z`. On `D₊Y` it is the ideal `I_O^m`
(`mem_negY_iff : h ∈ Fil (−m) ↔ h = resY g` for some `g ∈ I_O^m`, from `mem_IO_pow_iff`).
Its Čech complex for `{D₊Z, D₊Y}` is

  `dNeg W m : O(D₊Z) × I_O^m → O(D₊Y ∩ D₊Z)`, `(f, h) ↦ f| − h`.

* `H0Neg_trivial`: `H⁰(𝒪(−m·O)) = 0`.
* `h1NegEquiv : H¹(𝒪(−m·O)) ≃ k^m`. The coordinates are the coefficients of the monomials of
  weight `1, −1, −2, …, −(m − 1)` (`negWt`); these are the classes not hit by either chart.
  So `χ(𝒪(−m·O)) = −m = deg`.
* `lamNeg W m = det H⁰ ⊗ (det H¹)^∨`, free of rank one on `lamNegGen` (`lamNegBasis`).
-/

open Module

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### Weights -/

/-- The weights `1, −1, −2, …` of the `H¹` classes. -/
def negWt (j : ℕ) : ℤ := if j = 0 then 1 else -(j : ℤ)

lemma negWt_injective : Function.Injective negWt := by
  intro a b h
  simp only [negWt] at h
  split_ifs at h <;> omega

lemma negWt_gt {m j : ℕ} (hj : j < m) : -(m : ℤ) < negWt j := by
  simp only [negWt]; split_ifs <;> omega

lemma fst_neg_of_wt {q : ℤ × Fin 3} (h1 : wt q ≤ 1) (h0 : wt q ≠ 0) : q.1 < 0 := by
  obtain ⟨a, i⟩ := q
  have hi := i.isLt
  simp only [wt] at h1 h0 ⊢
  omega

lemma wt_le_one_of_fst_neg {q : ℤ × Fin 3} (hq : q.1 < 0) : wt q ≤ 1 ∧ wt q ≠ 0 := by
  obtain ⟨a, i⟩ := q
  have hi := i.isLt
  simp only [wt] at hq ⊢
  omega

lemma negIdx_fst (j : ℕ) : (wtIdx (negWt j)).1 < 0 := by
  apply fst_neg_of_wt <;> rw [wt_wtIdx] <;> simp only [negWt] <;> split_ifs <;> omega

lemma exists_negWt {m : ℕ} (hm : 1 ≤ m) {q : ℤ × Fin 3} (hq : q.1 < 0) (hw : -(m : ℤ) < wt q) :
    ∃ j : Fin m, q = wtIdx (negWt j) := by
  obtain ⟨h1, h0⟩ := wt_le_one_of_fst_neg hq
  by_cases h : wt q = 1
  · refine ⟨⟨0, by omega⟩, ?_⟩
    conv_lhs => rw [← wtIdx_wt q, h]
    rfl
  · refine ⟨⟨(-wt q).toNat, by omega⟩, ?_⟩
    conv_lhs => rw [← wtIdx_wt q]
    congr 1
    simp only [negWt]
    split_ifs <;> omega

/-! ### `𝒪(−m·O)` on `D₊Y` is `I_O^m` -/

/-- **`Fil (−m) = resY(I_O^m)`**: the sections of `𝒪(−m·O)` over `D₊Y` are the functions vanishing
to order `m` at `O`. -/
theorem mem_negY_iff (m : ℕ) (h : OvRing W) :
    h ∈ Fil W (-(m : ℤ)) ↔ ∃ g ∈ IO W ^ m, resY W g = h := by
  constructor
  · intro hh
    have h0 : h ∈ (Fil W 0 : Set (OvRing W)) := Fil_mono W (by omega) hh
    rw [← range_resY_eq] at h0
    obtain ⟨g, rfl⟩ := h0
    exact ⟨g, (mem_IO_pow_iff W m g).mpr hh, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact (mem_IO_pow_iff W m g).mp hg

/-! ### The Čech complex -/

/-- **The Čech differential of `𝒪(−m·O)`**, `(f, h) ↦ f| − h`. -/
def dNeg (m : ℕ) : (ZRing W × Fil W (-(m : ℤ))) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ LinearMap.fst k _ _ - (Fil W _).subtype ∘ₗ LinearMap.snd k _ _

@[simp] lemma dNeg_apply (m : ℕ) (f : ZRing W) (h : Fil W (-(m : ℤ))) :
    dNeg W m (f, h) = resZ W f - (h : OvRing W) := rfl

/-- `H⁰(E_W, 𝒪(−m·O))`. -/
abbrev H0Neg (m : ℕ) := LinearMap.ker (dNeg W m)

/-- `H¹(E_W, 𝒪(−m·O))`. -/
abbrev H1Neg (m : ℕ) := OvRing W ⧸ LinearMap.range (dNeg W m)

/-- **`H⁰(𝒪(−m·O)) = 0`** for `m ≥ 1`. -/
theorem H0Neg_trivial {m : ℕ} (hm : 1 ≤ m) (a : H0Neg W m) : a = 0 := by
  obtain ⟨⟨f, h⟩, ha⟩ := a
  rw [LinearMap.mem_ker, dNeg_apply, sub_eq_zero] at ha
  have hf : resZ W f = 0 := by
    refine (ovBasis W).repr.injective (Finsupp.ext fun q => ?_)
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hq : q.1 < 0
    · exact repr_resZ_eq_zero W f q hq
    · rw [ha]
      exact mem_Fil.mp h.2 q (by obtain ⟨a, i⟩ := q; simp only [wt] at hq ⊢; omega)
  have hf0 : f = 0 := resZ_injective W (by rw [hf, map_zero])
  have hh : h = 0 := Subtype.ext (by rw [← ha, hf]; rfl)
  subst hf0 hh
  rfl

instance h0Neg_subsingleton {m : ℕ} [Fact (1 ≤ m)] : Subsingleton (H0Neg W m) :=
  ⟨fun a b => by rw [H0Neg_trivial W Fact.out a, H0Neg_trivial W Fact.out b]⟩

/-- The coordinates of `H¹`: the coefficients in weights `negWt j`. -/
def h1Coord (m : ℕ) : OvRing W →ₗ[k] (Fin m → k) := LinearMap.pi fun j => lc W (negWt j)

lemma h1Coord_apply (m : ℕ) (v : OvRing W) (j : Fin m) :
    h1Coord W m v j = (ovBasis W).repr v (wtIdx (negWt j)) := rfl

theorem ker_h1Coord {m : ℕ} (hm : 1 ≤ m) : LinearMap.ker (h1Coord W m) = LinearMap.range (dNeg W m) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [← (ovBasis W).linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hc : (ovBasis W).repr v q ≠ 0 := Finsupp.mem_support_iff.mp hq
    refine Submodule.smul_mem _ _ ?_
    by_cases h0 : 0 ≤ q.1
    · exact ⟨(zBasis W (zIdx q), 0), by rw [dNeg_apply, resZ_zIdx W _ h0]; simp⟩
    by_cases hw : wt q ≤ -(m : ℤ)
    · exact ⟨(0, -⟨_, basis_mem_Fil q hw⟩), by simp⟩
    · obtain ⟨j, rfl⟩ := exists_negWt (m := m) (q := q) hm (by omega) (by omega)
      exact absurd (congrFun hv j) (by rw [h1Coord_apply]; exact hc)
  · rintro _ ⟨⟨f, h⟩, rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    rw [dNeg_apply, map_sub, Pi.sub_apply, h1Coord_apply, h1Coord_apply,
      repr_resZ_eq_zero W f _ (negIdx_fst j),
      mem_Fil.mp h.2 _ (by rw [wt_wtIdx]; exact negWt_gt j.isLt)]
    simp

theorem h1Coord_surjective (m : ℕ) : Function.Surjective (h1Coord W m) := by
  intro c
  refine ⟨∑ j, c j • ovBasis W (wtIdx (negWt j)), funext fun j' => ?_⟩
  rw [h1Coord_apply, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finset.sum_eq_single j']
  · simp
  · intro j _ hj
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
    intro e
    exact hj (Fin.ext (negWt_injective (by
      have := congrArg wt e; rwa [wt_wtIdx, wt_wtIdx] at this)))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`H¹(𝒪(−m·O)) ≃ k^m`.** -/
def h1NegEquiv {m : ℕ} (hm : 1 ≤ m) : H1Neg W m ≃ₗ[k] (Fin m → k) :=
  (Submodule.quotEquivOfEq _ _ (ker_h1Coord W hm).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (h1Coord_surjective W m))

lemma finrank_H1Neg {m : ℕ} (hm : 1 ≤ m) : finrank k (H1Neg W m) = m := by
  rw [LinearEquiv.finrank_eq (h1NegEquiv W hm), Module.finrank_fin_fun]

lemma finrank_H0Neg {m : ℕ} (hm : 1 ≤ m) : finrank k (H0Neg W m) = 0 := by
  haveI : Fact (1 ≤ m) := ⟨hm⟩
  exact finrank_zero_of_subsingleton

/-! ### `λ(𝒪(−m·O))` -/

/-- **`λ(𝒪(−m·O)) = det H⁰ ⊗ (det H¹)^∨`.** -/
abbrev lamNeg (m : ℕ) := DetLine k (H1Neg W m) (H0Neg W m)

/-- The basis of `H¹(𝒪(−m·O))` dual to the coordinates `negWt`. -/
def h1NegBasis {m : ℕ} (hm : 1 ≤ m) : Basis (Fin (finrank k (H1Neg W m))) k (H1Neg W m) :=
  (Basis.ofEquivFun (h1NegEquiv W hm)).reindex (finCongr (finrank_H1Neg W hm).symm)

/-- The empty basis of `H⁰(𝒪(−m·O)) = 0`. -/
def h0NegBasis {m : ℕ} (hm : 1 ≤ m) : Basis (Fin (finrank k (H0Neg W m))) k (H0Neg W m) :=
  haveI : Fact (1 ≤ m) := ⟨hm⟩
  (Basis.empty (H0Neg W m) : Basis (Fin 0) k (H0Neg W m)).reindex
    (finCongr (finrank_H0Neg W hm).symm)

/-- The generator `det(b_{H⁰}) ⊗ det(b_{H¹})^∨` of `λ(𝒪(−m·O))`. -/
def lamNegGen {m : ℕ} (hm : 1 ≤ m) : lamNeg W m := gen (h1NegBasis W hm) (h0NegBasis W hm)

/-- **`λ(𝒪(−m·O))` is free of rank one** on `lamNegGen`. -/
def lamNegBasis {m : ℕ} (hm : 1 ≤ m) : Basis (Fin 1) k (lamNeg W m) :=
  genBasis (h1NegBasis W hm) (h0NegBasis W hm)

end ArithCoh.UniversalWeierstrass
