module

public import RequestProject.Theta.Support.ReciprocityThetaPeriods

/-!
# Theta route to reciprocity, layer 4: **(R2) first/third-kind reciprocity**

**`NondegChainMarking.thirdKindReciprocity`**: `ThirdKindReciprocity m` for every non-degenerate
chain marking `m` on a compact, Hausdorff, preconnected surface with a finite holomorphic atlas
(any genus; genus `0` is trivial since `Jac` is a point).

Proof (positive genus). Given the third-kind `η` with poles `p ≠ q`:

1. choose `Y = Y₁ + … + Y_{g−1}` generic (`exists_generic`): `p + Y`, `q + Y` good, `Y`
   injective, avoiding `p`, `q` and the images of all marking segments;
2. with lifts `e' ≡ AJ_q(q) + κ₀ + AJ_q(Y)` and `e = e' + v`, `[v] = AJ_q(p)`, the zeros of
   `θ(AJ(·) − e)`, `θ(AJ(·) − e')` are `p + Y`, `q + Y`, simple (`zeros_eq_of_good`), so
   `η̃ = (2πi)⁻¹ d log [θ(ℓ − e)/θ(ℓ − e')]` is a `MeroDiff` (`ThirdData.mero`) with the same
   principal parts as `η` (removable poles at `Y`);
3. `∫_{A_k} η̃ = n_k ∈ ℤ`, `∫_{B_k} η̃ ∈ v_k + ℤ` (`loop_period`, quasi-periodicity of `θ`);
4. `η − η̃ + Σ nⱼ ωⱼ` has vanishing principal parts, hence is a holomorphic form
   (`exists_holForm_of_principal_zero`) with zero A-periods, hence `0` (`aPeriods_injective`);
5. so `(∫_{B_k} η)_k = v + n' − Ω n ≡ v`, i.e. `[(∫_{B_k} η)_k] = AJ_q(p)`.
-/

@[expose] public noncomputable section

open Set Complex Filter Matrix MeasureTheory
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta ArithCoh.Theta.NondegChainMarking

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The image of a chart segment on the surface. -/
def segImage (i : S.ι) (γ : ℝ → ℂ) : Set M := (S.chart i).symm '' (γ '' Icc 0 1)

theorem segImage_closed_thin (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    IsClosed (segImage i γ) ∧ interior (segImage (S := S) i γ) = ∅ := by
  have hsub : γ '' Icc 0 1 ⊆ (S.chart i).target := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmem (by rwa [uIcc_of_le zero_le_one])
  refine ⟨?_, interior_chartImage_eq_empty i hγ hsub⟩
  exact ((isCompact_Icc.image hγ.continuous).image_of_continuousOn
    ((S.chart i).continuousOn_symm.mono hsub)).isClosed

end ArithCoh.Theta.Reciprocity

namespace ArithCoh.Theta.NondegChainMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.Reciprocity

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The A/B loops of the marking. -/
def abLoop (m : NondegChainMarking S κ) : κ ⊕ κ → ChartLoop S
  | Sum.inl k => m.a k
  | Sum.inr k => m.b k

/-- The segments of all marking loops. -/
abbrev Seg (m : NondegChainMarking S κ) : Type _ := Σ c : κ ⊕ κ, Fin ((m.abLoop c).len + 1)

instance (m : NondegChainMarking S κ) : Fintype m.Seg := by
  unfold Seg; infer_instance

/-- The image of a marking segment. -/
def segSet (m : NondegChainMarking S κ) (s : m.Seg) : Set M :=
  segImage ((m.abLoop s.1).chain.index s.2) ((m.abLoop s.1).chain.curve s.2)

theorem mem_segSet (m : NondegChainMarking S κ) (c : κ ⊕ κ) (k : Fin ((m.abLoop c).len + 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((S.chart ((m.abLoop c).chain.index k)).symm ((m.abLoop c).chain.curve k t)) ∈
      m.segSet ⟨c, k⟩ :=
  ⟨_, ⟨t, ht, rfl⟩, rfl⟩

variable (m : NondegChainMarking S κ)

open scoped Classical in
/-- **(R2) in positive genus.** -/
theorem thirdKindReciprocity_of_genus_pos (hg : 0 < genus S) : ThirdKindReciprocity m := by
  classical
  intro η p q hpq hP hdbl hresp hresq hav hA
  set Ω := m.periodMatrix
  set ω := m.normalizedBasis
  -- 1. the generic auxiliary divisor
  set eqv := Fintype.equivFin m.Seg
  set K : Fin (Fintype.card m.Seg) → Set M := fun c => m.segSet (eqv.symm c)
  have hK : ∀ c, IsClosed (K c) ∧ interior (K c) = ∅ := fun c =>
    segImage_closed_thin _ ((m.abLoop (eqv.symm c).1).chain.smooth _)
      ((m.abLoop (eqv.symm c).1).chain.mem _)
  obtain ⟨Y, hgp, hgq, hYinj, hYK, hYp, hYq⟩ :=
    m.exists_generic q hg p q K (fun c => (hK c).1) (fun c => (hK c).2)
  -- 2. the lifts
  obtain ⟨e', he'⟩ := Jac.mk_surjective _
    (m.abelJacobi q q + m.riemannConst₀ q + m.ajSum q Y)
  obtain ⟨v, hv⟩ := Jac.mk_surjective _ (m.abelJacobi q p)
  set e := e' + v
  have he : Jac.mk Ω e = m.abelJacobi q p + m.riemannConst₀ q + m.ajSum q Y := by
    show Jac.mk m.periodMatrix (e' + v) = _
    rw [map_add, he', hv, m.abelJacobi_self]
    abel
  have hZ := m.zeros_eq_of_good q hg p Y hYinj hYp e he (he ▸ hgp)
  have hZ' := m.zeros_eq_of_good q hg q Y hYinj hYq e' he' (he' ▸ hgq)
  set Yset : Finset M := Finset.univ.image Y
  have hmemY : ∀ x, x ∈ Yset ↔ ∃ i, Y i = x := fun x => by simp [Yset]
  let D : ThirdData m q :=
    { p := p, q := q, Yset := Yset, e := e, e' := e', hpq := hpq
      hpY := fun h => by obtain ⟨i, hi⟩ := (hmemY p).1 h; exact hYp i hi
      hqY := fun h => by obtain ⟨i, hi⟩ := (hmemY q).1 h; exact hYq i hi
      he := hZ.1, he' := hZ'.1
      zeros := fun x => by rw [hZ.2.1, hmemY]
      zeros' := fun x => by rw [hZ'.2.1, hmemY]
      ord := fun x hx => hZ.2.2 x (by rwa [← hmemY])
      ord' := fun x hx => hZ'.2.2 x (by rwa [← hmemY]) }
  have hηav : ∀ c : κ ⊕ κ, η.AvoidsPoles (m.abLoop c).chain := by
    rintro (k | k)
    · exact (hav k).1
    · exact (hav k).2
  have hDav : ∀ c, D.mero.AvoidsPoles (m.abLoop c).chain := by
    intro c k t ht hx
    rw [D.mero_poles, D.mem_poles] at hx
    have hη := hηav c k t ht
    rw [hP] at hη
    rcases hx with h | h | h
    · exact hη (by rw [h]; simp [D])
    · exact hη (by rw [h]; simp [D])
    · obtain ⟨i, hi⟩ := (hmemY _).1 h
      refine hYK i (eqv ⟨c, k⟩) ?_
      simp only [K, Equiv.symm_apply_apply]
      rw [hi]
      exact m.mem_segSet c k ht
  -- 3. periods of `ω` and of `η̃`
  have hiv0 : intVec (0 : κ → ℤ) = 0 := by funext i; simp [intVec]
  have hAω : ∀ k, abelJacobiVec ω (m.a k).chain = intVec (Pi.single k 1) + Ω *ᵥ intVec 0 := by
    intro k
    funext j
    have := m.normalizedBasis_spec.1 k j
    change m.toChainMarking.A k (ω j) = _
    rw [this]
    by_cases hkj : k = j
    · subst hkj; simp [hiv0, intVec]
    · simp [hiv0, intVec, hkj, Pi.single_apply, Ne.symm hkj]
  have hBω : ∀ k, abelJacobiVec ω (m.b k).chain = intVec 0 + Ω *ᵥ intVec (Pi.single k 1) := by
    intro k
    funext j
    change m.toChainMarking.B k (ω j) = _
    rw [← m.normalizedBasis_spec.2 k j]
    simp only [intVec, Pi.add_apply, Pi.zero_apply, Int.cast_zero, zero_add, mulVec, dotProduct,
      Pi.single_apply, Int.cast_ite, Int.cast_one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (m.isSiegel.1.apply j k)
  choose nA hnA using fun k => D.loop_period (m.a k) (hDav (Sum.inl k)) _ _ (hAω k)
  choose nB hnB using fun k => D.loop_period (m.b k) (hDav (Sum.inr k)) _ _ (hBω k)
  have hev : D.e - D.e' = v := by simp [D, e]
  have hnA' : ∀ k, D.mero.chainIntegral (m.a k).chain = nA k := by
    intro k; rw [hnA k]; simp [thetaPair, intVec]
  have hnB' : ∀ k, D.mero.chainIntegral (m.b k).chain = v k + nB k := by
    intro k
    rw [hnB k, hev]
    simp [thetaPair, intVec, Pi.single_apply]
  -- 4. the difference is a holomorphic form
  set F : holForms S := ∑ j, (nA j : ℂ) • ω j
  set Dif := (η.sub D.mero).addHol F
  have hpres : ∀ x, η.pres x = D.mero.pres x := by
    intro x
    have hx1 : η.pres x = if x = p then (2 * π * I)⁻¹ else if x = q then -(2 * π * I)⁻¹ else 0 := by
      unfold MeroDiff.pres
      by_cases hxp : x = p
      · subst hxp; simp [hP, hresp]
      · by_cases hxq : x = q
        · subst hxq; simp [hP, hresq, hxp]
        · simp [hP, hxp, hxq]
    have hx2 : D.mero.pres x =
        if x = p then (2 * π * I)⁻¹ else if x = q then -(2 * π * I)⁻¹ else 0 := by
      unfold MeroDiff.pres
      by_cases hx : x ∈ D.mero.poles
      · rw [if_pos hx]; rfl
      · rw [if_neg hx]
        have hxp : x ≠ p := fun hxp => hx (by
          rw [D.mero_poles, D.mem_poles]; exact Or.inl hxp)
        have hxq : x ≠ q := fun hxq => hx (by
          rw [D.mero_poles, D.mem_poles]; exact Or.inr (Or.inl hxq))
        rw [if_neg hxp, if_neg hxq]
    rw [hx1, hx2]
  have h0 : ∀ x ∈ Dif.poles, Dif.res x = 0 ∧ Dif.dbl x = 0 := by
    intro x _
    refine ⟨?_, ?_⟩
    · change η.pres x - D.mero.pres x = 0
      rw [hpres, sub_self]
    · change η.pdbl x - D.mero.pdbl x = 0
      simp [MeroDiff.pdbl, hdbl, D.mero_dbl]
  obtain ⟨H, hH⟩ := Dif.exists_holForm_of_principal_zero h0
  have hchain : ∀ c, chartChainIntegral S (m.abLoop c).chain H =
      η.chainIntegral (m.abLoop c).chain - D.mero.chainIntegral (m.abLoop c).chain +
        ∑ j, (nA j : ℂ) * chartChainIntegral S (m.abLoop c).chain (ω j) := by
    intro c
    have hsav : (η.sub D.mero).AvoidsPoles (m.abLoop c).chain := by
      intro k t ht hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hηav c k t ht h
      · exact hDav c k t ht h
    rw [← Dif.chainIntegral_eq_of_eqOn H hsav hH, MeroDiff.chainIntegral_addHol _ _ hsav,
      MeroDiff.chainIntegral_sub _ _ (hηav c) (hDav c)]
    simp only [F, map_sum, map_smul, smul_eq_mul]
  -- zero A-periods
  have hHA : ∀ k, m.toChainMarking.A k H = 0 := by
    intro k
    have := hchain (Sum.inl k)
    simp only [abLoop] at this
    change chartChainIntegral S (m.a k).chain H = 0
    rw [this, hA k, hnA' k]
    have hs : ∑ j, (nA j : ℂ) * chartChainIntegral S (m.a k).chain (ω j) = nA k := by
      have : ∀ j, chartChainIntegral S (m.a k).chain (ω j) = if k = j then 1 else 0 :=
        fun j => m.normalizedBasis_spec.1 k j
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    change (0 : ℂ) - _ + ∑ j, (nA j : ℂ) * chartChainIntegral S (m.a k).chain (ω j) = 0
    rw [hs]
    ring
  have hH0 : H = 0 := m.toChainMarking.aPeriods_injective (by
    rw [map_zero]; funext k; exact hHA k)
  -- 5. the B-periods
  have hBk : ∀ k, η.chainIntegral (m.b k).chain =
      v k + nB k - ∑ j, Ω k j * (nA j : ℂ) := by
    intro k
    have := hchain (Sum.inr k)
    simp only [abLoop] at this
    rw [hH0, map_zero, hnB' k] at this
    have hs : ∀ j, chartChainIntegral S (m.b k).chain (ω j) = Ω k j :=
      fun j => (m.normalizedBasis_spec.2 k j).symm
    simp only [hs] at this
    have hc : ∑ j, (nA j : ℂ) * Ω k j = ∑ j, Ω k j * (nA j : ℂ) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hc] at this
    linear_combination -this
  rw [← hv]
  refine (Jac.mk_eq_mk_iff _ _ _).2 ((mem_periodLattice_iff _ _).2 ⟨nB, -nA, ?_⟩)
  funext k
  simp only [Pi.sub_apply, hBk, Pi.add_apply, intVec, mulVec, dotProduct, Pi.neg_apply,
    Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **(R2) First/third-kind reciprocity** for every non-degenerate chain marking (any genus). -/
theorem thirdKindReciprocity : ThirdKindReciprocity m := by
  rcases Nat.eq_zero_or_pos (genus S) with h0 | hg
  · intro η p q _ _ _ _ _ _ _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (m.card_eq_genus.trans h0)
    obtain ⟨w, hw⟩ := Jac.mk_surjective _ (m.abelJacobi q p)
    rw [← hw]
    congr 1
    funext k
    exact isEmptyElim k
  · exact m.thirdKindReciprocity_of_genus_pos hg

end ArithCoh.Theta.NondegChainMarking
