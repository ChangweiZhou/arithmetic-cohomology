module

public import RequestProject.Theta.Support.ReciprocityThetaSecond

/-!
# Theta route to reciprocity, layer 6: **(R3)** assembly

* **`fderiv_theta_eq_zero_of_mem_Y`**: for `e ≡ AJ(w) + κ₀ + AJ(Y)` and every point `Yᵢ`,
  `∂_{ω(c_w)} θ(ℓ_{Yᵢ} − e) = 0` (by Riemann's theorem `θ(ℓ_{Yᵢ} − e_p) = 0` for the whole family
  `e_p ≡ AJ(p) + κ₀ + AJ(Y)`, `p` near `w`; differentiate at `p = w`);
* **`NondegChainMarking.secondKindReciprocity`**: `SecondKindReciprocity m` for every
  non-degenerate chain marking on a compact, Hausdorff, preconnected surface (genus `0`: `κ`
  is empty).
-/

@[expose] public noncomputable section

open Set Complex Filter Matrix MeasureTheory
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.NondegChainMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.Reciprocity

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

variable (m : NondegChainMarking S κ)

/-- **The residues at `Y` vanish.** -/
theorem fderiv_theta_eq_zero_of_mem_Y (p₀ : M) (hg : 0 < genus S) (w : M)
    (Y : Fin (genus S - 1) → M) {e : κ → ℂ}
    (he : Jac.mk _ e = m.abelJacobi p₀ w + m.riemannConst₀ p₀ + m.ajSum p₀ Y) (i : Fin (genus S - 1))
    {ℓ : κ → ℂ} (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ (Y i)) :
    fderiv ℂ (riemannTheta m.periodMatrix) (ℓ - e)
      (omegaVec m (atlasChartIdx S w) (ctr S w)) = 0 := by
  set j := atlasChartIdx S w
  set c := ctr S w
  have hws : w ∈ (S.chart j).source := mem_atlasChartIdx S w
  have hz : c ∈ (S.chart j).target := (S.chart j).map_source hws
  have hsw : (S.chart j).symm c = w := (S.chart j).left_inv hws
  obtain ⟨r, hr, L, hL, hd⟩ := exists_lift_ball (m := m) (p₀ := p₀) j hz
  have hc0 : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  set inner := fun z => ℓ - (e + (L z - L c))
  have hzero : ∀ z ∈ Metric.ball c r, riemannTheta m.periodMatrix (inner z) = 0 := by
    intro z hzr
    rw [← mk_mem_thetaDivisor_iff m.isSiegel.1]
    have h := (m.zeros_of_riemann p₀ hg ((S.chart j).symm z) Y).2 i
    have hmk : Jac.mk m.periodMatrix (inner z) = m.abelJacobi p₀ (Y i) -
        (m.abelJacobi p₀ ((S.chart j).symm z) + m.ajSum p₀ Y + m.riemannConst₀ p₀) := by
      simp only [inner, map_sub, map_add, hℓ, he, hL.mk_eq hzr, hL.mk_eq hc0, hsw]
      abel
    rw [hmk]
    exact h
  have hin : HasDerivAt inner (-(omegaVec m j c)) c := by
    have := (((hd c hc0).sub_const (L c)).const_add e).const_sub ℓ
    simpa [inner] using this
  have hinc : inner c = ℓ - e := by simp [inner]
  have hθ := ((riemannTheta_differentiable m.isSiegel.2) (inner c)).hasFDerivAt
  have hcomp := hθ.comp_hasDerivAt c hin
  have hconst : HasDerivAt (riemannTheta m.periodMatrix ∘ inner) 0 c := by
    refine (hasDerivAt_const c (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hc0] with z hz'
    exact hzero z hz'
  have := hcomp.unique hconst
  rw [hinc, map_neg, neg_eq_zero] at this
  exact this

open scoped Classical in
/-- **(R3) in positive genus.** -/
theorem secondKindReciprocity_of_genus_pos (hg : 0 < genus S) : SecondKindReciprocity m := by
  classical
  intro η w hP hres hdbl hav hA
  set Ω := m.periodMatrix
  set ω := m.normalizedBasis
  -- the generic auxiliary divisor
  set eqv := Fintype.equivFin m.Seg
  set K : Fin (Fintype.card m.Seg) → Set M := fun c => m.segSet (eqv.symm c)
  have hK : ∀ c, IsClosed (K c) ∧ interior (K c) = ∅ := fun c =>
    segImage_closed_thin _ ((m.abLoop (eqv.symm c).1).chain.smooth _)
      ((m.abLoop (eqv.symm c).1).chain.mem _)
  obtain ⟨Y, hgw, -, hYinj, hYK, hYw, -⟩ :=
    m.exists_generic w hg w w K (fun c => (hK c).1) (fun c => (hK c).2)
  obtain ⟨e, he⟩ := Jac.mk_surjective _ (m.abelJacobi w w + m.riemannConst₀ w + m.ajSum w Y)
  have hZ := m.zeros_eq_of_good w hg w Y hYinj hYw e he (he ▸ hgw)
  set Yset : Finset M := Finset.univ.image Y
  have hmemY : ∀ x, x ∈ Yset ↔ ∃ i, Y i = x := fun x => by simp [Yset]
  let D : SecondData m w :=
    { w := w, Yset := Yset, e := e
      hwY := fun h => by obtain ⟨i, hi⟩ := (hmemY w).1 h; exact hYw i hi
      he := hZ.1
      zeros := fun x => by rw [hZ.2.1, hmemY]
      ord := fun x hx => hZ.2.2 x (by rwa [← hmemY])
      vanish := fun y hy ℓ hℓ => by
        obtain ⟨i, rfl⟩ := (hmemY y).1 hy
        exact m.fderiv_theta_eq_zero_of_mem_Y w hg w Y he i hℓ }
  have hηav : ∀ c : κ ⊕ κ, η.AvoidsPoles (m.abLoop c).chain := by
    rintro (k | k)
    · exact (hav k).1
    · exact (hav k).2
  have hDav : ∀ c, D.mero.AvoidsPoles (m.abLoop c).chain := by
    intro c k t ht hx
    rw [D.mero_poles, D.mem_poles] at hx
    have hη := hηav c k t ht
    rw [hP] at hη
    rcases hx with h | h
    · exact hη (by rw [h]; simp [D])
    · obtain ⟨i, hi⟩ := (hmemY _).1 h
      refine hYK i (eqv ⟨c, k⟩) ?_
      simp only [K, Equiv.symm_apply_apply]
      rw [hi]
      exact m.mem_segSet c k ht
  -- periods of `ω`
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
  have hDA : ∀ k, D.mero.chainIntegral (m.a k).chain = 0 := by
    intro k
    rw [D.loop_period (m.a k) (hDav (Sum.inl k)) _ _ (hAω k)]
    simp [thetaPair, intVec]
  have hDB : ∀ k, D.mero.chainIntegral (m.b k).chain =
      2 * π * I * (m.normalizedBasis k).1 (atlasChartIdx S w) (ctr S w) := by
    intro k
    rw [D.loop_period (m.b k) (hDav (Sum.inr k)) _ _ (hBω k)]
    simp [thetaPair, intVec, Pi.single_apply, SecondData.u, omegaVec, D]
  -- the difference is a holomorphic form
  set Dif := η.sub D.mero
  have h0 : ∀ x ∈ Dif.poles, Dif.res x = 0 ∧ Dif.dbl x = 0 := by
    intro x _
    refine ⟨?_, ?_⟩
    · change η.pres x - D.mero.pres x = 0
      have h1 : η.pres x = 0 := by
        unfold MeroDiff.pres
        split_ifs with h
        · rw [hP, Finset.mem_singleton] at h
          rw [h, hres]
        · rfl
      have h2 : D.mero.pres x = 0 := by
        unfold MeroDiff.pres
        split_ifs <;> rfl
      rw [h1, h2, sub_self]
    · change η.pdbl x - D.mero.pdbl x = 0
      have h1 : η.pdbl x = if x = w then 1 else 0 := by
        unfold MeroDiff.pdbl
        by_cases hxw : x = w
        · subst hxw; simp [hP, hdbl]
        · simp [hP, hxw]
      have h2 : D.mero.pdbl x = if x = w then 1 else 0 := by
        unfold MeroDiff.pdbl
        by_cases hx : x ∈ D.mero.poles
        · rw [if_pos hx]; rfl
        · rw [if_neg hx]
          have hxw : x ≠ w := fun hxw => hx (by
            rw [D.mero_poles, D.mem_poles]; exact Or.inl hxw)
          rw [if_neg hxw]
      rw [h1, h2, sub_self]
  obtain ⟨H, hH⟩ := Dif.exists_holForm_of_principal_zero h0
  have hchain : ∀ c, chartChainIntegral S (m.abLoop c).chain H =
      η.chainIntegral (m.abLoop c).chain - D.mero.chainIntegral (m.abLoop c).chain := by
    intro c
    have hsav : Dif.AvoidsPoles (m.abLoop c).chain := by
      intro k t ht hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hηav c k t ht h
      · exact hDav c k t ht h
    rw [← Dif.chainIntegral_eq_of_eqOn H hsav hH, MeroDiff.chainIntegral_sub _ _ (hηav c) (hDav c)]
  have hHA : ∀ k, m.toChainMarking.A k H = 0 := by
    intro k
    have := hchain (Sum.inl k)
    simp only [abLoop] at this
    change chartChainIntegral S (m.a k).chain H = 0
    rw [this, hA k, hDA k, sub_zero]
  have hH0 : H = 0 := m.toChainMarking.aPeriods_injective (by
    rw [map_zero]; funext k; exact hHA k)
  intro k
  have := hchain (Sum.inr k)
  simp only [abLoop] at this
  rw [hH0, map_zero, hDB k] at this
  linear_combination -this

/-- **(R3) First/second-kind reciprocity** for every non-degenerate chain marking (any genus). -/
theorem secondKindReciprocity : SecondKindReciprocity m := by
  rcases Nat.eq_zero_or_pos (genus S) with h0 | hg
  · intro η w _ _ _ _ _ k
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (m.card_eq_genus.trans h0)
    exact isEmptyElim k
  · exact m.secondKindReciprocity_of_genus_pos hg

end ArithCoh.Theta.NondegChainMarking
