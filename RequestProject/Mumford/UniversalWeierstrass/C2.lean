import RequestProject.Mumford.UniversalWeierstrass.C2Det

/-!
# The localized second Chern class `𝒪(Δ) = ⟨c₂(T_π)⟩` of the Weierstrass family (I4)

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §16 and the committed receipt.

**Definition (no discriminant involved).**
* The singular locus is `Z = V(Fitt₁ Ω_{E/S})` (`singIdealZ`). Here `Fitt₁ Ω` is the Fitting ideal
  of the cokernel of the non-split two-term cotangent complex `I/I² → Ω_P ⊗ O`
  (`Infrastructure/SingularLocus.lean`). It does not depend on the presentation (Fitting's lemma).
* The localized `c₂` is the ideal `Fitt₀^{O_S}(π_* O_Z)` (`c2Ideal`). It is the determinant of
  `π_* O_Z` in the sense of Knudsen–Mumford.
* `𝒪(Δ)_{c₂} = c2Ideal^∨`, with canonical section the inclusion `c2Ideal ⊆ O_S` (`c2Line`,
  `c2Section`).

**Theorems.**
* `singIdealZ_eq`: `Fitt₁ Ω = (F_x, F_y)`, the Jacobian ideal.
* `mem_JZ_iff`: `π_* O_Z` has the square presentation `0 → k⁶ --P--> k⁶ → O_Z → 0`.
  This uses the decomposition `O(D₊Z) = ⊕ k·m_j ⊕ H·O(D₊Z)`.
* `c2Ideal_eq`: **`Fitt₀(π_* O_Z) = (Δ)`**, since `det P = −Δ` (`PmZ_det`). So `𝒪(Δ)_{c₂}` is the
  Weierstrass discriminant line `𝒪(div Δ)` (`c2Line_equiv`, which matches the canonical sections).
  The node computation `node_c2` (`Infrastructure/Node.lean`) shows that each node contributes
  `(π)` with multiplicity one.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- The Jacobian ideal `(F_x, F_y)` of the affine chart. -/
abbrev JZ : Ideal (ZRing W) := Ideal.span {FxZ W, FyZ W}

lemma HZ_eq : HZ W = xZ W * FxZ W - yZ W * FyZ W := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [HZ, FxZ, FyZ, map_sub, map_add, map_mul, map_pow, map_ofNat, resZ_xZ, resZ_yZ,
    resZ_cZ]
  linear_combination (-2 : OvRing W) * hr

lemma HZ_mem_JZ : HZ W ∈ JZ W := by
  rw [HZ_eq, Ideal.mem_span_pair]
  exact ⟨xZ W, -yZ W, by ring⟩

lemma FxZ_monZ (j : Fin 6) :
    FxZ W * monZ W j = ∑ i, MxZ W i j • monZ W i + HZ W * qxZ W j := by
  fin_cases j
  · exact FxZ_monZ_0 W
  · exact FxZ_monZ_1 W
  · exact FxZ_monZ_2 W
  · exact FxZ_monZ_3 W
  · exact FxZ_monZ_4 W
  · exact FxZ_monZ_5 W

lemma FyZ_monZ (j : Fin 6) :
    FyZ W * monZ W j = ∑ i, MyZ W i j • monZ W i + HZ W * qyZ W j := by
  fin_cases j
  · exact FyZ_monZ_0 W
  · exact FyZ_monZ_1 W
  · exact FyZ_monZ_2 W
  · exact FyZ_monZ_3 W
  · exact FyZ_monZ_4 W
  · exact FyZ_monZ_5 W

lemma linMon_mulVec (M : Matrix (Fin 6) (Fin 6) k) (a : Fin 6 → k) :
    linMon W (M.mulVec a) = ∑ j, a j • ∑ i, M i j • monZ W i := by
  rw [linMon_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

lemma linMon_mul_FxZ (a : Fin 6 → k) :
    linMon W a * FxZ W = linMon W ((MxZ W).mulVec a) + HZ W * ∑ j, a j • qxZ W j := by
  rw [linMon_mulVec, linMon_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_comm (monZ W j), FxZ_monZ, smul_add, mul_smul_comm]

lemma linMon_mul_FyZ (a : Fin 6 → k) :
    linMon W a * FyZ W = linMon W ((MyZ W).mulVec a) + HZ W * ∑ j, a j • qyZ W j := by
  rw [linMon_mulVec, linMon_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_comm (monZ W j), FyZ_monZ, smul_add, mul_smul_comm]

/-- **The presentation of `π_* O_Z`**: `∑ c_j m_j ∈ (F_x, F_y) ⇔ c ∈ P·k⁶`. -/
theorem mem_JZ_iff (c : Fin 6 → k) :
    linMon W c ∈ JZ W ↔ c ∈ LinearMap.range (PmZ W).mulVecLin := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h
    obtain ⟨ub, u', hu⟩ := decompZ W u
    obtain ⟨vb, v', hv⟩ := decompZ W v
    have key : linMon W (c - ((MxZ W).mulVec ub + (MyZ W).mulVec vb)) =
        HZ W * (∑ j, ub j • qxZ W j + u' * FxZ W + ∑ j, vb j • qyZ W j + v' * FyZ W) := by
      rw [map_sub, map_add, ← huv, hu, hv, add_mul, add_mul, linMon_mul_FxZ, linMon_mul_FyZ]
      ring
    obtain ⟨-, hc⟩ := indepZ W _ _ key
    rw [sub_eq_zero] at hc
    refine ⟨(XxZ W).mulVec ub + (XyZ W).mulVec vb, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← MxZ_eq, ← MyZ_eq, hc]
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, PmZ_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, map_add]
    refine add_mem ?_ ?_
    · rw [linMon_mulVec]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ ?_
      have : ∑ i, MxZ W i j • monZ W i = FxZ W * monZ W j - HZ W * qxZ W j := by
        rw [FxZ_monZ]; ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (HZ_mem_JZ W))
    · rw [linMon_mulVec]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ ?_
      have : ∑ i, MyZ W i j • monZ W i = FyZ W * monZ W j - HZ W * qyZ W j := by
        rw [FyZ_monZ]; ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Ideal.mul_mem_right _ _ (HZ_mem_JZ W))

/-! ### The singular locus as a Fitting ideal -/

/-- **The singular locus of the affine chart**: `Fitt₁ Ω_{O(D₊Z)/k}`. -/
def singIdealZ : Ideal (ZRing W) :=
  @singIdeal k (ZRing W) _ _ _ 2 (kaehler_finite_of_generators (PZ W))

lemma pderiv_none_Fmv : MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv none (Fmv W)) =
    FxZ W := by
  simp [Fmv, FxZ, MvPolynomial.pderiv_X]
  change _ = 3 * AdjoinRoot.root (zPoly W) ^ 2 + 2 * cZ W W.a₂ * AdjoinRoot.root (zPoly W) +
    cZ W W.a₄ - cZ W W.a₁ * yZ W
  rw [show (PZ W).val none = AdjoinRoot.root (zPoly W) from rfl,
    show (PZ W).val (some ()) = yZ W from rfl]
  ring

lemma pderiv_some_Fmv : MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv (some ()) (Fmv W)) =
    -FyZ W := by
  simp [Fmv, FyZ, MvPolynomial.pderiv_X]
  rw [show (PZ W).val none = AdjoinRoot.root (zPoly W) from rfl,
    show (PZ W).val (some ()) = yZ W from rfl]
  ring

/-- **`Fitt₁ Ω = (F_x, F_y)`.** -/
theorem singIdealZ_eq : singIdealZ W = JZ W := by
  have h := singIdeal_eq (PZ W) (eqnMv (zPoly W)) (adjoinRootPres_ker (zPoly W)) (by simp)
  rw [show Fintype.card (Option Unit) = 2 from rfl] at h
  rw [singIdealZ, h, jacobianIdeal, eqnMv_zPoly]
  have : Set.range (fun i => MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv i (Fmv W))) =
      {FxZ W, -FyZ W} := by
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with _ | ⟨⟨⟩⟩
      · left; exact pderiv_none_Fmv W
      · right; exact pderiv_some_Fmv W
    · rintro (rfl | rfl)
      · exact ⟨none, pderiv_none_Fmv W⟩
      · exact ⟨some (), pderiv_some_Fmv W⟩
  rw [this, Ideal.span_insert, Ideal.span_singleton_neg, ← Ideal.span_insert]

/-! ### `Fitt₀(π_* O_Z) = (Δ)` -/

/-- `k⁶ → π_* O_Z`. -/
def pZ : (Fin 6 → k) →ₗ[k] ZRing W ⧸ singIdealZ W :=
  (Ideal.Quotient.mkₐ k (singIdealZ W)).toLinearMap ∘ₗ linMon W

lemma pZ_surjective : Function.Surjective (pZ W) := by
  intro z
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨c, u, rfl⟩ := decompZ W g
  refine ⟨c, ?_⟩
  simp only [pZ, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [eq_comm, Ideal.Quotient.eq, add_sub_cancel_left, singIdealZ_eq]
  exact Ideal.mul_mem_right _ _ (HZ_mem_JZ W)

lemma ker_pZ : LinearMap.ker (pZ W) = LinearMap.range (PmZ W).mulVecLin := by
  ext c
  rw [LinearMap.mem_ker, ← mem_JZ_iff, ← singIdealZ_eq]
  simp only [pZ, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

instance : Module.Finite k (ZRing W ⧸ singIdealZ W) :=
  Module.Finite.of_surjective _ (pZ_surjective W)

/-- **The localized second Chern class** `Fitt₀^{O_S}(π_* O_Z)` of the singular locus. -/
def c2Ideal : Ideal k := FittingIdeal k (ZRing W ⧸ singIdealZ W) 0

/-- **`Fitt₀(π_* O_Z) = (Δ)`**: the localized `c₂` is the Weierstrass discriminant. -/
theorem c2Ideal_eq : c2Ideal W = Ideal.span {W.Δ} := by
  rw [c2Ideal, FittingIdeal_eq 0 (pZ W) (pZ_surjective W), fitt, Module.finrank_fin_fun,
    Nat.sub_zero, ker_pZ, minorIdeal_range_mulVec, PmZ_det, Ideal.span_singleton_neg]

/-! ### The line `𝒪(Δ) = ⟨c₂(T_π)⟩` -/

/-- **`𝒪(Δ)_{c₂}`**: the dual of the localized `c₂` ideal (`𝒪(D) = I_D^{-1}`). -/
abbrev c2Line := Module.Dual k (c2Ideal W)

/-- Its canonical section, the inclusion `c2Ideal ⊆ O_S`. -/
def c2Section : c2Line W := (c2Ideal W).subtype

/-- The Weierstrass discriminant line `𝒪(div Δ)` and its canonical section. -/
abbrev discLine := Module.Dual k (Ideal.span {W.Δ})

/-- The canonical section of `𝒪(div Δ)`. -/
def discSection : discLine W := (Ideal.span {W.Δ}).subtype

/-- **`⟨c₂(T_π)⟩ = 𝒪(Δ)`**, compatibly with the canonical sections. -/
def c2LineEquiv : c2Line W ≃ₗ[k] discLine W :=
  (LinearEquiv.ofEq _ _ (c2Ideal_eq W)).symm.dualMap

theorem c2LineEquiv_section : c2LineEquiv W (c2Section W) = discSection W := by
  ext x
  rfl

end ArithCoh.UniversalWeierstrass
