import RequestProject.Deligne.DualRank
import RequestProject.Deligne.CohModel

/-!
# Serre duality for the Weierstrass family in two-chart Čech form (D4b-2b)

Over any nontrivial commutative ring `k`, including singular fibres. We use the branch's two
charts `D₊(Y)` (`YRing W`) and `D₊(Z)` (`ZRing W`) of the projective Weierstrass cubic, the
overlap `OvRing W`, and the Čech complex `cechD W` of `𝒪`.

* `IsQIso.of_comp_left`: two-out-of-three. If `f` and `g ∘ f` are quasi-isomorphisms and `g` is a
  chain map, then `g` is a quasi-isomorphism.
* **The residue on the overlap**: `wRes c c' = coeffXi(c · c')`, the coefficient of
  `ξ = x²/y` in the monomial basis. The residue theorem on the cover is
  `wRes_van0`/`wRes_van1`: products of functions regular on one chart have no `ξ`-component
  (`main`-branch `coeffXi_resY`, `coeffXi_resZ`).
* **`weierstrass_isSerreDuality`**: for `L = 𝒪` and `L' = ω`, the residue pairing induces a
  quasi-isomorphism `C(ω) → P^∨[−1]` onto the dual of the perfect model `P = [H⁰ →0 H¹]`. Here
  `ω` is identified with `𝒪` through the invariant differential `η`, the chart generators of
  `Omega.lean`, so its Čech data in the `η`-frame are those of `𝒪`. On the generators `(1, 1)`
  and `ξ` the Gram value is `coeffXi(ξ) = 1`.
* **`weierstrassSerreDet`**: `det Rf_* ω ≅ det Rf_* 𝒪`, via `serreDet'`.
-/

noncomputable section

open TensorProduct Module ArithCoh.UniversalWeierstrass

namespace ArithCoh.Deligne

/-! ### Two-out-of-three for quasi-isomorphisms -/

section TwoOfThree

variable {R : Type*} [CommRing R] {P0 P1 C0 C1 T0 T1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dC : C0 →ₗ[R] C1} {dT : T0 →ₗ[R] T1}
  {f0 : P0 →ₗ[R] C0} {f1 : P1 →ₗ[R] C1} {g0 : C0 →ₗ[R] T0} {g1 : C1 →ₗ[R] T1}

/-- **Two-out-of-three**: `f` and `g ∘ f` quasi-isomorphisms, `g` a chain map ⟹ `g` is one. -/
theorem IsQIso.of_comp_left (hf : IsQIso dP dC f0 f1) (hg : g1 ∘ₗ dC = dT ∘ₗ g0)
    (hgf : IsQIso dP dT (g0 ∘ₗ f0) (g1 ∘ₗ f1)) : IsQIso dC dT g0 g1 where
  inj c c' hcc := by
    rw [← sub_eq_zero]
    have h1 : dC (c - c') = 0 := by
      have := congrArg Prod.fst hcc; simp only [coneIn_apply] at this; rw [map_sub, this, sub_self]
    have h2 : g0 (c - c') = 0 := by
      have := congrArg Prod.snd hcc; simp only [coneIn_apply] at this; rw [map_sub, this, sub_self]
    obtain ⟨x, hx⟩ := (hf.exact ((0 : P1), c - c')).mp (by simp [h1])
    simp only [coneIn_apply, Prod.mk.injEq] at hx
    have hx0 : x = 0 := hgf.inj (show coneIn dP (g0 ∘ₗ f0) x = coneIn dP (g0 ∘ₗ f0) 0 by
      simp [coneIn_apply, hx.1, hx.2, h2])
    rw [← hx.2, hx0, map_zero]
  exact := by
    intro w
    constructor
    · intro hw
      simp only [coneOut_apply, sub_eq_zero] at hw
      obtain ⟨⟨y', q'⟩, hyq⟩ := hf.surj w.1
      simp only [coneOut_apply] at hyq
      have hf1 : f1 y' = w.1 + dC q' := by rw [← hyq]; abel
      have hgd : g1 (dC q') = dT (g0 q') := LinearMap.congr_fun hg q'
      have e : g1 (f1 y') - dT (w.2 + g0 q') = 0 := by
        rw [hf1, map_add, hgd, hw, map_add, sub_self]
      obtain ⟨x, hx⟩ := (hgf.exact (y', w.2 + g0 q')).mp (by simpa using e)
      simp only [coneIn_apply, Prod.mk.injEq, LinearMap.comp_apply] at hx
      refine ⟨f0 x - q', ?_⟩
      ext
      · show dC (f0 x - q') = w.1
        rw [map_sub, ← hf.comm, hx.1, ← hyq]
      · show g0 (f0 x - q') = w.2
        rw [map_sub, hx.2, add_sub_cancel_right]
    · rintro ⟨c, rfl⟩
      simp only [coneIn_apply, coneOut_apply]
      rw [← LinearMap.comp_apply g1, hg, LinearMap.comp_apply, sub_self]
  surj z := by
    obtain ⟨⟨y, q⟩, h⟩ := hgf.surj z
    exact ⟨(f1 y, q), by simpa using h⟩

end TwoOfThree

/-! ### Rank-one Gram maps -/

lemma bijective_of_rank_one_gram {k A B : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (eA : A ≃ₗ[k] k) (eB : B ≃ₗ[k] k) (G : A →ₗ[k] Module.Dual k B)
    (hG : G (eA.symm 1) (eB.symm 1) = 1) : Function.Bijective G := by
  have formula : ∀ a b, G a b = eA a * eB b := by
    intro a b
    have ha : a = eA a • eA.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, eA.symm_apply_apply]
    have hb : b = eB b • eB.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, eB.symm_apply_apply]
    have h : G (eA a • eA.symm 1) (eB b • eB.symm 1) = eA a * eB b := by
      rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, hG, smul_eq_mul, smul_eq_mul, mul_one,
        mul_comm]
    rwa [← ha, ← hb] at h
  constructor
  · intro a a' h
    apply eA.injective
    have := LinearMap.congr_fun h (eB.symm 1)
    rwa [formula, formula, eB.apply_symm_apply, mul_one, mul_one] at this
  · intro φ
    refine ⟨eA.symm (φ (eB.symm 1)), LinearMap.ext fun b => ?_⟩
    rw [formula, eA.apply_symm_apply]
    conv_rhs => rw [show b = eB b • eB.symm 1 by
      rw [← map_smul, smul_eq_mul, mul_one, eB.symm_apply_apply]]
    rw [map_smul, smul_eq_mul, mul_comm]

/-! ### The Weierstrass data -/

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **The residue on the overlap**: `(c, c') ↦` the `ξ = x²/y` coefficient of `c c'`. -/
def wRes : OvRing W →ₗ[k] OvRing W →ₗ[k] k :=
  LinearMap.compr₂ (LinearMap.mul k (OvRing W)) (coeffXi W)

@[simp] lemma wRes_apply (c c' : OvRing W) : wRes W c c' = coeffXi W (c * c') := rfl

theorem wRes_van0 (g g' : YRing W) : wRes W (resY W g) (resY W g') = 0 := by
  rw [wRes_apply, ← map_mul]; exact coeffXi_resY W _

theorem wRes_van1 (f f' : ZRing W) : wRes W (resZ W f) (resZ W f') = 0 := by
  rw [wRes_apply, ← map_mul]; exact coeffXi_resZ W _

/-- The Čech complex in two-chart form: chart `0` is `D₊(Y)`, chart `1` is `D₊(Z)`. -/
lemma cechD_swap (x : ZRing W × YRing W) :
    cechD W x = cech2 (resY W).toLinearMap (resZ W).toLinearMap (x.2, x.1) := by
  obtain ⟨f, g⟩ := x
  simp [cechD_apply]

/-- The model `[H⁰ →0 H¹] → C(𝒪)` in two-chart form. -/
abbrev wu0 : H0 W →ₗ[k] YRing W × ZRing W :=
  (LinearEquiv.prodComm k (ZRing W) (YRing W)).toLinearMap ∘ₗ (H0 W).subtype

theorem w_model_isQIso :
    IsQIso (0 : H0 W →ₗ[k] H1 W) (cech2 (resY W).toLinearMap (resZ W).toLinearMap) (wu0 W)
      (h1Sec W) := by
  have h := weierstrass_cohModel_isQIso W
  have hs := isQIso_of_iso (LinearEquiv.prodComm k (ZRing W) (YRing W)) (LinearEquiv.refl k _)
    (d := cechD W) (d' := cech2 (resY W).toLinearMap (resZ W).toLinearMap)
    (by refine LinearMap.ext fun x => ?_; simp [cechD_swap])
  exact h.comp hs

theorem weierstrass_isSerreDuality :
    IsSerreDuality (resZ W).toLinearMap (resY W).toLinearMap (resZ W).toLinearMap (wRes W)
      (0 : H0 W →ₗ[k] H1 W) (wu0 W) (h1Sec W) := by
  have hf := w_model_isQIso W
  have hchain := dualComp_chain (resY W).toLinearMap (resZ W).toLinearMap (resY W).toLinearMap
    (resZ W).toLinearMap (wRes W) (0 : H0 W →ₗ[k] H1 W) (wu0 W) (h1Sec W) (wRes_van0 W)
    (wRes_van1 W) hf.comm'
  refine IsQIso.of_comp_left hf hchain.symm ?_
  -- the Gram maps on the generators `(1, 1)` and `ξ`
  have hξ : h1Sec W ((h1Equiv W).symm 1) = ovBasis W i₀ := by
    simp [h1Sec, LinearMap.smulRight_apply]
  have h0one : (h0Equiv W).symm 1 = one0 W := by
    rw [LinearEquiv.symm_apply_eq, h0Equiv_one0]
  have hb0 : Function.Bijective
      ((h1Sec W).dualMap ∘ₗ phi0 (N1 := ZRing W) (resY W).toLinearMap (wRes W) ∘ₗ wu0 W) := by
    refine bijective_of_rank_one_gram (h0Equiv W) (h1Equiv W) _ ?_
    rw [h0one]
    simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, phi0_apply, wRes_apply]
    rw [hξ]
    change coeffXi W (ovBasis W i₀ * resY W 1) = 1
    rw [map_one, mul_one, coeffXi_basis, if_pos rfl]
  have hb1 : Function.Bijective
      ((wu0 W).dualMap ∘ₗ phi1 (M0 := YRing W) (resZ W).toLinearMap (wRes W) ∘ₗ h1Sec W) := by
    refine bijective_of_rank_one_gram (h1Equiv W) (h0Equiv W) _ ?_
    rw [h0one]
    simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, phi1_apply, wRes_apply]
    rw [hξ]
    change coeffXi W (resZ W 1 * ovBasis W i₀) = 1
    rw [map_one, one_mul, coeffXi_basis, if_pos rfl]
  have hdT : dualD (0 : H0 W →ₗ[k] H1 W) = 0 := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    simp [dualD]
  have := isQIso_of_iso (LinearEquiv.ofBijective _ hb0) (LinearEquiv.ofBijective _ hb1)
    (d := (0 : H0 W →ₗ[k] H1 W)) (d' := dualD (0 : H0 W →ₗ[k] H1 W)) (by rw [hdT]; simp)
  simpa only [LinearMap.comp_assoc] using this

/-- **Serre duality on determinant lines for the Weierstrass family**:
`det Rf_* ω ≅ det Rf_* 𝒪` (`ω` in the `η`-frame). -/
def weierstrassSerreDet :
    detCx (R := k) (H0 W) (H1 W) 1 1 ≃ₗ[k] detCx (R := k) (H0 W) (H1 W) 1 1 :=
  serreDet' (weierstrass_isSerreDuality W) (w_model_isQIso W) (weierstrass_H0_rank W)
    (weierstrass_H1_rank W) (weierstrass_H0_rank W) (weierstrass_H1_rank W)

end ArithCoh.Deligne
