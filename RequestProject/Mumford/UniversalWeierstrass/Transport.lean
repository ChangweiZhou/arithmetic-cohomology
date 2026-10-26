import RequestProject.Mumford.UniversalWeierstrass.Lambda

/-!
# Transport of `λ(𝒪)` along an isomorphism of Weierstrass cubics preserving the cover

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

Let `φ : O(D₊Y ∩ D₊Z)_W → O(D₊Y ∩ D₊Z)_{W'}` be a `k`-algebra map of overlap rings that
carries functions regular on `D₊(Z)` (resp. `D₊(Y)`) to functions regular on `D₊(Z)`
(resp. `D₊(Y)`) (hypotheses `hZ`, `hY`). This is how an isomorphism of curves
preserving the standard cover is seen on the overlap. Since the restriction maps are
injective, `φ` determines unique chart maps `zMap`, `yMap`, so `(zMap, yMap, φ)` is a
map of Čech complexes. We construct the induced maps on `H⁰`, `H¹`, `λ(𝒪)` and `λ(𝒪)^{⊗12}`.

If moreover `φ` multiplies the `x²y⁻¹`-coefficient by a unit `c` (`hc`), the induced map on `H¹`
is an isomorphism with `xi ↦ c • xi`, so `ell ↦ c⁻¹ • ell`, and
`mumfordSection W ↦ (c⁻¹)¹² Δ_W • ell^{⊗12}` (`lambdaPow12Map_mumfordSection`).

The hypotheses are properties of the given map `φ`, proved for each actual instance
(`Scaling.lean`, `Translation.lean`); none of them mentions `λ`, `Δ` or the Mumford section.
-/

open Polynomial TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] {W W' : WeierstrassCurve k}
  (φ : OvRing W →ₐ[k] OvRing W')
  (hZ : ∀ f : ZRing W, ∃ f' : ZRing W', φ (resZ W f) = resZ W' f')
  (hY : ∀ g : YRing W, ∃ g' : YRing W', φ (resY W g) = resY W' g')

/-! ### Chart maps -/

/-- The induced map on the affine chart. -/
def zMap : ZRing W →ₗ[k] ZRing W' where
  toFun f := (hZ f).choose
  map_add' a b := resZ_injective W' <|
    (((hZ (a + b)).choose_spec.symm.trans
      (show φ (resZ W (a + b)) = φ (resZ W a) + φ (resZ W b) by rw [map_add, map_add])).trans
      (congrArg₂ (· + ·) (hZ a).choose_spec (hZ b).choose_spec)).trans (map_add _ _ _).symm
  map_smul' c a := resZ_injective W' <|
    (((hZ (c • a)).choose_spec.symm.trans
      (show φ (resZ W (c • a)) = c • φ (resZ W a) by rw [map_smul, map_smul])).trans
      (congrArg (c • ·) (hZ a).choose_spec)).trans (map_smul _ _ _).symm

lemma resZ_zMap (f : ZRing W) : resZ W' (zMap φ hZ f) = φ (resZ W f) := (hZ f).choose_spec.symm

/-- The induced map on the chart at infinity. -/
def yMap : YRing W →ₗ[k] YRing W' where
  toFun g := (hY g).choose
  map_add' a b := resY_injective W' <|
    (((hY (a + b)).choose_spec.symm.trans
      (show φ (resY W (a + b)) = φ (resY W a) + φ (resY W b) by rw [map_add, map_add])).trans
      (congrArg₂ (· + ·) (hY a).choose_spec (hY b).choose_spec)).trans (map_add _ _ _).symm
  map_smul' c a := resY_injective W' <|
    (((hY (c • a)).choose_spec.symm.trans
      (show φ (resY W (c • a)) = c • φ (resY W a) by rw [map_smul, map_smul])).trans
      (congrArg (c • ·) (hY a).choose_spec)).trans (map_smul _ _ _).symm

lemma resY_yMap (g : YRing W) : resY W' (yMap φ hY g) = φ (resY W g) := (hY g).choose_spec.symm

/-- `(zMap, yMap, φ)` is a map of Čech complexes. -/
lemma cechD_map (x : ZRing W × YRing W) :
    cechD W' (zMap φ hZ x.1, yMap φ hY x.2) = φ (cechD W x) := by
  obtain ⟨f, g⟩ := x
  simp only [cechD_apply, resZ_zMap, resY_yMap, map_sub]

/-! ### `H⁰` -/

/-- The induced map on `H⁰`. -/
def h0Map : H0 W →ₗ[k] H0 W' :=
  ((LinearMap.prodMap (zMap φ hZ) (yMap φ hY)).comp (H0 W).subtype).codRestrict (H0 W')
    (fun x => by
      rw [LinearMap.mem_ker]
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.prodMap_apply]
      rw [cechD_map, hx, map_zero])

lemma zMap_one : zMap φ hZ 1 = 1 := resZ_injective W' (by rw [resZ_zMap, map_one, map_one, map_one])

lemma yMap_one : yMap φ hY 1 = 1 := resY_injective W' (by rw [resY_yMap, map_one, map_one, map_one])

lemma h0Map_one0 : h0Map φ hZ hY (one0 W) = one0 W' := by
  apply Subtype.ext
  simp [h0Map, one0, zMap_one, yMap_one]

lemma h0Equiv_h0Map (x : H0 W) : h0Equiv W' (h0Map φ hZ hY x) = h0Equiv W x := by
  have hx : x = h0Equiv W x • one0 W := by
    apply (h0Equiv W).injective
    rw [map_smul, h0Equiv_one0, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [map_smul, h0Map_one0, map_smul, h0Equiv_one0, smul_eq_mul, mul_one]

lemma h0Map_bijective : Function.Bijective (h0Map φ hZ hY) := by
  constructor
  · intro x y h
    have := congrArg (h0Equiv W') h
    rw [h0Equiv_h0Map, h0Equiv_h0Map] at this
    exact (h0Equiv W).injective this
  · intro z
    refine ⟨(h0Equiv W).symm (h0Equiv W' z), (h0Equiv W').injective ?_⟩
    rw [h0Equiv_h0Map, LinearEquiv.apply_symm_apply]

/-- The induced isomorphism on `H⁰`. -/
def h0MapEquiv : H0 W ≃ₗ[k] H0 W' := LinearEquiv.ofBijective _ (h0Map_bijective φ hZ hY)

/-! ### `H¹` -/

include hZ hY in
lemma range_le_comap :
    LinearMap.range (cechD W) ≤ (LinearMap.range (cechD W')).comap φ.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(zMap φ hZ x.1, yMap φ hY x.2), cechD_map φ hZ hY x⟩

/-- The induced map on `H¹`. -/
def h1Map : H1 W →ₗ[k] H1 W' :=
  (LinearMap.range (cechD W)).mapQ _ φ.toLinearMap (range_le_comap φ hZ hY)

variable (c : kˣ) (hc : ∀ v, coeffXi W' (φ v) = c * coeffXi W v)

include hc in
lemma h1Equiv_h1Map (x : H1 W) : h1Equiv W' (h1Map φ hZ hY x) = (c : k) * h1Equiv W x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rw [h1Map, Submodule.mapQ_apply, h1Equiv_mk, h1Equiv_mk, AlgHom.toLinearMap_apply, hc]

include hc in
lemma h1Map_xi : h1Map φ hZ hY (xi W) = (c : k) • xi W' := by
  apply (h1Equiv W').injective
  rw [h1Equiv_h1Map φ hZ hY c hc, h1Equiv_xi, map_smul, h1Equiv_xi, smul_eq_mul]

include hc in
lemma h1Map_bijective : Function.Bijective (h1Map φ hZ hY) := by
  constructor
  · intro x y h
    have := congrArg (h1Equiv W') h
    rw [h1Equiv_h1Map φ hZ hY c hc, h1Equiv_h1Map φ hZ hY c hc] at this
    exact (h1Equiv W).injective ((Units.mul_right_inj c).mp this)
  · intro z
    refine ⟨(h1Equiv W).symm (((c⁻¹ : kˣ) : k) * h1Equiv W' z), ?_⟩
    apply (h1Equiv W').injective
    rw [h1Equiv_h1Map φ hZ hY c hc, LinearEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv,
      one_mul]

/-- The induced isomorphism on `H¹`. -/
def h1MapEquiv : H1 W ≃ₗ[k] H1 W' := LinearEquiv.ofBijective _ (h1Map_bijective φ hZ hY c hc)

/-! ### `λ(𝒪)` and `λ(𝒪)^{⊗12}` -/

/-- The induced map on `λ(𝒪) = H⁰ ⊗ (H¹)^∨` (contragredient on the dual factor). -/
def lambdaMap : lambdaO W →ₗ[k] lambdaO W' :=
  TensorProduct.map (h0MapEquiv φ hZ hY).toLinearMap
    (h1MapEquiv φ hZ hY c hc).symm.dualMap.toLinearMap

lemma lambdaMap_ell : lambdaMap φ hZ hY c hc (ell W) = ((c⁻¹ : kˣ) : k) • ell W' := by
  rw [lambdaMap, ell, TensorProduct.map_tmul, ell, ← TensorProduct.tmul_smul]
  congr 1
  · exact h0Map_one0 φ hZ hY
  · refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, LinearMap.smul_apply, xiDual,
      smul_eq_mul]
    set y := (h1MapEquiv φ hZ hY c hc).symm x
    have hy : h1Map φ hZ hY y = x := (h1MapEquiv φ hZ hY c hc).apply_symm_apply x
    rw [← hy, h1Equiv_h1Map φ hZ hY c hc, ← mul_assoc, Units.inv_mul, one_mul]

/-- The induced map on `λ(𝒪)^{⊗12}`. -/
def lambdaPow12Map : lambdaPow12 W →ₗ[k] lambdaPow12 W' :=
  PiTensorProduct.map (fun _ : Fin 12 => lambdaMap φ hZ hY c hc)

lemma lambdaPow12Map_ellPow12 :
    lambdaPow12Map φ hZ hY c hc (ellPow12 W) = ((c⁻¹ : kˣ) : k) ^ 12 • ellPow12 W' := by
  rw [lambdaPow12Map, ellPow12, PiTensorProduct.map_tprod]
  simp only [lambdaMap_ell]
  rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Transport of the Mumford section: `Δ_W • ell^{⊗12} ↦ ((c⁻¹)¹² Δ_W) • ell'^{⊗12}`. -/
theorem lambdaPow12Map_mumfordSection :
    lambdaPow12Map φ hZ hY c hc (mumfordSection W) =
      (((c⁻¹ : kˣ) : k) ^ 12 * W.Δ) • ellPow12 W' := by
  rw [mumfordSection, map_smul, lambdaPow12Map_ellPow12, smul_smul, mul_comm]

end ArithCoh.UniversalWeierstrass
