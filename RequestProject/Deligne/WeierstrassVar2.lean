import RequestProject.Deligne.DivisorModel
import RequestProject.Deligne.WeierstrassTrace

/-!
# VAR2 (7.5.1) on the Weierstrass family for `L = 𝒪(3m·O)` (D4c-4)

Over any nontrivial commutative ring `k : Type`; `m ∈ ℕ`.

* **The divisor** (`zDiv`). On `D₊Y`, `V(z^m) = 3m·O`, because `z = 0` forces `x'³ = 0`. This is
  a relative effective divisor of degree `3m` in D3's sense:
  - `z^m` is regular, since `O(D₊Y)` is free over `k[z]`;
  - `𝒪_D ≅ (k[z]/z^m)³` (`odEquiv`), with the basis `z^j x'^i` (`odBasis`).
* **Twists.** `twistSelf`: `𝒪(−D)(D₊Y) = z^m·O(D₊Y)`. With the multiplication `uZ` by `z^m` on the
  overlap:
  - `cechTw_L`: for `L = π^*𝒪(m) = 𝒪(3m·O)` (D4c-3), `C(L(−D)) ≅ C(𝒪)`;
  - `cechTw_ω`: for `ω ≅ 𝒪`, `C(ω(−D)) ≅ C(π^*𝒪(−m)) = C(ω ⊗ L^{-1})`.
* **The four inputs.**
  - `wDivL`: `λ(L) ≃ λ(𝒪) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), L⟩)`;
  - `wDivω`: `λ(ω) ≃ λ(ω ⊗ L^{-1}) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), ω⟩)`.
  - Both come from the model-generic divisor step `divisorDetOfModels` applied to the actual
    models: D4b-2b's cohomology model of `𝒪`, and D4c-3's transferred models of `π^*𝒪(±m)`.
  - Serre duality: D4c-3's `wTwistSerreDet` (`λ(ω ⊗ L^{-1}) ≃ λ(L)`) and D4b-2b's
    `weierstrassData.det` (`λ(ω) ≃ λ(𝒪)`).
* **`wVar2`**, via D4c-1's `var2Lines`, is
  `Hom(λ𝒪, λ𝒪(3m·O))^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`. This is Deligne's
  `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩` for `L = 𝒪(D)`, `D = 3m·O`.
  - Both pairing lines are D3's `pairing (zDiv m) O(D₊Y)`: `⟨𝒪(D), M⟩` read through the chart
    frame of `M` on `D₊Y`, as in D4c-1.
  - `λ(𝒪)` here is the line of `weierstrassData`; D4c-2's `lam0Equiv` identifies it with the
    UniversalWeierstrass `lam W 0`.
-/

noncomputable section

open Polynomial Module TensorProduct

namespace ArithCoh.Deligne

open ArithCoh.UniversalWeierstrass ArithCoh.P1Cech

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (m : ℕ)

/-! ### The divisor `3m·O = V(z^m) ⊂ D₊Y` -/

/-- `z^m ∈ O(D₊Y)`. -/
abbrev zPow : YRing W := AdjoinRoot.of (yPoly W) (X ^ m)

/-- The frame `1, x', x'²` of `O(D₊Y)` over `k[z]`. -/
abbrev yB := cubB (yPoly_monic W) (yPoly_natDegree W)

lemma zPow_mul (a : YRing W) : zPow W m * a = (X ^ m : k[X]) • a := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

lemma yB_repr_zPow_mul (a : YRing W) (i : Fin 3) :
    (yB W).repr (zPow W m * a) i = X ^ m * (yB W).repr a i := by
  rw [zPow_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]

lemma zPow_isLeftRegular : IsLeftRegular (zPow W m) := fun a b h => by
  apply (yB W).repr.injective
  refine Finsupp.ext fun i => ?_
  have := congrArg (fun w => (yB W).repr w i) h
  simp only [yB_repr_zPow_mul] at this
  exact (monic_X_pow m).isRegular.left this

/-- `𝒪_D` for `D = V(z^m)` and its coordinates: `w ↦ (yᵢ(w) mod z^m)ᵢ`. -/
def odMap : YRing W →ₗ[k] (Fin 3 → k[X] ⧸ Ideal.span {(X ^ m : k[X])}) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ k _).toLinearMap ∘ₗ
    ((yB W).coord i).restrictScalars k

lemma odMap_apply (w : YRing W) (i : Fin 3) :
    odMap W m w i = Ideal.Quotient.mk _ ((yB W).repr w i) := rfl

lemma odMap_surjective : Function.Surjective (odMap W m) := fun v => by
  choose q hq using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨∑ i, q i • yB W i, funext fun i => ?_⟩
  rw [odMap_apply, ← hq i]
  congr 1
  simp [map_sum, Finsupp.single_apply]

lemma ker_odMap : LinearMap.ker (odMap W m) = (Ideal.span {zPow W m}).restrictScalars k := by
  ext w
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
  constructor
  · intro h
    have hc : ∀ i, ∃ q, q * X ^ m = (yB W).repr w i := fun i => by
      have := congrFun h i
      rw [odMap_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton'] at this
      exact this
    choose q hq using hc
    refine ⟨∑ i, q i • yB W i, ?_⟩
    rw [mul_comm, zPow_mul]
    conv_rhs => rw [← (yB W).sum_repr w]
    simp only [Finset.smul_sum, smul_smul, ← hq, mul_comm]
  · rintro ⟨a, rfl⟩
    funext i
    rw [odMap_apply, mul_comm, yB_repr_zPow_mul, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩

/-- `𝒪_D ≅ (k[z]/z^m)³`. -/
def odEquiv : (YRing W ⧸ Ideal.span {zPow W m}) ≃ₗ[k]
    (Fin 3 → k[X] ⧸ Ideal.span {(X ^ m : k[X])}) :=
  (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {zPow W m})).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_odMap W m).symm).trans
      ((odMap W m).quotKerEquivOfSurjective (odMap_surjective W m)))

/-- The basis `z^j x'^i` (`j < m`) of `𝒪_D`. -/
def odBasis : Basis (Fin (3 * m)) k (YRing W ⧸ Ideal.span {zPow W m}) :=
  ((Pi.basis fun _ : Fin 3 => ((AdjoinRoot.powerBasis' (monic_X_pow (R := k) m)).basis.reindex
    (finCongr (natDegree_X_pow m)))).reindex
      ((Equiv.sigmaEquivProd (Fin 3) (Fin m)).trans finProdFinEquiv)).map (odEquiv W m).symm

/-- **The divisor `3m·O = V(z^m)`** on the chart `D₊Y`, finite free of degree `3m`. -/
def zDiv : EffDiv k (YRing W) where
  f := zPow W m
  reg := zPow_isLeftRegular W m
  deg := 3 * m
  fin := .of_basis (odBasis W m)
  proj := haveI := Module.Free.of_basis (odBasis W m); inferInstance
  rank := hasRank_of_basis (odBasis W m)

/-! ### `𝒪(−D)` in the frames -/

lemma resY_zPow : resY W (zPow W m) = ovY W (-(m : ℤ)) := by
  rw [resY_of, yBase, Polynomial.coe_eval₂RingHom, eval₂_X_pow, ovY_pow]
  congr 1; ring

/-- Multiplication by `z^m = y^{−m}` on the overlap. -/
def uZ : OvRing W ≃ₗ[k] OvRing W :=
  LinearEquiv.ofLinear (LinearMap.mulLeft k (ovY W (-(m : ℤ)))) (LinearMap.mulLeft k (ovY W m))
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, ← mul_assoc,
        ← ovY_add, neg_add_cancel, ovY_zero, one_mul])
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, ← mul_assoc,
        ← ovY_add, add_neg_cancel, ovY_zero, one_mul])

lemma uZ_apply (c : OvRing W) : uZ W m c = ovY W (-(m : ℤ)) * c := rfl

/-- The twist of the Čech complex by `−D` on the cochains. -/
abbrev twC : (YRing W × ZRing W) ≃ₗ[k] (twist0 (R := k) (zDiv W m) (M0 := YRing W) × ZRing W) :=
  (twistSelf (zDiv W m)).prodCongr (LinearEquiv.refl k (ZRing W))

/-- **`L(−D) = 𝒪`**: for `L = π^*𝒪(m)`, `C(L(−D)) ≅ C(𝒪)`. -/
lemma cechTw_L :
    (uZ W m).toLinearMap ∘ₗ cech2 (resY W).toLinearMap (resZ W).toLinearMap =
      cechTw (R := k) (zDiv W m) (resY W).toLinearMap (rL W (m : ℤ)) ∘ₗ (twC W m).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, f⟩ := x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, uZ_apply, cech2_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [twistSelf_apply, map_mul]
  change _ = _ - resY W (zPow W m) * _
  rw [resY_zPow]; ring

/-- **`ω(−D) = π^*𝒪(−m)`**: `C(𝒪(−D)) ≅ C(π^*𝒪(−m))`. -/
lemma cechTw_ω :
    (uZ W m).toLinearMap ∘ₗ cech2 (resY W).toLinearMap (rL' W (m : ℤ)) =
      cechTw (R := k) (zDiv W m) (resY W).toLinearMap (resZ W).toLinearMap ∘ₗ
        (twC W m).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, f⟩ := x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, uZ_apply, cech2_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [twistSelf_apply, map_mul]
  change _ = _ - resY W (zPow W m) * _
  rw [resY_zPow, mul_sub, ← mul_assoc, ← ovY_add, neg_add_cancel, ovY_zero, one_mul]

/-! ### The four inputs -/

/-- The twisted data `π^*𝒪(±m)`. -/
abbrev wT := wTwistData W (m : ℤ)

/-- `λ(𝒪) = λ(ω)` on the cohomology model. -/
abbrev lamO : Type := detCx (R := k) (H0 W) (H1 W) 1 1
/-- `λ(L) = λ(𝒪(3m·O))` on the transferred model. -/
abbrev lamL : Type := detCx (R := k) (wT W m).P0 (wT W m).P1 (wT W m).p0 (wT W m).p1
/-- `λ(ω ⊗ L^{-1}) = λ(π^*𝒪(−m))` on the transferred model. -/
abbrev lamωL : Type := detCx (R := k) (wT W m).Q0 (wT W m).Q1 (wT W m).q0 (wT W m).q1

/-- The basis of `H¹(𝒪) ≅ k`. -/
def h1B : Basis (Fin 1) k (H1 W) := (Basis.singleton (Fin 1) k).map (h1Equiv W).symm

/-- The standard basis of `Q¹` of `π^*𝒪(−m)`. -/
def q1B (m : ℤ) : Basis (Fin (h1rank (-m - 2) + (h1rank (-(m - 1) - 2) + h1rank (-(m - 2) - 2))))
    k (wTwistData W m).Q1 :=
  ((Pi.basisFun k _).prod ((Pi.basisFun k _).prod (Pi.basisFun k _))).reindex
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

set_option maxHeartbeats 4000000 in
/-- **(7.2.1) for `L = 𝒪(3m·O)`**: `λ(L) ≃ λ(𝒪) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), L⟩)`. -/
def wDivL : lamL W m ≃ₗ[k] lamO W ⊗[k]
    (⋀[k]^(zDiv W m).deg (YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[k] (zDiv W m).pairing (YRing W)) :=
  divisorDetOfModels (zDiv W m) (resY W).toLinearMap (rL W (m : ℤ)) (h1B W)
    ((w_model_isQIso W).comp (isQIso_of_iso (twC W m) (uZ W m) (cechTw_L W m)))
    (wT W m).model (wT W m).hP0 (wT W m).hP1 (weierstrass_H0_rank W) (weierstrass_H1_rank W)
    (hasRank_odSelf (zDiv W m))

set_option maxHeartbeats 4000000 in
/-- **(7.2.1) for `ω ≅ 𝒪`**: `λ(ω) ≃ λ(ω(−D)) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), ω⟩)`. -/
def wDivω : lamO W ≃ₗ[k] lamωL W m ⊗[k]
    (⋀[k]^(zDiv W m).deg (YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[k] (zDiv W m).pairing (YRing W)) :=
  divisorDetOfModels (zDiv W m) (resY W).toLinearMap (resZ W).toLinearMap (q1B W m)
    ((wT W m).modelQ.comp (isQIso_of_iso (twC W m) (uZ W m) (cechTw_ω W m)))
    (w_model_isQIso W) (weierstrass_H0_rank W) (weierstrass_H1_rank W) (wT W m).hQ0 (wT W m).hQ1
    (hasRank_odSelf (zDiv W m))

instance lamO_invertible : Module.Invertible k (lamO W) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ (weierstrass_H0_rank W))
  haveI := invertible_of_hasRank_one (hasRank_det _ (weierstrass_H1_rank W))
  invertible_hom _ _

instance lamωL_invertible : Module.Invertible k (lamωL W m) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ (wT W m).hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ (wT W m).hQ1)
  invertible_hom _ _

/-- **Deligne (7.5.1) on the Weierstrass family for `L = 𝒪(3m·O)`**, `D = 3m·O = V(z^m)`:
`Hom(λ𝒪, λL)^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`, i.e.
`(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩`. -/
def wVar2 :
    (lamO W →ₗ[k] lamL W m) ⊗[k] (lamO W →ₗ[k] lamL W m) ≃ₗ[k]
      ((zDiv W m).pairing (YRing W) →ₗ[k] (zDiv W m).pairing (YRing W)) :=
  var2Lines (LO := lamO W) (LL := lamL W m) (Lw := lamO W) (LwL := lamωL W m)
    (X := ⋀[k]^(zDiv W m).deg (YRing W ⧸ Ideal.span {(zDiv W m).f}))
    (NL := (zDiv W m).pairing (YRing W)) (Nω := (zDiv W m).pairing (YRing W))
    (wDivL W m) (wDivω W m) (wTwistSerreDet W (m : ℤ)) (SerreData.weierstrassData W).det

end ArithCoh.Deligne
