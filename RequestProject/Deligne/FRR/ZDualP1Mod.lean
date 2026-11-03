import RequestProject.Deligne.SerreRank
import RequestProject.Deligne.P1Bundle

/-! # Serre duality on `ℙ¹_k` for a vector bundle given by its chart modules (worker wF1, Z15 `hdual`)

A rank-`r` bundle `E` on `ℙ¹_R` is given by a `R[x]`-module `M₀`, a `R[y]`-module `M₁` and a
`R[x^±]`-module `M₀₁` with frames `e₀, e₁, e₀₁` and `R`-linear restrictions `r₀, r₁` whose
coordinates are D4d-1's `iA`, `rB g` (`g ∈ GL_r(R[x^±])`). The dual side is **intrinsic**:
`Hom_{R[x]}(M₀, R[x])`, `Hom_{R[y]}(M₁, R[y])`, `Hom_{R[x^±]}(M₀₁, R[x^±])` with
* `zdS0`: extension of scalars, characterised by `zdS0_apply` (`(zdS0 η)(r₀ m) = η m`) and `zdS0_unique`;
* `zdS1`: extension of scalars with `dy ↦ x⁻² dx`: `zdS1_apply` (`(zdS1 η)(r₁ m) = x⁻² η(m)(x⁻¹)`),
  `zdS1_unique`;
* `zdEv`: dual-basis coordinates `Hom_S(M, S) ≃ S^r`; `zd_cech_iso`, `zd_dual_cech_iso`: both
  complexes are those of `p1BundleData g g'`;
* **`zd_finrank_h1_eq_h0_dual`** / **`zd_finrank_h0_eq_h1_dual`** (over a field `k`):
  `h¹(E) = h⁰(Hom(E, ω_{ℙ¹}))` and `h⁰(E) = h¹(Hom(E, ω_{ℙ¹}))`, from D4d-1's
  `p1Bundle_isSerreDuality` via `SerreData.finrank_h0_dual_eq_h1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

section Ev
variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] {r : ℕ}
  {M : Type u} [AddCommGroup M] [Module S M]

/-- Dual-basis coordinates `Hom_S(M, S) ≃ S^r`, `η ↦ (η(bᵢ))ᵢ`, for a frame `e : M ≃ S^r`. -/
def zdEv (e : M ≃ₗ[S] (Fin r → S)) : Module.Dual S M ≃ₗ[R] (Fin r → S) where
  toFun η i := η (e.symm (Pi.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ∑ i, v i • (LinearMap.proj i ∘ₗ e.toLinearMap)
  left_inv η := by
    refine LinearMap.ext fun m => ?_
    conv_rhs => rw [← e.symm_apply_apply m, ← Finset.univ_sum_single (e m)]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.proj_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Pi.single i (e m i) : Fin r → S) = (e m i) • (Pi.single i 1 : Fin r → S) := by
      funext j; by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    rw [hs, map_smul, map_smul, smul_eq_mul, mul_comm]
  right_inv v := by
    funext i
    simp [Pi.single_apply]

theorem zdEv_apply (e : M ≃ₗ[S] (Fin r → S)) (η : Module.Dual S M) (i : Fin r) :
    zdEv (R := R) e η i = η (e.symm (Pi.single i 1)) := rfl

/-- `η m = Σᵢ (e m)ᵢ · η(bᵢ)`. -/
theorem zdEv_eval (e : M ≃ₗ[S] (Fin r → S)) (η : Module.Dual S M) (m : M) :
    η m = e m ⬝ᵥ zdEv (R := R) e η := by
  conv_lhs => rw [← (zdEv (R := R) e).symm_apply_apply η]
  change (∑ i, zdEv (R := R) e η i • (LinearMap.proj i ∘ₗ e.toLinearMap)) m = _
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.proj_apply, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Ev


section Bundle
variable {R : Type u} [CommRing R] {r : ℕ}
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module R[X] M0] [Module R M0] [IsScalarTower R R[X] M0]
  [AddCommGroup M1] [Module R[X] M1] [Module R M1] [IsScalarTower R R[X] M1]
  [AddCommGroup M01] [Module R[T;T⁻¹] M01] [Module R M01] [IsScalarTower R R[T;T⁻¹] M01]
  (e0 : M0 ≃ₗ[R[X]] (Fin r → R[X])) (e1 : M1 ≃ₗ[R[X]] (Fin r → R[X]))
  (e01 : M01 ≃ₗ[R[T;T⁻¹]] Lam R r) (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01)
  {g g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]}

/-- Restriction of `Hom(π_* E, ω_{ℙ¹})` from `U₀`: extension of scalars `R[x] → R[x^±]`. -/
def zdS0 : Module.Dual R[X] M0 →ₗ[R] Module.Dual R[T;T⁻¹] M01 :=
  (zdEv e01).symm.toLinearMap ∘ₗ iA R r ∘ₗ (zdEv e0).toLinearMap

/-- Restriction from `U₁`: extension of scalars `y ↦ x⁻¹` and `dy ↦ x⁻² dx` (D4d-1's convention). -/
def zdS1 (g' : Matrix (Fin r) (Fin r) R[T;T⁻¹]) :
    Module.Dual R[X] M1 →ₗ[R] Module.Dual R[T;T⁻¹] M01 :=
  (zdEv e01).symm.toLinearMap ∘ₗ rB (dualM g') ∘ₗ (zdEv e1).toLinearMap

theorem zdEv_zdS0 (η : Module.Dual R[X] M0) :
    zdEv (R := R) e01 (zdS0 e0 e01 η) = iA R r (zdEv (R := R) e0 η) := by
  simp [zdS0]

theorem zdEv_zdS1 (η : Module.Dual R[X] M1) :
    zdEv (R := R) e01 (zdS1 e1 e01 g' η) = rB (dualM g') (zdEv (R := R) e1 η) := by
  simp [zdS1]

variable {e0 e1 e01 r0 r1}
variable (hr0 : ∀ m, e01 (r0 m) = iA R r (e0 m)) (hr1 : ∀ m, e01 (r1 m) = rB g (e1 m))

include hr0 in
/-- **`zdS0 η` extends `η`**: `(zdS0 η)(ρ₀ m) = η(m)`. -/
theorem zdS0_apply (η : Module.Dual R[X] M0) (m : M0) :
    zdS0 e0 e01 η (r0 m) = toLaurent (η m) := by
  rw [zdEv_eval (R := R) e01, hr0, zdEv_zdS0, iA_dot, ← zdEv_eval]

include hr1 in
/-- **`zdS1 η` is the twisted extension**: `(zdS1 η)(ρ₁ m) = x⁻² η(m)(x⁻¹)`. -/
theorem zdS1_apply (hg'g : g' * g = 1) (η : Module.Dual R[X] M1) (m : M1) :
    zdS1 e1 e01 g' η (r1 m) = T (-2) * invert (toLaurent (η m)) := by
  rw [zdEv_eval (R := R) e01, hr1, zdEv_zdS1, rB_apply, rB_apply, mulVec_dotProduct,
    mulVec_mulVec, transpose_mul_dualM hg'g, smul_mulVec, one_mulVec, dotProduct_smul,
    iI_dot, ← zdEv_eval, smul_eq_mul]

include hr0 in
theorem zd_frame0 (i : Fin r) : e01.symm (Pi.single i 1) = r0 (e0.symm (Pi.single i 1)) := by
  apply e01.injective
  rw [LinearEquiv.apply_symm_apply, hr0, LinearEquiv.apply_symm_apply]
  have h := iA_single (R := R) i 0
  simp only [pow_zero, Nat.cast_zero, T_zero] at h
  exact h.symm

include hr0 in
/-- **Uniqueness**: `zdS0 η` is the only `R[x^±]`-linear `Θ` with `Θ(ρ₀ m) = η(m)`. -/
theorem zdS0_unique (η : Module.Dual R[X] M0) (Θ : Module.Dual R[T;T⁻¹] M01)
    (h : ∀ m, Θ (r0 m) = toLaurent (η m)) : zdS0 e0 e01 η = Θ := by
  apply (zdEv (R := R) e01).injective
  rw [zdEv_zdS0]
  funext i
  rw [iA_apply, zdEv_apply, zdEv_apply, zd_frame0 hr0, h]

include hr1 in
theorem zd_span_r1 (hgg : g * g' = 1) (z : M01) :
    z = ∑ j, (g' *ᵥ e01 z) j • r1 (e1.symm (Pi.single j 1)) := by
  apply e01.injective
  simp only [map_sum, map_smul, hr1, LinearEquiv.apply_symm_apply]
  have hI : ∀ j, iI R r (Pi.single j 1) = Pi.single j 1 := fun j => by
    funext k; by_cases h : k = j
    · subst h; simp [iI_apply]
    · simp [iI_apply, h]
  simp only [rB_apply, hI]
  conv_lhs => rw [← one_mulVec (e01 z), ← hgg, ← mulVec_mulVec]
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

include hr1 in
/-- **Uniqueness**: `zdS1 η` is the only `R[x^±]`-linear `Θ` with `Θ(ρ₁ m) = x⁻² η(m)(x⁻¹)`. -/
theorem zdS1_unique (hgg : g * g' = 1) (hg'g : g' * g = 1) (η : Module.Dual R[X] M1)
    (Θ : Module.Dual R[T;T⁻¹] M01)
    (h : ∀ m, Θ (r1 m) = T (-2) * invert (toLaurent (η m))) : zdS1 e1 e01 g' η = Θ := by
  refine LinearMap.ext fun z => ?_
  rw [zd_span_r1 hr1 hgg z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, zdS1_apply hr1 hg'g, h]

end Bundle

section Rank
variable {k : Type u} [Field k] {r : ℕ}
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module k[X] M0] [Module k M0] [IsScalarTower k k[X] M0]
  [AddCommGroup M1] [Module k[X] M1] [Module k M1] [IsScalarTower k k[X] M1]
  [AddCommGroup M01] [Module k[T;T⁻¹] M01] [Module k M01] [IsScalarTower k k[T;T⁻¹] M01]
  {e0 : M0 ≃ₗ[k[X]] (Fin r → k[X])} {e1 : M1 ≃ₗ[k[X]] (Fin r → k[X])}
  {e01 : M01 ≃ₗ[k[T;T⁻¹]] Lam k r} {r0 : M0 →ₗ[k] M01} {r1 : M1 →ₗ[k] M01}
  {g g' : Matrix (Fin r) (Fin r) k[T;T⁻¹]} (hgg : g * g' = 1) (hg'g : g' * g = 1)
  (hr0 : ∀ m, e01 (r0 m) = iA k r (e0 m)) (hr1 : ∀ m, e01 (r1 m) = rB g (e1 m))

include hr0 hr1 in
/-- The Čech complex of `E` is that of D4d-1's `p1BundleData g g'` (coordinates `e₀, e₁, e₀₁`). -/
theorem zd_cech_iso :
    IsQIso (cech2 (p1BundleData g g' hgg hg'g).r0 (p1BundleData g g' hgg hg'g).r1) (cech2 r0 r1)
      (((e0.restrictScalars k).prodCongr (e1.restrictScalars k)).symm.toLinearMap)
      (e01.restrictScalars k).symm.toLinearMap :=
  isQIso_of_iso _ _ (LinearMap.ext fun x => (e01.restrictScalars k).injective (by
    obtain ⟨a, b⟩ := x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      cech2_apply, map_sub, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
    change _ = e01 (r1 (e1.symm b)) - e01 (r0 (e0.symm a))
    rw [hr0, hr1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact congrArg₂ (· - ·) (LinearEquiv.apply_symm_apply _ _) (LinearEquiv.apply_symm_apply _ _)))

/-- The dual Čech complex `C(E^∨ ⊗ ω)` (intrinsic `Hom`s) is the dual side of `p1BundleData g g'`. -/
theorem zd_dual_cech_iso :
    IsQIso (cech2 (p1BundleData g g' hgg hg'g).s0 (p1BundleData g g' hgg hg'g).s1)
      (cech2 (zdS0 e0 e01) (zdS1 e1 e01 g'))
      (((zdEv (R := k) e0).prodCongr (zdEv (R := k) e1)).symm.toLinearMap)
      (zdEv (R := k) e01).symm.toLinearMap :=
  isQIso_of_iso _ _ (LinearMap.ext fun x => (zdEv (R := k) e01).injective (by
    obtain ⟨a, b⟩ := x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      cech2_apply, map_sub, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      zdEv_zdS0, zdEv_zdS1]
    change zdEv (R := k) e01 ((zdEv (R := k) e01).symm (rB (dualM g') b)) -
        zdEv (R := k) e01 ((zdEv (R := k) e01).symm (iA k r a)) =
      rB (dualM g') (zdEv (R := k) e1 ((zdEv (R := k) e1).symm b)) -
        iA k r (zdEv (R := k) e0 ((zdEv (R := k) e0).symm a))
    simp only [LinearEquiv.apply_symm_apply]))

include hgg hg'g hr0 hr1 in
/-- **Serre duality on `ℙ¹_k` for a vector bundle given by its chart modules**:
`h¹(E) = h⁰(Hom(E, ω_{ℙ¹}))`, the dual side being the intrinsic `Hom_{k[x]}(M₀, k[x])`,
`Hom_{k[y]}(M₁, k[y])`, `Hom_{k[x^±]}(M₀₁, k[x^±])` with `zdS0`, `zdS1`. -/
theorem zd_finrank_h1_eq_h0_dual :
    finrank k (M01 ⧸ LinearMap.range (cech2 r0 r1)) =
      finrank k (LinearMap.ker (cech2 (zdS0 e0 e01) (zdS1 e1 e01 g'))) := by
  rw [← (zd_cech_iso hgg hg'g hr0 hr1).cohH1Equiv.finrank_eq,
    ← (p1BundleData g g' hgg hg'g).finrank_h0_dual_eq_h1]
  exact (zd_dual_cech_iso hgg hg'g).cohH0Equiv.finrank_eq

include hgg hg'g hr0 hr1 in
/-- **The other degree**: `h⁰(E) = h¹(Hom(E, ω_{ℙ¹}))`. -/
theorem zd_finrank_h0_eq_h1_dual :
    finrank k (LinearMap.ker (cech2 r0 r1)) =
      finrank k (Module.Dual k[T;T⁻¹] M01 ⧸
        LinearMap.range (cech2 (zdS0 e0 e01) (zdS1 e1 e01 g'))) := by
  rw [← (zd_cech_iso hgg hg'g hr0 hr1).cohH0Equiv.finrank_eq,
    ← (p1BundleData g g' hgg hg'g).finrank_h1_dual_eq_h0]
  exact (zd_dual_cech_iso hgg hg'g).cohH1Equiv.finrank_eq

end Rank

end ArithCoh.Deligne.FRR
