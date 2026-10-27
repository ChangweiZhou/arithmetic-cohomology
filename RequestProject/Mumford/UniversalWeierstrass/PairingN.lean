import RequestProject.Mumford.UniversalWeierstrass.ZeroSection
import RequestProject.Mumford.UniversalWeierstrass.LambdaVar
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Deligne pairing `⟨𝒪(n·O), 𝒪(n·O) ⊗ ω⁻¹⟩` in the norm convention

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

The first slot is `𝒪(D)` with `D = n·O`, finite free of rank `n` (`nODiv`). In the norm convention
of the constitution,

  `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)`,  `M|_D = O_D ⊗ M`,

here with `M = 𝒪(n·O) ⊗ ω⁻¹` on `D₊(Y)`, where `ω = det T^∨` (I1) and `ω⁻¹ = Hom(ω, 𝒪)`.

* `restrict_generator`: for `j ≤ n`, `M|_{jO}` is free of rank one over `O_{jO}` on
  `1 ⊗ (e_n ⊗ θ^∨)`. Here `e_n` is the monomial of weight `n` and `θ^∨` is dual to the generator
  `η_Y` of `ω`.
* `pairingN W n`: the pairing line. `pairingN_generator`: it is free of rank one on
  `N_{nO}(e_n ⊗ θ^∨)`.
* `normIso n : ⟨𝒪(n·O), M⟩ ≃ (M|_O)^{⊗n}`. By `normIso_smul`, for **every** local generator
  `g · (e_n ⊗ θ^∨)` it sends `N_{nO}(m) ↦ (m|_O)^{⊗n}`. This is well defined because
  `Nm_{O_{nO}/k}(g) = g(O)^n` (`norm_nODiv`).
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split cotangentDetLine)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### `ω⁻¹` on `D₊(Y)` -/

/-- `ω = det T^∨` on `D₊(Y)` (I1). -/
abbrev ωY := cotangentDetLine (PY W)

/-- `ω⁻¹ = Hom(ω, 𝒪)` on `D₊(Y)`. -/
abbrev ωYinv := Module.Dual (YRing W) (ωY W)

/-- The basis `η_Y` of `ω` on `D₊(Y)`. -/
def θb : Basis (Fin 1) (YRing W) (ωY W) := genBasis (ebY W) (fbY W)

/-- The dual generator `θ^∨` of `ω⁻¹`. -/
def θdual : ωYinv W := (θb W).dualBasis 0

lemma θdual_apply (x : ωY W) : θdual W x = (θb W).repr x 0 := Basis.dualBasis_apply _ _ _

/-- `ω⁻¹ ≅ 𝒪` on `D₊(Y)`, `ψ ↦ ψ(η_Y)`. -/
def ωinvTriv : ωYinv W ≃ₗ[YRing W] YRing W :=
  (θb W).dualBasis.equivFun.trans (LinearEquiv.funUnique (Fin 1) _ _)

lemma ωinvTriv_apply (ψ : ωYinv W) : ωinvTriv W ψ = ψ (θb W 0) := by
  simp [ωinvTriv, Basis.dualBasis_repr]

lemma ωinvTriv_θdual : ωinvTriv W (θdual W) = 1 := by
  rw [ωinvTriv_apply, θdual, Basis.dualBasis_apply_self]; simp

/-! ### `M = 𝒪(n·O) ⊗ ω⁻¹` on `D₊(Y)` -/

/-- `𝒪(n·O) ⊗ ω⁻¹` on `D₊(Y)`. -/
abbrev Mn (n : ℕ) := ↥(MtwY W n) ⊗[YRing W] ωYinv W

/-- Trivialising the second factor by `θ^∨`. -/
def trivM (n : ℕ) : Mn W n ≃ₗ[YRing W] ↥(MtwY W n) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (ωinvTriv W)).trans (TensorProduct.rid _ _)

lemma trivM_tmul (n : ℕ) (h : MtwY W n) (ψ : ωYinv W) :
    trivM W n (h ⊗ₜ ψ) = ωinvTriv W ψ • h := by
  simp [trivM]

/-- The monomial of weight `n`, a local generator of `𝒪(n·O)` at `O`. -/
def eN (n : ℕ) : MtwY W n :=
  ⟨ovBasis W (wtIdx n), mem_MtwY.mpr (basis_mem_Fil _ (by rw [wt_wtIdx]))⟩

/-- The local generator `e_n ⊗ θ^∨` of `𝒪(n·O) ⊗ ω⁻¹` at `O`. -/
def m0 (n : ℕ) : Mn W n := eN W n ⊗ₜ θdual W

lemma trivM_m0 (n : ℕ) : trivM W n (m0 W n) = eN W n := by
  rw [m0, trivM_tmul, ωinvTriv_θdual, one_smul]

/-! ### Restriction to `j·O` -/

lemma mem_smul_top_iff {j n : ℕ} (hj : j ≤ n) (h : MtwY W n) :
    h ∈ (IO W ^ j • (⊤ : Submodule (YRing W) (MtwY W n))) ↔ (h : OvRing W) ∈ Fil W (n - j : ℕ) := by
  have e : (IO W ^ j • (⊤ : Submodule (YRing W) (MtwY W n))).map (MtwY W n).subtype =
      MtwY W (n - j) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    have := IO_pow_smul_MtwY W j (n - j)
    rwa [Nat.sub_add_cancel hj] at this
  rw [← mem_MtwY (W := W), ← e, Submodule.mem_map]
  constructor
  · intro hh; exact ⟨h, hh, rfl⟩
  · rintro ⟨h', hh', he⟩
    rwa [← Subtype.ext he]

/-- The `k`-coordinates of `𝒪(n·O)` at the top `j` weights `n, n−1, …, n−j+1`. -/
def topCoord (n j : ℕ) : MtwY W n →ₗ[k] (Fin j → k) where
  toFun h i := (ovBasis W).repr (h : OvRing W) (wtIdx ((n : ℤ) - i))
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

lemma topCoord_eq_zero_iff {j n : ℕ} (hj : j ≤ n) (h : MtwY W n) :
    topCoord W n j h = 0 ↔ (h : OvRing W) ∈ Fil W (n - j : ℕ) := by
  have hF : (h : OvRing W) ∈ Fil W n := mem_MtwY.mp h.2
  constructor
  · intro h0
    rw [mem_Fil]
    intro q hq
    by_cases hq' : (n : ℤ) < wt q
    · exact mem_Fil.mp hF q hq'
    · have hi : (n - wt q).toNat < j := by push_cast at hq; omega
      have := congrFun h0 ⟨_, hi⟩
      simp only [topCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel, wtIdx_wt] at this
  · intro hh
    funext i
    exact mem_Fil.mp hh _ (by rw [wt_wtIdx]; have := i.isLt; push_cast; omega)

/-- The triangular matrix of `[g] ↦ [g · e_n]` in the weight coordinates. -/
def triMat (n j : ℕ) : Matrix (Fin j) (Fin j) k := fun i l =>
  (ovBasis W).repr (resY W (onoFun W l) * ovBasis W (wtIdx n)) (wtIdx ((n : ℤ) - i))

lemma triMat_mem (n : ℕ) (l : ℕ) :
    resY W (onoFun W l) * ovBasis W (wtIdx n) ∈ Fil W ((n : ℤ) - l) ∧
      lc W ((n : ℤ) - l) (resY W (onoFun W l) * ovBasis W (wtIdx n)) = 1 := by
  have h1 := basis_mem_Fil (W := W) (wtIdx (-(l : ℤ))) le_rfl
  have h2 := basis_mem_Fil (W := W) (wtIdx (n : ℤ)) le_rfl
  rw [wt_wtIdx] at h1 h2
  rw [resY_onoFun]
  refine ⟨by convert mul_mem_Fil h1 h2 using 2; ring, ?_⟩
  have := lc_mul h1 h2
  rw [show -(l : ℤ) + n = n - l by ring] at this
  rw [this]
  have e1 := lc_basis (W := W) (wtIdx (-(l : ℤ)))
  have e2 := lc_basis (W := W) (wtIdx (n : ℤ))
  rw [wt_wtIdx] at e1 e2
  rw [e1, e2, mul_one]

lemma triMat_det (n j : ℕ) : (triMat W n j).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have := (triMat_mem W n i).2
    rw [lc_apply] at this
    exact this
  · intro i l hil
    have hlt : (i : ℕ) < l := hil
    exact mem_Fil.mp (triMat_mem W n l).1 _ (by rw [wt_wtIdx]; omega)

lemma topCoord_smul_eN {j n : ℕ} (g : YRing W) :
    topCoord W n j (g • eN W n) = (triMat W n j).mulVec (onoCoord W j g) := by
  funext i
  -- expand `g` modulo the functions of weight `≤ −j`
  have hdecomp : resY W g = ∑ l : Fin j, onoCoord W j g l • resY W (onoFun W l) +
      (resY W g - ∑ l : Fin j, onoCoord W j g l • resY W (onoFun W l)) := by abel
  have hrest : resY W g - ∑ l : Fin j, onoCoord W j g l • resY W (onoFun W l) ∈ Fil W (-(j : ℤ)) := by
    rw [mem_Fil]
    intro q hq
    simp only [map_sub, map_sum, map_smul, resY_onoFun, Module.Basis.repr_self,
      Finsupp.coe_sub, Finsupp.coe_finset_sum, Finsupp.coe_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hq0 : 0 < wt q
    · rw [mem_Fil.mp (resY_mem_Fil W g) q hq0]
      rw [Finset.sum_eq_zero]; · simp
      intro l _
      rw [if_neg]
      intro e; have := congrArg wt e; rw [wt_wtIdx] at this; omega
    · have hl : (-(wt q)).toNat < j := by omega
      rw [Finset.sum_eq_single ⟨_, hl⟩]
      · rw [if_pos]
        · simp only [onoCoord, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Int.toNat_of_nonneg (by omega), neg_neg, wtIdx_wt, sub_self]
        · rw [Int.toNat_of_nonneg (by omega), neg_neg, wtIdx_wt]
      · intro l _ hl'
        rw [if_neg]
        intro e
        apply hl'
        have := congrArg wt e
        rw [wt_wtIdx] at this
        exact Fin.ext (by simp only; omega)
      · simp
  simp only [topCoord, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_YOv, eN,
    Matrix.mulVec, dotProduct, triMat]
  rw [hdecomp, add_mul, map_add, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, Finsupp.coe_add, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hz : (ovBasis W).repr ((resY W g - ∑ l : Fin j, onoCoord W j g l • resY W (onoFun W l)) *
      ovBasis W (wtIdx n)) (wtIdx ((n : ℤ) - i)) = 0 := by
    have h2 := basis_mem_Fil (W := W) (wtIdx (n : ℤ)) le_rfl
    rw [wt_wtIdx] at h2
    exact mem_Fil.mp (mul_mem_Fil hrest h2) _ (by rw [wt_wtIdx]; have := i.isLt; omega)
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- `M|_{jO} = O_{jO} ⊗ M ≅ 𝒪(n·O)/I_O^j·𝒪(n·O)`. -/
def restrictEquiv (n j : ℕ) :
    (YRing W ⧸ IO W ^ j) ⊗[YRing W] Mn W n ≃ₗ[YRing W]
      ↥(MtwY W n) ⧸ (IO W ^ j • (⊤ : Submodule (YRing W) (MtwY W n))) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (trivM W n)).trans
    (quotTensorEquivQuotSMul (MtwY W n) (IO W ^ j))

lemma restrictEquiv_tmul (n j : ℕ) (g : YRing W) (x : Mn W n) :
    restrictEquiv W n j (Ideal.Quotient.mk _ g ⊗ₜ x) =
      Submodule.Quotient.mk (g • trivM W n x) := by
  simp [restrictEquiv]

/-- The top-weight coordinates on `𝒪(n·O)/I_O^j·𝒪(n·O)`. -/
def topCoordQ {n j : ℕ} (hj : j ≤ n) :
    (↥(MtwY W n) ⧸ (IO W ^ j • (⊤ : Submodule (YRing W) (MtwY W n)))) →ₗ[k] (Fin j → k) :=
  (Submodule.liftQ ((IO W ^ j • (⊤ : Submodule (YRing W) (MtwY W n))).restrictScalars k)
    (topCoord W n j) (by
      intro h hh
      rw [Submodule.restrictScalars_mem] at hh
      rw [LinearMap.mem_ker]
      exact (topCoord_eq_zero_iff W hj h).mpr ((mem_smul_top_iff W hj h).mp hh))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

lemma topCoordQ_mk {n j : ℕ} (hj : j ≤ n) (h : MtwY W n) :
    topCoordQ W hj (Submodule.Quotient.mk h) = topCoord W n j h := rfl

lemma topCoordQ_injective {n j : ℕ} (hj : j ≤ n) : Function.Injective (topCoordQ W hj) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [topCoordQ_mk, topCoord_eq_zero_iff W hj] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  exact (mem_smul_top_iff W hj h).mpr hx

lemma triMat_isUnit (n j : ℕ) : IsUnit (triMat W n j) := by
  rw [Matrix.isUnit_iff_isUnit_det, triMat_det]; exact isUnit_one

lemma restrictEquiv_smul_gen {n j : ℕ} (hj : j ≤ n) (b : YRing W ⧸ IO W ^ j) :
    topCoordQ W hj (restrictEquiv W n j (b • ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m0 W n))) =
      (triMat W n j).mulVec (onoEquiv W j b) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, restrictEquiv_tmul, trivM_m0,
    topCoordQ_mk, topCoord_smul_eN, onoEquiv_mk]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **`M|_{jO}` is free of rank one on the local generator** `1 ⊗ (e_n ⊗ θ^∨)`, for `j ≤ n`. -/
theorem restrict_generator {n j : ℕ} (hj : j ≤ n) :
    Function.Bijective (mulBy (k := k) (B := YRing W ⧸ IO W ^ j)
      ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m0 W n)) := by
  letI := (triMat_isUnit W n j).invertible
  constructor
  · intro a b hab
    have h1 := congrArg (fun x => topCoordQ W hj (restrictEquiv W n j x)) hab
    simp only [mulBy_apply] at h1
    rw [restrictEquiv_smul_gen, restrictEquiv_smul_gen] at h1
    have h2 := congrArg (⅟(triMat W n j)).mulVec h1
    simp only [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec] at h2
    exact (onoEquiv W j).injective h2
  · intro x
    set c := topCoordQ W hj (restrictEquiv W n j x)
    refine ⟨(onoEquiv W j).symm ((⅟(triMat W n j)).mulVec c), ?_⟩
    apply (restrictEquiv W n j).injective
    apply topCoordQ_injective W hj
    simp only [mulBy_apply]
    rw [restrictEquiv_smul_gen, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      mul_invOf_self, Matrix.one_mulVec]

/-! ### The pairing line -/

/-- **`⟨𝒪(n·O), 𝒪(n·O) ⊗ ω⁻¹⟩ = N_{nO/S}((𝒪(n·O) ⊗ ω⁻¹)|_{nO})`** (norm convention). -/
abbrev pairingN (n : ℕ) := pairing (nODiv W n) (Mn W n)

/-- The canonical element `N_{nO}(e_n ⊗ θ^∨)`. -/
def pairingGen (n : ℕ) : pairingN W n := pairingOf (nODiv W n) (m0 W n)

lemma coef_unique {M : Type*} [AddCommGroup M] [Module k M] {m : M}
    (h : ∀ f : M, ∃! c : k, f = c • m) {f : M} {c : k} (hc : f = c • m) : (h f).choose = c :=
  ((h f).choose_spec.2 c hc).symm

/-- A free rank-one module from a generator with unique coefficients. -/
def basisOfUnique {M : Type*} [AddCommGroup M] [Module k M] (m : M)
    (h : ∀ f : M, ∃! c : k, f = c • m) : Basis Unit k M :=
  Basis.ofEquivFun
    { toFun := fun f _ => (h f).choose
      invFun := fun c => c () • m
      map_add' := fun f g => by
        funext u
        show (h (f + g)).choose = (h f).choose + (h g).choose
        exact coef_unique h (by rw [add_smul, ← (h f).choose_spec.1, ← (h g).choose_spec.1])
      map_smul' := fun c f => by
        funext u
        show (h (c • f)).choose = c * (h f).choose
        exact coef_unique h (by rw [mul_smul, ← (h f).choose_spec.1])
      left_inv := fun f => ((h f).choose_spec.1).symm
      right_inv := fun c => by
        funext u
        exact coef_unique h rfl }

lemma basisOfUnique_apply {M : Type*} [AddCommGroup M] [Module k M] (m : M)
    (h : ∀ f : M, ∃! c : k, f = c • m) (u : Unit) : basisOfUnique m h u = m := by
  simp [basisOfUnique]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **The pairing line is free of rank one** on `N_{nO}(e_n ⊗ θ^∨)`. -/
theorem pairingN_generator (n : ℕ) (f : pairingN W n) : ∃! c : k, f = c • pairingGen W n :=
  normOf_generator (onoBasis W n) _ (restrict_generator W (le_refl n)) f

/-- The basis `N_{nO}(e_n ⊗ θ^∨)` of the pairing line. -/
def pairingBasis (n : ℕ) : Basis Unit k (pairingN W n) :=
  basisOfUnique (pairingGen W n) (pairingN_generator W n)

/-! ### Restriction to `O` -/

/-- **`M|_O = O_O ⊗ M`** for `M = 𝒪(n·O) ⊗ ω⁻¹`. -/
abbrev fibreO (n : ℕ) := (YRing W ⧸ IO W ^ 1) ⊗[YRing W] Mn W n

/-- The local generator restricted to `O`. -/
def fibreGen (n : ℕ) : fibreO W n := (1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0 W n

lemma onoFun_zero : onoFun W 0 = 1 := by
  apply resY_injective W
  rw [resY_onoFun, map_one, show wtIdx (-((0 : ℕ) : ℤ)) = ((0 : ℤ), (0 : Fin 3)) by
    have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h, ovBasis_apply, ovY_zero]
  simp

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **`M|_O` is free of rank one** on the restricted local generator (`n ≥ 1`). -/
theorem fibreO_generator {n : ℕ} (hn : 1 ≤ n) (f : fibreO W n) : ∃! c : k, f = c • fibreGen W n := by
  have hb := restrict_generator W hn
  obtain ⟨b, rfl⟩ := hb.2 f
  have hb1 : b = (onoBasis W 1).repr b 0 • (1 : YRing W ⧸ IO W ^ 1) := by
    conv_lhs => rw [← (onoBasis W 1).sum_repr b]
    rw [Fin.sum_univ_one, onoBasis_apply, Fin.val_zero, onoFun_zero, map_one]
  refine ⟨(onoBasis W 1).repr b 0, ?_, fun c hc => ?_⟩
  · simp only [mulBy_apply, fibreGen]
    conv_lhs => rw [hb1]
    rw [smul_assoc, one_smul]
  · have hbc : b = c • (1 : YRing W ⧸ IO W ^ 1) := by
      apply hb.1
      have hc' : b • ((1 : YRing W ⧸ IO W ^ 1) ⊗ₜ[YRing W] m0 W n) = c • fibreGen W n := hc
      simp only [mulBy_apply]
      rw [hc', smul_assoc, one_smul]
      rfl
    rw [hbc, map_smul]
    have : (onoBasis W 1).repr (1 : YRing W ⧸ IO W ^ 1) 0 = 1 := by
      rw [← map_one (Ideal.Quotient.mk (IO W ^ 1)), onoBasis_repr, map_one,
        show wtIdx (-(((0 : Fin 1) : ℕ) : ℤ)) = ((0 : ℤ), (0 : Fin 3)) by
          have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h]
      have : (1 : OvRing W) = ovBasis W (0, 0) := by rw [ovBasis_apply, ovY_zero]; simp
      rw [this, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp [this]

/-- The basis of `M|_O` (`n ≥ 1`). -/
def fibreBasis {n : ℕ} (hn : 1 ≤ n) : Basis Unit k (fibreO W n) :=
  basisOfUnique (fibreGen W n) (fibreO_generator W hn)

end ArithCoh.UniversalWeierstrass
