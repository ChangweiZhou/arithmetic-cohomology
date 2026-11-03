import RequestProject.Mumford.UniversalWeierstrass.PairingN

/-!
# `𝒪(w·O) ⊗ ω⁻¹` near `O` for every `w ∈ ℤ`, and its norms along `j·O`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §33 and the committed receipt.

The `ℤ`-indexed version of `PairingN.lean`.
* `FilY w`: `𝒪(w·O)` on `D₊Y` as a module over `O(D₊Y)`, the functions of pole order `≤ w` at
  `O` (for `w ≤ 0`, `I_O^{−w}`; `mem_negY_iff`).
* `IO_pow_smul_FilY`: `I_O^j · 𝒪((w+j)·O) = 𝒪(w·O)`, for all `w ∈ ℤ`.
* `MG w = 𝒪(w·O) ⊗ ω⁻¹` on `D₊Y`, with the local generator `m0G w = e_w ⊗ θ^∨`.
* `restrictG_generator`: `M|_{jO}` is free of rank one over `O_{jO}` on `1 ⊗ m0G w`, for **every**
  `j` and `w`.
* `pairingG w j = N_{jO}(MG w)`, free of rank one on `N_{jO}(m0G w)` (`pairingG_generator`).
-/

open Polynomial Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split cotangentDetLine)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **`𝒪(w·O)` on `D₊(Y)`**, for any `w ∈ ℤ`. -/
def FilY (w : ℤ) : Submodule (YRing W) (OvRing W) where
  carrier := Fil W w
  add_mem' := (Fil W w).add_mem
  zero_mem' := (Fil W w).zero_mem
  smul_mem' g h hh := by
    change resY W g * h ∈ Fil W w
    have := mul_mem_Fil (resY_mem_Fil W g) hh
    simpa using this

variable {W} in
lemma mem_FilY {w : ℤ} {h : OvRing W} : h ∈ FilY W w ↔ h ∈ Fil W w := Iff.rfl

/-- **`I_O^j · 𝒪((w+j)·O) = 𝒪(w·O)`.** -/
theorem IO_pow_smul_FilY (j : ℕ) (w : ℤ) : IO W ^ j • FilY W (w + j) = FilY W w := by
  refine le_antisymm ?_ (fun h hh => ?_)
  · refine Submodule.smul_le.mpr fun r hr h hh => ?_
    rw [mem_FilY] at hh ⊢
    rw [smul_YOv]
    have := mul_mem_Fil (resY_mem_Fil_of_mem_IO_pow hr) hh
    rwa [show -(j : ℤ) + (w + j) = w by ring] at this
  · have hF : h ∈ Fil W w := mem_FilY.mp hh
    have hF' : h ∈ FilY W (w + j) := mem_FilY.mpr (Fil_mono W (by omega) hF)
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ {vY W, xp W, zY W} (span_v_xp_zY W)
      h fun ⟨r, hr⟩ => ⟨j, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · have hmem : ovY W 1 ^ j * ovBasis W (-1, 1) ^ (2 * j) * h ∈ FilY W (w + j) := by
        rw [mem_FilY]
        have h1 : ovY W 1 ^ j ∈ Fil W (j * 3) := pow_mem_Fil
          (by simpa [ovBasis_apply] using basis_mem_Fil (W := W) (1, 0) (by simp [wt])) j
        have h2 : ovBasis W (-1, 1) ^ (2 * j) ∈ Fil W ((2 * j : ℕ) * (-1)) :=
          pow_mem_Fil (basis_mem_Fil _ (by simp [wt])) _
        have := mul_mem_Fil (mul_mem_Fil h1 h2) hF
        convert this using 2
        push_cast; ring
      have e : vY W ^ j • h = xp W ^ j • (ovY W 1 ^ j * ovBasis W (-1, 1) ^ (2 * j) * h) := by
        rw [smul_YOv, smul_YOv, map_pow, map_pow, resY_vY, resY_xp]
        ring
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (xp_mem_IO W) j) hmem
    · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (xp_mem_IO W) j) hF'
    · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (zY_mem_IO W) j) hF'

/-- `𝒪(w·O) ⊗ ω⁻¹` on `D₊(Y)`. -/
abbrev MG (w : ℤ) := ↥(FilY W w) ⊗[YRing W] ωYinv W

/-- Trivialising `ω⁻¹` by `θ^∨`. -/
def trivMG (w : ℤ) : MG W w ≃ₗ[YRing W] ↥(FilY W w) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (ωinvTriv W)).trans (TensorProduct.rid _ _)

lemma trivMG_tmul (w : ℤ) (h : FilY W w) (ψ : ωYinv W) :
    trivMG W w (h ⊗ₜ ψ) = ωinvTriv W ψ • h := by
  simp [trivMG]

/-- The monomial of weight `w`, a local generator of `𝒪(w·O)` at `O`. -/
def eG (w : ℤ) : FilY W w := ⟨ovBasis W (wtIdx w), mem_FilY.mpr (basis_mem_Fil _ (by rw [wt_wtIdx]))⟩

/-- The local generator `e_w ⊗ θ^∨`. -/
def m0G (w : ℤ) : MG W w := eG W w ⊗ₜ θdual W

lemma trivMG_m0G (w : ℤ) : trivMG W w (m0G W w) = eG W w := by
  rw [m0G, trivMG_tmul, ωinvTriv_θdual, one_smul]

/-! ### Restriction to `j·O` -/

lemma mem_smul_top_iffG (j : ℕ) (w : ℤ) (h : FilY W w) :
    h ∈ (IO W ^ j • (⊤ : Submodule (YRing W) (FilY W w))) ↔ (h : OvRing W) ∈ Fil W (w - j) := by
  have e : (IO W ^ j • (⊤ : Submodule (YRing W) (FilY W w))).map (FilY W w).subtype =
      FilY W (w - j) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    have := IO_pow_smul_FilY W j (w - j)
    rwa [sub_add_cancel] at this
  rw [← mem_FilY (W := W), ← e, Submodule.mem_map]
  constructor
  · intro hh; exact ⟨h, hh, rfl⟩
  · rintro ⟨h', hh', he⟩
    rwa [← Subtype.ext he]

/-- The coordinates at the top `j` weights `w, w−1, …, w−j+1`. -/
def topCoordG (w : ℤ) (j : ℕ) : FilY W w →ₗ[k] (Fin j → k) where
  toFun h i := (ovBasis W).repr (h : OvRing W) (wtIdx (w - i))
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

lemma topCoordG_eq_zero_iff (j : ℕ) (w : ℤ) (h : FilY W w) :
    topCoordG W w j h = 0 ↔ (h : OvRing W) ∈ Fil W (w - j) := by
  have hF : (h : OvRing W) ∈ Fil W w := mem_FilY.mp h.2
  constructor
  · intro h0
    rw [mem_Fil]
    intro q hq
    by_cases hq' : w < wt q
    · exact mem_Fil.mp hF q hq'
    · have hi : (w - wt q).toNat < j := by omega
      have := congrFun h0 ⟨_, hi⟩
      simp only [topCoordG, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel, wtIdx_wt] at this
  · intro hh
    funext i
    exact mem_Fil.mp hh _ (by rw [wt_wtIdx]; have := i.isLt; omega)

/-- The triangular matrix of `[g] ↦ [g · e_w]`. -/
def triMatG (w : ℤ) (j : ℕ) : Matrix (Fin j) (Fin j) k := fun i l =>
  (ovBasis W).repr (resY W (onoFun W l) * ovBasis W (wtIdx w)) (wtIdx (w - i))

lemma triMatG_mem (w : ℤ) (l : ℕ) :
    resY W (onoFun W l) * ovBasis W (wtIdx w) ∈ Fil W (w - l) ∧
      lc W (w - l) (resY W (onoFun W l) * ovBasis W (wtIdx w)) = 1 := by
  have h1 := basis_mem_Fil (W := W) (wtIdx (-(l : ℤ))) le_rfl
  have h2 := basis_mem_Fil (W := W) (wtIdx w) le_rfl
  rw [wt_wtIdx] at h1 h2
  rw [resY_onoFun]
  refine ⟨by convert mul_mem_Fil h1 h2 using 2; ring, ?_⟩
  have := lc_mul h1 h2
  rw [show -(l : ℤ) + w = w - l by ring] at this
  rw [this]
  have e1 := lc_basis (W := W) (wtIdx (-(l : ℤ)))
  have e2 := lc_basis (W := W) (wtIdx w)
  rw [wt_wtIdx] at e1 e2
  rw [e1, e2, mul_one]

lemma triMatG_det (w : ℤ) (j : ℕ) : (triMatG W w j).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have := (triMatG_mem W w i).2
    rw [lc_apply] at this
    exact this
  · intro i l hil
    have hlt : (i : ℕ) < l := hil
    exact mem_Fil.mp (triMatG_mem W w l).1 _ (by rw [wt_wtIdx]; omega)

lemma topCoordG_smul_eG (j : ℕ) (w : ℤ) (g : YRing W) :
    topCoordG W w j (g • eG W w) = (triMatG W w j).mulVec (onoCoord W j g) := by
  funext i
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
  simp only [topCoordG, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_YOv, eG,
    Matrix.mulVec, dotProduct, triMatG]
  rw [hdecomp, add_mul, map_add, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, Finsupp.coe_add, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hz : (ovBasis W).repr ((resY W g - ∑ l : Fin j, onoCoord W j g l • resY W (onoFun W l)) *
      ovBasis W (wtIdx w)) (wtIdx (w - i)) = 0 := by
    have h2 := basis_mem_Fil (W := W) (wtIdx w) le_rfl
    rw [wt_wtIdx] at h2
    exact mem_Fil.mp (mul_mem_Fil hrest h2) _ (by rw [wt_wtIdx]; have := i.isLt; omega)
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- `M|_{jO} ≅ 𝒪(w·O)/I_O^j·𝒪(w·O)`. -/
def restrictEquivG (w : ℤ) (j : ℕ) :
    (YRing W ⧸ IO W ^ j) ⊗[YRing W] MG W w ≃ₗ[YRing W]
      ↥(FilY W w) ⧸ (IO W ^ j • (⊤ : Submodule (YRing W) (FilY W w))) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (trivMG W w)).trans
    (quotTensorEquivQuotSMul (FilY W w) (IO W ^ j))

lemma restrictEquivG_tmul (w : ℤ) (j : ℕ) (g : YRing W) (x : MG W w) :
    restrictEquivG W w j (Ideal.Quotient.mk _ g ⊗ₜ x) =
      Submodule.Quotient.mk (g • trivMG W w x) := by
  simp [restrictEquivG]

/-- The top-weight coordinates on `𝒪(w·O)/I_O^j·𝒪(w·O)`. -/
def topCoordQG (w : ℤ) (j : ℕ) :
    (↥(FilY W w) ⧸ (IO W ^ j • (⊤ : Submodule (YRing W) (FilY W w)))) →ₗ[k] (Fin j → k) :=
  (Submodule.liftQ ((IO W ^ j • (⊤ : Submodule (YRing W) (FilY W w))).restrictScalars k)
    (topCoordG W w j) (by
      intro h hh
      rw [Submodule.restrictScalars_mem] at hh
      rw [LinearMap.mem_ker]
      exact (topCoordG_eq_zero_iff W j w h).mpr ((mem_smul_top_iffG W j w h).mp hh))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

lemma topCoordQG_mk (w : ℤ) (j : ℕ) (h : FilY W w) :
    topCoordQG W w j (Submodule.Quotient.mk h) = topCoordG W w j h := rfl

lemma topCoordQG_injective (w : ℤ) (j : ℕ) : Function.Injective (topCoordQG W w j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [topCoordQG_mk, topCoordG_eq_zero_iff W j w] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  exact (mem_smul_top_iffG W j w h).mpr hx

lemma triMatG_isUnit (w : ℤ) (j : ℕ) : IsUnit (triMatG W w j) := by
  rw [Matrix.isUnit_iff_isUnit_det, triMatG_det]; exact isUnit_one

lemma restrictEquivG_smul_gen (w : ℤ) (j : ℕ) (b : YRing W ⧸ IO W ^ j) :
    topCoordQG W w j (restrictEquivG W w j (b • ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m0G W w))) =
      (triMatG W w j).mulVec (onoEquiv W j b) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, restrictEquivG_tmul, trivMG_m0G,
    topCoordQG_mk, topCoordG_smul_eG, onoEquiv_mk]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **`M|_{jO}` is free of rank one on `1 ⊗ (e_w ⊗ θ^∨)`**, for every `j` and every `w ∈ ℤ`. -/
theorem restrictG_generator (w : ℤ) (j : ℕ) :
    Function.Bijective (mulBy (k := k) (B := YRing W ⧸ IO W ^ j)
      ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m0G W w)) := by
  letI := (triMatG_isUnit W w j).invertible
  constructor
  · intro a b hab
    have h1 := congrArg (fun x => topCoordQG W w j (restrictEquivG W w j x)) hab
    simp only [mulBy_apply] at h1
    rw [restrictEquivG_smul_gen, restrictEquivG_smul_gen] at h1
    have h2 := congrArg (⅟(triMatG W w j)).mulVec h1
    simp only [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec] at h2
    exact (onoEquiv W j).injective h2
  · intro x
    set c := topCoordQG W w j (restrictEquivG W w j x)
    refine ⟨(onoEquiv W j).symm ((⅟(triMatG W w j)).mulVec c), ?_⟩
    apply (restrictEquivG W w j).injective
    apply topCoordQG_injective W w j
    simp only [mulBy_apply]
    rw [restrictEquivG_smul_gen, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      mul_invOf_self, Matrix.one_mulVec]

/-! ### The pairing line -/

/-- **`N_{jO}(𝒪(w·O) ⊗ ω⁻¹)`** (norm convention). -/
abbrev pairingG (w : ℤ) (j : ℕ) := pairing (nODiv W j) (MG W w)

/-- `N_{jO}(e_w ⊗ θ^∨)`. -/
def pairingGenG (w : ℤ) (j : ℕ) : pairingG W w j := pairingOf (nODiv W j) (m0G W w)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 2000000 in
/-- **`N_{jO}(MG w)` is free of rank one** on `N_{jO}(e_w ⊗ θ^∨)`. -/
theorem pairingG_generator (w : ℤ) (j : ℕ) (f : pairingG W w j) :
    ∃! c : k, f = c • pairingGenG W w j :=
  normOf_generator (onoBasis W j) _ (restrictG_generator W w j) f

/-- The basis of `N_{jO}(MG w)`. -/
def pairingBasisG (w : ℤ) (j : ℕ) : Basis Unit k (pairingG W w j) :=
  basisOfUnique (pairingGenG W w j) (pairingG_generator W w j)

lemma pairingBasisG_apply (w : ℤ) (j : ℕ) (u : Unit) : pairingBasisG W w j u = pairingGenG W w j :=
  basisOfUnique_apply _ _ u

end ArithCoh.UniversalWeierstrass
