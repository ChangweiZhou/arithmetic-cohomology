import RequestProject.Mumford.UniversalWeierstrass.DRRDivisor
import RequestProject.Mumford.UniversalWeierstrass.SchemeModel
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Gluing the chart modules of `𝒪(n·O)` and of `𝒪(n·O) ⊗ ω⁻¹` along the overlap

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §30 and the committed receipt.

A quasi-coherent sheaf on the two-chart curve is the same as two chart modules `M_Z`, `M_Y` with an
isomorphism of their base changes to the overlap ring. There is no triple overlap, so there is no
cocycle condition. Its global sections are the pairs that agree on the overlap. We build these
gluing data and identify their sections.

**`𝒪(n·O)`.** `M_Z = O(D₊Z)` and `M_Y = I_O^{-n}` (`MtwY`).
* `isLocalizedModule_MtwY`: `I_O^{-n} → O(D₊Y ∩ D₊Z)` is the localization at `z`.
* `ovMtwEquiv`: hence `O(D₊Y ∩ D₊Z) ⊗ I_O^{-n} ≅ O(D₊Y ∩ D₊Z)`.
* `glueN`: the transition `O_ov ⊗_Z O(D₊Z) ≅ O_ov ⊗_Y I_O^{-n}`.
* `mem_glueN_iff`: its sections are the pairs with `resZ f = h`. These are exactly the Čech cocycles
  (`glueN_H0N`). So the Čech model `H0N` is `H⁰` of the glued sheaf.

**`M = 𝒪(n·O) ⊗ ω⁻¹`.** `M_Z = ω_Z⁻¹` (`ωZinv`) and `M_Y = 𝒪(n·O) ⊗ ω_Y⁻¹` (`Mn`).
* `glueM`: the transition. It identifies the frames `1_n ⊗ η^∨` (`τM 1` on `D₊Z`, `1 ⊗ θ^∨` on
  `D₊Y`).
* These frames are dual to the global invariant differential `η = (−η_Z, η_Y)`
  (`omega_trivialization`): `τM_one_eta : (τM 1)(−η_Z) = 1` and `θdual_eta : θ^∨(η_Y) = 1`. So
  `glueM` is the dual of the transition of `ω`, twisted by `𝒪(n·O)`.
* `mem_glueM_iff`: `(τM h, g_Y ⊗ θ^∨)` is a section iff `resZ h = g_Y`. This is the gluing hypothesis
  of `effCmp_symbol` (and, for `g₂ = 1`, of `cmpN_symbol`).

**Not done.** The passage from this gluing datum to a Mathlib `SheafOfModules` on `curve W`.
-/

noncomputable section

open Module TensorProduct

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### `I_O^{-n}` localizes to the overlap ring -/

instance isLocalization_ovY : IsLocalization.Away (bz W) (OvRing W) := ovRing_isLocalizationY W

theorem isLocalizedModule_MtwY (n : ℕ) :
    IsLocalizedModule (Submonoid.powers (bz W)) (MtwY W n).subtype where
  map_units x := by
    obtain ⟨_, j, rfl⟩ := x
    rw [Module.End.isUnit_iff]
    have hu : IsUnit (resY W (bz W ^ j)) := by rw [map_pow]; exact (resY_bz_unit W).pow j
    constructor
    · intro a b hab
      simp only [Module.algebraMap_end_apply] at hab
      rw [smul_YOv, smul_YOv] at hab
      exact hu.mul_left_cancel hab
    · intro b
      refine ⟨(hu.unit⁻¹ : (OvRing W)ˣ) * b, ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [smul_YOv, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  surj y := by
    obtain ⟨j, b, hb⟩ := ov_surj_resY W y
    have hmem : resY W b ∈ MtwY W n :=
      mem_MtwY.mpr (Fil_mono W (by omega) (resY_mem_Fil W b))
    refine ⟨(⟨_, hmem⟩, ⟨bz W ^ j, j, rfl⟩), ?_⟩
    show resY W (bz W ^ j) * y = resY W b
    rw [map_pow, mul_comm, hb]
  exists_of_eq h := ⟨1, by rw [Subtype.ext h]⟩

/-- **`O_ov ⊗_{O(D₊Y)} I_O^{-n} ≅ O_ov`**, `a ⊗ h ↦ a h`. -/
def ovMtwEquiv (n : ℕ) : OvRing W ⊗[YRing W] MtwY W n ≃ₗ[OvRing W] OvRing W :=
  haveI := isLocalizedModule_MtwY W n
  (IsLocalizedModule.isBaseChange (Submonoid.powers (bz W)) (OvRing W) (MtwY W n).subtype).equiv

lemma ovMtwEquiv_tmul (n : ℕ) (a : OvRing W) (h : MtwY W n) :
    ovMtwEquiv W n (a ⊗ₜ h) = a * (h : OvRing W) := by
  haveI := isLocalizedModule_MtwY W n
  exact IsBaseChange.equiv_tmul _ a h

/-! ### The gluing datum of `𝒪(n·O)` -/

/-- `O_ov ⊗_{O(D₊Z)} O(D₊Z) ≅ O_ov`. -/
def ovZEquiv : OvRing W ⊗[ZRing W] ZRing W ≃+ OvRing W :=
  (TensorProduct.rid (ZRing W) (OvRing W)).toAddEquiv

lemma ovZEquiv_tmul (a : OvRing W) (f : ZRing W) : ovZEquiv W (a ⊗ₜ f) = resZ W f * a := by
  show TensorProduct.rid (ZRing W) (OvRing W) (a ⊗ₜ f) = _
  rw [TensorProduct.rid_tmul]; rfl

/-- **The transition of `𝒪(n·O)`**: `O_ov ⊗_Z O(D₊Z) ≅ O_ov ⊗_Y I_O^{-n}`. -/
def glueN (n : ℕ) : OvRing W ⊗[ZRing W] ZRing W ≃+ OvRing W ⊗[YRing W] MtwY W n :=
  (ovZEquiv W).trans (ovMtwEquiv W n).symm.toAddEquiv

/-- **Sections of the glued `𝒪(n·O)`**: `(f, h)` glue iff `f| = h` on the overlap. -/
theorem mem_glueN_iff (n : ℕ) (f : ZRing W) (h : MtwY W n) :
    glueN W n ((1 : OvRing W) ⊗ₜ f) = (1 : OvRing W) ⊗ₜ h ↔ resZ W f = h := by
  rw [glueN, AddEquiv.trans_apply]
  show (ovMtwEquiv W n).symm _ = _ ↔ _
  rw [LinearEquiv.symm_apply_eq, ovMtwEquiv_tmul, ovZEquiv_tmul, mul_one, one_mul]

/-- **The Čech `H⁰` is `H⁰` of the glued sheaf.** -/
theorem glueN_H0N (n : ℕ) (f : ZRing W) (h : OvRing W) (hh : h ∈ Mtw W n) :
    (f, (⟨h, hh⟩ : Mtw W n)) ∈ H0N W n ↔
      glueN W n ((1 : OvRing W) ⊗ₜ f) = (1 : OvRing W) ⊗ₜ (⟨h, hh⟩ : MtwY W n) := by
  rw [mem_glueN_iff, mem_H0N]

/-! ### The gluing datum of `𝒪(n·O) ⊗ ω⁻¹` -/

/-- `O_ov ⊗_Z ω_Z⁻¹ ≅ O_ov` via the frame `τM 1 = 1_n ⊗ η^∨`. -/
def ovMZEquiv : OvRing W ⊗[ZRing W] ωZinv W ≃+ OvRing W :=
  ((TensorProduct.congr (LinearEquiv.refl (ZRing W) (OvRing W)) (τM W).symm).trans
    (TensorProduct.rid (ZRing W) (OvRing W))).toAddEquiv

lemma ovMZEquiv_tmul (a : OvRing W) (h : ZRing W) :
    ovMZEquiv W (a ⊗ₜ τM W h) = resZ W h * a := by
  show TensorProduct.rid (ZRing W) (OvRing W)
    (TensorProduct.congr (LinearEquiv.refl (ZRing W) (OvRing W)) (τM W).symm (a ⊗ₜ τM W h)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul]; rfl

/-- `O_ov ⊗_Y (𝒪(n·O) ⊗ ω_Y⁻¹) ≅ O_ov` via the frame `θ^∨`. -/
def ovMYEquiv (n : ℕ) : OvRing W ⊗[YRing W] Mn W n ≃+ OvRing W :=
  ((TensorProduct.congr (LinearEquiv.refl (YRing W) (OvRing W)) (trivM W n)).toAddEquiv).trans
    ((ovMtwEquiv W n).toAddEquiv)

lemma ovMYEquiv_tmul (n : ℕ) (a : OvRing W) (gY : MtwY W n) :
    ovMYEquiv W n (a ⊗ₜ (gY ⊗ₜ θdual W)) = a * (gY : OvRing W) := by
  show ovMtwEquiv W n (TensorProduct.congr (LinearEquiv.refl (YRing W) (OvRing W)) (trivM W n)
    (a ⊗ₜ (gY ⊗ₜ θdual W))) = _
  rw [TensorProduct.congr_tmul, trivM_tmul, ωinvTriv_θdual, one_smul, LinearEquiv.refl_apply,
    ovMtwEquiv_tmul]

/-- **The transition of `𝒪(n·O) ⊗ ω⁻¹`**, identifying the frames `1_n ⊗ η^∨`. -/
def glueM (n : ℕ) : OvRing W ⊗[ZRing W] ωZinv W ≃+ OvRing W ⊗[YRing W] Mn W n :=
  (ovMZEquiv W).trans (ovMYEquiv W n).symm

/-- **Sections of the glued `𝒪(n·O) ⊗ ω⁻¹`**: `(τM h, g_Y ⊗ θ^∨)` glue iff `resZ h = g_Y`. -/
theorem mem_glueM_iff (n : ℕ) (h : ZRing W) (gY : MtwY W n) :
    glueM W n ((1 : OvRing W) ⊗ₜ τM W h) = (1 : OvRing W) ⊗ₜ (gY ⊗ₜ θdual W) ↔
      resZ W h = gY := by
  rw [glueM, AddEquiv.trans_apply, AddEquiv.symm_apply_eq, ovMYEquiv_tmul, ovMZEquiv_tmul,
    mul_one, one_mul]

/-- An element of `ω_Z⁻¹` as a functional on `ω_Z`. -/
def ωZinv.toDual (ψ : ωZinv W) : Module.Dual (ZRing W) (ωZ (W := W)) := ψ

/-- The frame `τM 1` is dual to `−η_Z`. -/
lemma τM_one_eta : ωZinv.toDual W (τM W 1) (-ηZ W) = 1 := by
  rw [ωZinv.toDual, τM_one, LinearMap.neg_apply, map_neg, neg_neg, ηZd, ← ηZ_basis]
  exact ((genBasis (ebZ W) (fbZ W)).dualBasis_apply_self 0 0).trans (if_pos rfl)

/-- The frame `θ^∨` is dual to `η_Y`. -/
lemma θdual_eta : θdual W (ηY W) = 1 := by
  rw [θdual, ← ηY_basis, show genBasis (ebY W) (fbY W) = θb W from rfl,
    Basis.dualBasis_apply_self, if_pos rfl]

/-- **The frames of `glueM` are dual to the global `η`**: `η = (−η_Z, η_Y)` glues by
`omega_trivialization`, and `(τM 1)(−η_Z) = 1 = θ^∨(η_Y)`. -/
theorem glueM_frames_dual :
    canonicalIso (Yloc W) (Zloc W) (locIso (OvRing W) (zY W) (PY W) (1 ⊗ₜ ηY W)) =
        locIso (OvRing W) (yZ W) (PZ W) (1 ⊗ₜ (-ηZ W)) ∧
      ωZinv.toDual W (τM W 1) (-ηZ W) = 1 ∧ θdual W (ηY W) = 1 := by
  refine ⟨?_, τM_one_eta W, θdual_eta W⟩
  rw [omega_trivialization, TensorProduct.tmul_neg, map_neg]

end ArithCoh.UniversalWeierstrass
