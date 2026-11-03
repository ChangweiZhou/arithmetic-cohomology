import RequestProject.Deligne.FRR.E09Chart
import Mathlib.RingTheory.Localization.Away.Basic

/-! # E09: the transition isomorphisms of the resolution charts (worker wF1)

`B = R[u,v]/(uv − ϖ)` (`frrChart ϖ 1`), `B[1/v] = frrChartAwayV ϖ`, `B[1/u] = frrChartAwayU ϖ`.
* `frrChartHom ϖ a b h : B → S` (`u ↦ a`, `v ↦ b`, given `ab = ϖ`), `frrChart_ringHom_ext`;
* `frrTrans ϖ : B[1/u] → B[1/v]` (`u' ↦ v⁻¹`, `v' ↦ u v²`) and `frrTransInv ϖ` (`u ↦ u'² v'`, `v ↦ u'⁻¹`);
  `frrTrans_comp_inv`, `frrTransInv_comp`: mutually inverse;
* `frrTransEquiv ϖ : B[1/u] ≃+* B[1/v]`, `frrTransAlgEquiv ϖ : B[1/u] ≃ₐ[R] B[1/v]`: the gluing
  `B_{i+1}[1/u_{i+1}] ≅ B_i[1/v_i]` of consecutive charts (the same isomorphism for every `i`).
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ArithCoh.Deligne.FRR
variable {R : Type*} [CommRing R]

local notation "q₁" ϖ => Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1})

/-- A ring map out of `R[u,v]/(uv − ϖ)`: `u ↦ a`, `v ↦ b`, `r ↦ algebraMap r`, given `ab = ϖ`. -/
def frrChartHom (ϖ : R) {S : Type*} [CommRing S] [Algebra R S] (a b : S)
    (h : a * b = algebraMap R S ϖ) : frrChart ϖ 1 →+* S := by
  refine Ideal.Quotient.lift _ (eval₂Hom (algebraMap R S) (fun j => if j = 0 then a else b)) ?_
  intro p hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp
  simp [frrChartRel, h]

section
variable (ϖ : R) {S : Type*} [CommRing S] [Algebra R S] (a b : S) (h : a * b = algebraMap R S ϖ)

theorem frrChartHom_u : frrChartHom ϖ a b h ((q₁ ϖ) (X 0)) = a := by simp [frrChartHom]
theorem frrChartHom_v : frrChartHom ϖ a b h ((q₁ ϖ) (X 1)) = b := by simp [frrChartHom]
theorem frrChartHom_C (r : R) : frrChartHom ϖ a b h ((q₁ ϖ) (C r)) = algebraMap R S r := by
  simp [frrChartHom]
end

theorem frrChart_C_ϖ' (ϖ : R) : (q₁ ϖ) (X 0) * (q₁ ϖ) (X 1) = (q₁ ϖ) (C ϖ) := by
  rw [← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span (by simp [frrChartRel])

/-- Two ring maps out of `R[u,v]/(uv − ϖ)` agreeing on `R`, `u`, `v` agree. -/
theorem frrChart_ringHom_ext (ϖ : R) {S : Type*} [CommRing S] {f g : frrChart ϖ 1 →+* S}
    (hC : ∀ r, f ((q₁ ϖ) (C r)) = g ((q₁ ϖ) (C r)))
    (hu : f ((q₁ ϖ) (X 0)) = g ((q₁ ϖ) (X 0))) (hv : f ((q₁ ϖ) (X 1)) = g ((q₁ ϖ) (X 1))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro j; fin_cases j
    · exact hu
    · exact hv

/-- `B[1/v]` for `B = R[u,v]/(uv − ϖ)`. -/
abbrev frrChartAwayV (ϖ : R) := Localization.Away ((q₁ ϖ) (X 1))
/-- `B[1/u]` for `B = R[u,v]/(uv − ϖ)`. -/
abbrev frrChartAwayU (ϖ : R) := Localization.Away ((q₁ ϖ) (X 0))

theorem frrChart_algebraMap_eq (ϖ : R) (r : R) : algebraMap R (frrChart ϖ 1) r = (q₁ ϖ) (C r) := rfl

theorem frrChart_away_algebraMap (ϖ : R) (s : frrChart ϖ 1) (r : R) :
    algebraMap R (Localization.Away s) r = algebraMap (frrChart ϖ 1) _ ((q₁ ϖ) (C r)) := by
  rw [IsScalarTower.algebraMap_apply R (frrChart ϖ 1) (Localization.Away s)]; rfl

theorem frrChart_away_uv (ϖ : R) (s : frrChart ϖ 1) :
    algebraMap (frrChart ϖ 1) (Localization.Away s) ((q₁ ϖ) (X 0)) *
      algebraMap (frrChart ϖ 1) (Localization.Away s) ((q₁ ϖ) (X 1)) =
      algebraMap R (Localization.Away s) ϖ := by
  rw [← map_mul, frrChart_C_ϖ']; exact (frrChart_away_algebraMap ϖ s ϖ).symm

theorem frr_trans_aux {S : Type*} [CommRing S] (a b w : S) (h : b * w = 1) :
    w * (a * b ^ 2) = a * b := by
  linear_combination (a * b) * h

theorem frr_trans_aux' {S : Type*} [CommRing S] (a b w : S) (h : a * w = 1) :
    a ^ 2 * b * w = a * b := by
  linear_combination (a * b) * h

/-- `B → B[1/v]`, `u ↦ v⁻¹`, `v ↦ u v²` (well defined: `v⁻¹ · u v² = uv = ϖ`). -/
def frrTransU (ϖ : R) : frrChart ϖ 1 →+* frrChartAwayV ϖ :=
  frrChartHom ϖ (IsLocalization.Away.invSelf ((q₁ ϖ) (X 1)))
    (algebraMap (frrChart ϖ 1) (frrChartAwayV ϖ) ((q₁ ϖ) (X 0)) *
      algebraMap (frrChart ϖ 1) (frrChartAwayV ϖ) ((q₁ ϖ) (X 1)) ^ 2)
    ((frr_trans_aux _ _ _ (IsLocalization.Away.mul_invSelf _)).trans (frrChart_away_uv ϖ _))

/-- `B → B[1/u]`, `u ↦ u² v`, `v ↦ u⁻¹`. -/
def frrTransV (ϖ : R) : frrChart ϖ 1 →+* frrChartAwayU ϖ :=
  frrChartHom ϖ (algebraMap (frrChart ϖ 1) (frrChartAwayU ϖ) ((q₁ ϖ) (X 0)) ^ 2 *
      algebraMap (frrChart ϖ 1) (frrChartAwayU ϖ) ((q₁ ϖ) (X 1)))
    (IsLocalization.Away.invSelf ((q₁ ϖ) (X 0)))
    ((frr_trans_aux' _ _ _ (IsLocalization.Away.mul_invSelf _)).trans (frrChart_away_uv ϖ _))

theorem frrTransU_isUnit (ϖ : R) : IsUnit (frrTransU ϖ ((q₁ ϖ) (X 0))) := by
  rw [frrTransU, frrChartHom_u]
  exact isUnit_iff_exists_inv'.mpr ⟨_, IsLocalization.Away.mul_invSelf _⟩

theorem frrTransV_isUnit (ϖ : R) : IsUnit (frrTransV ϖ ((q₁ ϖ) (X 1))) := by
  rw [frrTransV, frrChartHom_v]
  exact isUnit_iff_exists_inv'.mpr ⟨_, IsLocalization.Away.mul_invSelf _⟩

/-- **The transition map** `B_{i+1}[1/u] → B_i[1/v]` (`u' ↦ v⁻¹`, `v' ↦ u v²`). -/
def frrTrans (ϖ : R) : frrChartAwayU ϖ →+* frrChartAwayV ϖ :=
  IsLocalization.Away.lift ((q₁ ϖ) (X 0)) (frrTransU_isUnit ϖ)

/-- Its inverse `B_i[1/v] → B_{i+1}[1/u]` (`u ↦ u'² v'`, `v ↦ u'⁻¹`). -/
def frrTransInv (ϖ : R) : frrChartAwayV ϖ →+* frrChartAwayU ϖ :=
  IsLocalization.Away.lift ((q₁ ϖ) (X 1)) (frrTransV_isUnit ϖ)

theorem frr_inv_aux {S : Type*} [CommRing S] (a w z : S) (h1 : a * w = 1) (h2 : w * z = 1) :
    z = a := by
  linear_combination a * h2 - z * h1

theorem frr_trans_aux2 {S : Type*} [CommRing S] (a b w : S) (h : b * w = 1) :
    w ^ 2 * (a * b ^ 2) = a := by
  linear_combination a * (b * w + 1) * h

theorem frrTrans_algebraMap (ϖ : R) (p : frrChart ϖ 1) :
    frrTrans ϖ (algebraMap (frrChart ϖ 1) (frrChartAwayU ϖ) p) = frrTransU ϖ p :=
  IsLocalization.Away.lift_eq _ _ _

theorem frrTransInv_algebraMap (ϖ : R) (p : frrChart ϖ 1) :
    frrTransInv ϖ (algebraMap (frrChart ϖ 1) (frrChartAwayV ϖ) p) = frrTransV ϖ p :=
  IsLocalization.Away.lift_eq _ _ _

theorem frrTrans_invSelf (ϖ : R) :
    frrTrans ϖ (IsLocalization.Away.invSelf ((q₁ ϖ) (X 0))) =
      algebraMap (frrChart ϖ 1) (frrChartAwayV ϖ) ((q₁ ϖ) (X 1)) := by
  refine frr_inv_aux _ (IsLocalization.Away.invSelf ((q₁ ϖ) (X 1))) _
    (IsLocalization.Away.mul_invSelf _) ?_
  have h := congrArg (frrTrans ϖ) (IsLocalization.Away.mul_invSelf (S := frrChartAwayU ϖ) ((q₁ ϖ) (X 0)))
  rw [map_mul, map_one, frrTrans_algebraMap, frrTransU, frrChartHom_u] at h
  exact h

theorem frrTransInv_invSelf (ϖ : R) :
    frrTransInv ϖ (IsLocalization.Away.invSelf ((q₁ ϖ) (X 1))) =
      algebraMap (frrChart ϖ 1) (frrChartAwayU ϖ) ((q₁ ϖ) (X 0)) := by
  refine frr_inv_aux _ (IsLocalization.Away.invSelf ((q₁ ϖ) (X 0))) _
    (IsLocalization.Away.mul_invSelf _) ?_
  have h := congrArg (frrTransInv ϖ) (IsLocalization.Away.mul_invSelf (S := frrChartAwayV ϖ) ((q₁ ϖ) (X 1)))
  rw [map_mul, map_one, frrTransInv_algebraMap, frrTransV, frrChartHom_v] at h
  exact h

theorem frrTrans_comp_inv (ϖ : R) : (frrTrans ϖ).comp (frrTransInv ϖ) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((q₁ ϖ) (X 1)))
  apply frrChart_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTransInv_algebraMap, frrTransV, frrChartHom_C, frrChart_away_algebraMap ϖ ((q₁ ϖ) (X 0)) r,
      frrTrans_algebraMap, frrTransU, frrChartHom_C]
    exact frrChart_away_algebraMap ϖ _ r
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTransInv_algebraMap, frrTransV, frrChartHom_u, map_mul, map_pow, frrTrans_algebraMap,
      frrTrans_algebraMap, frrTransU, frrChartHom_u, frrChartHom_v]
    exact frr_trans_aux2 _ _ _ (IsLocalization.Away.mul_invSelf _)
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTransInv_algebraMap, frrTransV, frrChartHom_v]
    exact frrTrans_invSelf ϖ

theorem frr_trans_aux3 {S : Type*} [CommRing S] (a b w : S) (h : a * w = 1) :
    a ^ 2 * b * w ^ 2 = b := by
  linear_combination b * (a * w + 1) * h

theorem frrTransInv_comp (ϖ : R) : (frrTransInv ϖ).comp (frrTrans ϖ) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((q₁ ϖ) (X 0)))
  apply frrChart_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTrans_algebraMap, frrTransU, frrChartHom_C, frrChart_away_algebraMap ϖ ((q₁ ϖ) (X 1)) r,
      frrTransInv_algebraMap, frrTransV, frrChartHom_C]
    exact frrChart_away_algebraMap ϖ _ r
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTrans_algebraMap, frrTransU, frrChartHom_u]
    exact frrTransInv_invSelf ϖ
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      frrTrans_algebraMap, frrTransU, frrChartHom_v, map_mul, map_pow, frrTransInv_algebraMap,
      frrTransInv_algebraMap, frrTransV, frrChartHom_u, frrChartHom_v]
    exact frr_trans_aux3 _ _ _ (IsLocalization.Away.mul_invSelf _)

/-- **The transition isomorphism** `B_{i+1}[1/u] ≃ B_i[1/v]` of the resolution charts
(`B = R[u,v]/(uv − ϖ)`; `u_{i+1} = v_i⁻¹`, `v_{i+1} = u_i v_i²`). -/
def frrTransEquiv (ϖ : R) : frrChartAwayU ϖ ≃+* frrChartAwayV ϖ :=
  RingEquiv.ofRingHom (frrTrans ϖ) (frrTransInv ϖ) (frrTrans_comp_inv ϖ) (frrTransInv_comp ϖ)

theorem frrTrans_algebraMap_R (ϖ : R) (r : R) :
    frrTrans ϖ (algebraMap R (frrChartAwayU ϖ) r) = algebraMap R (frrChartAwayV ϖ) r := by
  rw [frrChart_away_algebraMap ϖ ((q₁ ϖ) (X 0)) r, frrTrans_algebraMap, frrTransU, frrChartHom_C]

/-- The transition isomorphism as an `R`-algebra isomorphism. -/
def frrTransAlgEquiv (ϖ : R) : frrChartAwayU ϖ ≃ₐ[R] frrChartAwayV ϖ :=
  AlgEquiv.ofRingEquiv (f := frrTransEquiv ϖ) (frrTrans_algebraMap_R ϖ)

end ArithCoh.Deligne.FRR
