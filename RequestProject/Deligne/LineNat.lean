import RequestProject.Deligne.Remodel
import RequestProject.Deligne.LineScale

/-!
# Rescaling and naturality of the line assemblies (D3d-4, part 2)

Abstract line algebra over any commutative ring `R`, for D3b-1's `pairLines` (from
`LineScale`'s `arrowCongr_smul` and `homCancel_symm_natural`):
* `pairLines_smul`: rescaling the two steps of `pairLines` by `c`, `d` rescales it by `c d⁻¹`;
* `pairLines_smulOfUnit`, `pairLines_natural_equiv`: the same as equalities of equivalences;
* `pairLines_natural`: `pairLines` is natural in isomorphisms of the four `λ`-lines compatible
  with the steps.
-/

noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R]

section PairLines

variable {LO LM LN LD X P Q LO' LM' LN' LD' : Type u} [AddCommGroup LO] [Module R LO]
  [AddCommGroup LM] [Module R LM] [AddCommGroup LN] [Module R LN] [AddCommGroup LD] [Module R LD]
  [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup LO'] [Module R LO'] [AddCommGroup LM'] [Module R LM'] [AddCommGroup LN']
  [Module R LN'] [AddCommGroup LD'] [Module R LD']
  [Module.Invertible R LO] [Module.Invertible R LM] [Module.Invertible R X]
  [Module.Invertible R LO'] [Module.Invertible R LM']

/-- **Rescaling the steps rescales `pairLines`**: by `c d⁻¹` if `a_N` is scaled by `c` and `a_D`
by `d`. -/
theorem pairLines_smul (aN aN' : LN ≃ₗ[R] LM ⊗[R] (X ⊗[R] P)) (aD aD' : LD ≃ₗ[R] LO ⊗[R] (X ⊗[R] Q))
    (c d : Rˣ) (hN : ∀ y, aN' y = (c : R) • aN y) (hD : ∀ y, aD' y = (d : R) • aD y)
    (F : LD ⊗[R] LM →ₗ[R] LN ⊗[R] LO) :
    pairLines aN' aD' F = ((c * d⁻¹ : Rˣ) : R) • pairLines aN aD F := by
  simp only [pairLines, LinearEquiv.trans_apply]
  rw [arrowCongr_smul ((TensorProduct.congr aD (LinearEquiv.refl R LM)).trans
      (rearr LO (X ⊗[R] Q) LM)) ((TensorProduct.congr aD' (LinearEquiv.refl R LM)).trans
      (rearr LO (X ⊗[R] Q) LM)) ((TensorProduct.congr aN (LinearEquiv.refl R LO)).trans
      (rearr' LM (X ⊗[R] P) LO)) ((TensorProduct.congr aN' (LinearEquiv.refl R LO)).trans
      (rearr' LM (X ⊗[R] P) LO)) c d (fun x => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, congr_refl_smul aD aD' _ hD, map_smul])
    (fun y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, congr_refl_smul aN aN' _ hN, map_smul]),
    map_smul, map_smul]

/-- **`pairLines` is natural** in isomorphisms of the lines compatible with the steps. -/
theorem pairLines_natural (φO : LO ≃ₗ[R] LO') (φM : LM ≃ₗ[R] LM') (φN : LN ≃ₗ[R] LN')
    (φD : LD ≃ₗ[R] LD') (aN : LN ≃ₗ[R] LM ⊗[R] (X ⊗[R] P)) (aD : LD ≃ₗ[R] LO ⊗[R] (X ⊗[R] Q))
    (aN' : LN' ≃ₗ[R] LM' ⊗[R] (X ⊗[R] P)) (aD' : LD' ≃ₗ[R] LO' ⊗[R] (X ⊗[R] Q))
    (hN : ∀ y, aN' (φN y) = TensorProduct.congr φM (LinearEquiv.refl R _) (aN y))
    (hD : ∀ y, aD' (φD y) = TensorProduct.congr φO (LinearEquiv.refl R _) (aD y))
    (F : LD ⊗[R] LM →ₗ[R] LN ⊗[R] LO) :
    pairLines aN' aD' (LinearEquiv.arrowCongr (TensorProduct.congr φD φM)
      (TensorProduct.congr φN φO) F) = pairLines aN aD F := by
  set ψ := TensorProduct.congr φO φM
  have hα : (TensorProduct.congr φD φM).trans ((TensorProduct.congr aD' (LinearEquiv.refl R LM')).trans
      (rearr LO' (X ⊗[R] Q) LM')) = ((TensorProduct.congr aD (LinearEquiv.refl R LM)).trans
      (rearr LO (X ⊗[R] Q) LM)).trans (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun y m => ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hD]
    generalize aD y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
    | tmul o q => simp [rearr, ψ]
  have hβ : (TensorProduct.congr φN φO).trans ((TensorProduct.congr aN' (LinearEquiv.refl R LO')).trans
      (rearr' LM' (X ⊗[R] P) LO')) = ((TensorProduct.congr aN (LinearEquiv.refl R LO)).trans
      (rearr' LM (X ⊗[R] P) LO)).trans (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun y o => ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hN]
    generalize aN y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
    | tmul m p => simp [rearr', ψ]
  have key : LinearEquiv.arrowCongr ((TensorProduct.congr aD' (LinearEquiv.refl R LM')).trans
      (rearr LO' (X ⊗[R] Q) LM')) ((TensorProduct.congr aN' (LinearEquiv.refl R LO')).trans
      (rearr' LM' (X ⊗[R] P) LO')) (LinearEquiv.arrowCongr (TensorProduct.congr φD φM)
        (TensorProduct.congr φN φO) F) = LinearEquiv.arrowCongr
      (TensorProduct.congr ψ (LinearEquiv.refl R _)) (TensorProduct.congr ψ (LinearEquiv.refl R _))
      (LinearEquiv.arrowCongr ((TensorProduct.congr aD (LinearEquiv.refl R LM)).trans
        (rearr LO (X ⊗[R] Q) LM)) ((TensorProduct.congr aN (LinearEquiv.refl R LO)).trans
        (rearr' LM (X ⊗[R] P) LO)) F) := by
    calc _ = LinearEquiv.arrowCongr ((TensorProduct.congr φD φM).trans
          ((TensorProduct.congr aD' (LinearEquiv.refl R LM')).trans (rearr LO' (X ⊗[R] Q) LM')))
          ((TensorProduct.congr φN φO).trans ((TensorProduct.congr aN' (LinearEquiv.refl R LO')).trans
          (rearr' LM' (X ⊗[R] P) LO'))) F := rfl
      _ = LinearEquiv.arrowCongr (((TensorProduct.congr aD (LinearEquiv.refl R LM)).trans
          (rearr LO (X ⊗[R] Q) LM)).trans (TensorProduct.congr ψ (LinearEquiv.refl R _)))
          (((TensorProduct.congr aN (LinearEquiv.refl R LO)).trans
          (rearr' LM (X ⊗[R] P) LO)).trans (TensorProduct.congr ψ (LinearEquiv.refl R _))) F := by
        rw [hα, hβ]
      _ = _ := rfl
  simp only [pairLines, LinearEquiv.trans_apply]
  rw [key, homCancel_symm_natural]

/-- `pairLines_smul` at the level of equivalences, for steps rescaled by `smulOfUnit`. -/
theorem pairLines_smulOfUnit (aN : LN ≃ₗ[R] LM ⊗[R] (X ⊗[R] P)) (aD : LD ≃ₗ[R] LO ⊗[R] (X ⊗[R] Q))
    (c d u : Rˣ) (hu : c * d⁻¹ = u) :
    pairLines (aN.trans (LinearEquiv.smulOfUnit c)) (aD.trans (LinearEquiv.smulOfUnit d)) =
      (pairLines aN aD).trans (LinearEquiv.smulOfUnit u) :=
  LinearEquiv.ext fun F => by
    rw [pairLines_smul aN _ aD _ c d (fun _ => rfl) (fun _ => rfl) F, ← hu]; rfl

/-- `pairLines_natural` at the level of equivalences. -/
theorem pairLines_natural_equiv (φO : LO ≃ₗ[R] LO') (φM : LM ≃ₗ[R] LM') (φN : LN ≃ₗ[R] LN')
    (φD : LD ≃ₗ[R] LD') (aN : LN ≃ₗ[R] LM ⊗[R] (X ⊗[R] P)) (aD : LD ≃ₗ[R] LO ⊗[R] (X ⊗[R] Q))
    (aN' : LN' ≃ₗ[R] LM' ⊗[R] (X ⊗[R] P)) (aD' : LD' ≃ₗ[R] LO' ⊗[R] (X ⊗[R] Q))
    (hN : φN.trans aN' = aN.trans (TensorProduct.congr φM (LinearEquiv.refl R _)))
    (hD : φD.trans aD' = aD.trans (TensorProduct.congr φO (LinearEquiv.refl R _))) :
    (LinearEquiv.arrowCongr (TensorProduct.congr φD φM) (TensorProduct.congr φN φO)).trans
      (pairLines aN' aD') = pairLines aN aD :=
  LinearEquiv.ext fun F => pairLines_natural φO φM φN φD aN aD aN' aD'
    (fun y => LinearEquiv.congr_fun hN y) (fun y => LinearEquiv.congr_fun hD y) F

end PairLines

end ArithCoh.Deligne
