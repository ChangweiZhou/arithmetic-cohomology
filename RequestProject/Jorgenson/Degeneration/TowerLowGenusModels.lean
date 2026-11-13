module

public import RequestProject.Jorgenson.ForwardJorgensonM0v5
public import RequestProject.Jorgenson.Degeneration.TowerLowGenusFibre

/-!
# The genus-1 fibres of pair 0 of the route-D tower are Tate models (`hF₀` of M0v5)

The member-0 fibres of pair 0 of `towerSupply3 hL` (= `pairZeroSync pairZeroN₀`, Fay data
`pairZeroSyncFay …`: seeds `pairZeroN₀`, B-period data `pairZeroP₀ (1/2)`) are the plumbed P¹'s
`Fiber tateBase τₘ` with the grafted metric, period matrix `N₀.bPeriodMatrix P₀ … (m + k₀)` and
zero characteristic. Their θ-norm is the Tate θ-norm:

* the period matrix is the `1 × 1` matrix `(τ′)` exactly (`pairZeroN₀_bPeriod_inr`);
* the Tate characteristic is `(0, 0)` (`tateDelta_eq_true`, `tateSpinKind_characteristic`);
* reindexing `Empty ⊕ Unit ≃ Fin 1` (`thetaCharNormSq_reindex`).

Hence **`towerSupply3_hF₀`**: every fibre (not only eventually) is a `GenusOneModel`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerLowGenus

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal ArithCoh.Jorgenson.Theta

/-- The θ-norm of a `1 × 1` period matrix `(τ′)` with zero characteristic, indexed by
`Empty ⊕ Unit`, is the Tate θ-norm. -/
theorem thetaCharNormSq_emptyUnit_tate (τ : Parameter) (Ω : Matrix (Empty ⊕ Unit) (Empty ⊕ Unit) ℂ)
    (hΩ : Ω (Sum.inr ()) (Sum.inr ()) = tatePeriod τ) :
    thetaCharNormSq Ω (Sum.elim (fun e => e.elim) 0) (Sum.elim (fun e => e.elim) 0) =
      thetaCharNormSq (tateOmega τ) (tateCharA τ) (tateCharB τ) := by
  let e : (Empty ⊕ Unit) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => Sum.inr ()
      left_inv := fun x => by rcases x with x | x; exact x.elim; rfl
      right_inv := fun x => Subsingleton.elim _ _ }
  rw [← thetaCharNormSq_reindex e (tateOmega τ) (tateCharA τ) (tateCharB τ)]
  have hch := tateSpinKind_characteristic τ
  rw [tateDelta_eq_true, if_pos rfl] at hch
  congr 1
  · funext i j
    rcases i with i | i
    · exact i.elim
    rcases j with j | j
    · exact j.elim
    rw [hΩ, Matrix.submatrix_apply, tateOmega_eq]
    rfl
  · funext i
    rcases i with i | i
    · exact i.elim
    change (0 : ℝ) = (ArithCoh.Archimedean.AtlasPort.PaperJ.genusOneSpinCharacteristic
      (tateSpinKind τ)).1
    rw [hch]
  · funext i
    rcases i with i | i
    · exact i.elim
    change (0 : ℝ) = (ArithCoh.Archimedean.AtlasPort.PaperJ.genusOneSpinCharacteristic
      (tateSpinKind τ)).2
    rw [hch]

variable (hL : LiftBilinearMarkedR)

/-- **`hF₀` of M0v5, proved**: every genus-1 fibre of pair 0 of the route-D tower is a Tate model
on targets (in particular a `GenusOneModel`), with the exact θ-norm. -/
theorem towerSupply3_fibre₀_genusOneModel (m : ℕ) :
    GenusOneModel (((towerSupply3 hL).geom 0).pair.fibre₀
      ((towerFayBaseDataEv3 hL).fay 0).N₀ ((towerFayBaseDataEv3 hL).fay 0).P₀
      ((towerFayBaseDataEv3 hL).fay 0).k₀ m) := by
  have hτ := ((towerFayBaseDataEv3 hL).fay 0).hτ₀ m
  have hθ : thetaCharNormSq (((towerSupply3 hL).geom 0).pair.period₀
        ((towerFayBaseDataEv3 hL).fay 0).N₀ ((towerFayBaseDataEv3 hL).fay 0).P₀
        ((towerFayBaseDataEv3 hL).fay 0).k₀ m)
        ((towerSupply3 hL).geom 0).pair.fibreα₀ ((towerSupply3 hL).geom 0).pair.fibreβ₀ =
      thetaCharNormSq (tateOmega (((towerSupply3 hL).geom 0).pair.τ m))
        (tateCharA (((towerSupply3 hL).geom 0).pair.τ m))
        (tateCharB (((towerSupply3 hL).geom 0).pair.τ m)) := by
    refine thetaCharNormSq_emptyUnit_tate _ _ ?_
    rw [← hτ]
    exact pairZeroN₀_bPeriod_inr (1 / 2) pairZero_hr₀ pairZero_hr1₀ _
  exact Or.inl (tateModelOnTargets_fibreSurface _ _ _ _ _ hθ)

/-- `hF₀` in the form taken by M0v5. -/
theorem towerSupply3_hF₀ :
    ∀ᶠ m in atTop, GenusOneModel (((towerSupply3 hL).geom 0).pair.fibre₀
      ((towerFayBaseDataEv3 hL).fay 0).N₀ ((towerFayBaseDataEv3 hL).fay 0).P₀
      ((towerFayBaseDataEv3 hL).fay 0).k₀ m) :=
  Eventually.of_forall (towerSupply3_fibre₀_genusOneModel hL)

end ArithCoh.Jorgenson.Degeneration.TowerLowGenus
