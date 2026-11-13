module

public import RequestProject.Jorgenson.ForwardJorgensonM0v4
public import RequestProject.Jorgenson.ForwardJorgensonM0v2PairZero
public import RequestProject.Jorgenson.Degeneration.TowerFayFinalAssembly

/-!
# Milestone M0v5: Theorem 3.13 with the route-D tower supplying `S` and `F`

`jorgenson_theorem_3_13_M0v4` takes a supply `S` and its Fay data `F : FayBaseDataEv S`. Here both
are supplied by the synchronized route-D tower (`TowerFayFinalAssembly`):
`S = towerSupply3 hL`, `F = towerFayBaseDataEv3 hL`, whose only input is the radial coupling
residual `hL : LiftBilinearMarkedR` (implied by `LiftBilinearMarked`).

The low-genus input `LowGenusModelsOnTargets S F` is reduced for this supply
(`lowGenusModels_tower3`): its pair-0 base clauses are proved (`p1B₀` by
`pairZero_base₀_p1ModelOnTargets`, `tate21B₁` by `pairZero_base₁_genusOneModel'`, both by
definitional unfolding of the synchronized pair 0); the remaining clauses are the genus-1 fibres of
pair 0 (`hF₀`, θ-norm clause) and the genus-1 base of pair 1 (`h32`, the flat torus level).

* **`jorgenson_theorem_3_13_M0v5`**: from `hL`, `hF₀`, `h32`, `hD`, `Jo`, `T`, `hG`;
* `jorgenson_theorem_3_13_M0v5_of_liftBilinearMarked`: the same from `LiftBilinearMarked`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v5

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- **The low-genus input of the route-D supply**, from the two clauses not about pair 0's bases:
the genus-1 fibres of pair 0 (`hF₀`) and the genus-1 base of pair 1 (`h32`). The pair-0 base
clauses are proved. -/
def lowGenusModels_tower3 (hL : LiftBilinearMarkedR)
    (hF₀ : ∀ᶠ m in atTop, GenusOneModel (((towerSupply3 hL).geom 0).pair.fibre₀
      ((towerFayBaseDataEv3 hL).fay 0).N₀ ((towerFayBaseDataEv3 hL).fay 0).P₀
      ((towerFayBaseDataEv3 hL).fay 0).k₀ m))
    (h32 : GenusOneModel (((towerSupply3 hL).geom 1).pair.base₀
      ((towerFayBaseDataEv3 hL).fay 1).N₀ ((towerFayBaseDataEv3 hL).fay 1).P₀)) :
    LowGenusModelsOnTargets (towerSupply3 hL) (towerFayBaseDataEv3 hL) where
  tate21F₀ := hF₀
  tate21B₁ := pairZero_base₁_genusOneModel'
  tate32B₀ := h32
  p1B₀ := pairZero_base₀_p1ModelOnTargets _ _

/-- **Milestone M0v5: Theorem 3.13 for Jorgenson's J, with `S` and `F` supplied by the route-D
tower.** For every `GeometricSurface` `X` in `M0ClassV2`, `X.J = (1 − thetaGenus X) · a(0)`, from
the radial coupling residual `hL`, the two remaining low-genus clauses `hF₀`, `h32`, and the cited
inputs `hD` (Deligne), `Jo` (C3), `T` (C5), `hG` (matched gate) for this supply. -/
theorem jorgenson_theorem_3_13_M0v5 (hL : LiftBilinearMarkedR)
    (hF₀ : ∀ᶠ m in atTop, GenusOneModel (((towerSupply3 hL).geom 0).pair.fibre₀
      ((towerFayBaseDataEv3 hL).fay 0).N₀ ((towerFayBaseDataEv3 hL).fay 0).P₀
      ((towerFayBaseDataEv3 hL).fay 0).k₀ m))
    (h32 : GenusOneModel (((towerSupply3 hL).geom 1).pair.base₀
      ((towerFayBaseDataEv3 hL).fay 1).N₀ ((towerFayBaseDataEv3 hL).fay 1).P₀))
    (hD : CitedDeligne) (Jo : CitedJoLuOnPairs (towerSupply3 hL))
    (T : CitedThetaEvV3 (towerSupply3 hL) (towerFayBaseDataEv3 hL))
    (hG : GluingGateMatched (towerSupply3 hL)) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v4 (towerSupply3 hL) (towerFayBaseDataEv3 hL)
    (lowGenusModels_tower3 hL hF₀ h32) hD Jo T hG X hX

/-- **M0v5 from `LiftBilinearMarked`** (the unrestricted coupling residual). -/
theorem jorgenson_theorem_3_13_M0v5_of_liftBilinearMarked (hB : LiftBilinearMarked)
    (hF₀ : ∀ᶠ m in atTop, GenusOneModel
      (((towerSupply3 (liftBilinearMarkedR_of hB)).geom 0).pair.fibre₀
      ((towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)).fay 0).N₀
      ((towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)).fay 0).P₀
      ((towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)).fay 0).k₀ m))
    (h32 : GenusOneModel (((towerSupply3 (liftBilinearMarkedR_of hB)).geom 1).pair.base₀
      ((towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)).fay 1).N₀
      ((towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)).fay 1).P₀))
    (hD : CitedDeligne) (Jo : CitedJoLuOnPairs (towerSupply3 (liftBilinearMarkedR_of hB)))
    (T : CitedThetaEvV3 (towerSupply3 (liftBilinearMarkedR_of hB))
      (towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)))
    (hG : GluingGateMatched (towerSupply3 (liftBilinearMarkedR_of hB))) (X : GeometricSurface)
    (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v5 (liftBilinearMarkedR_of hB) hF₀ h32 hD Jo T hG X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v5
