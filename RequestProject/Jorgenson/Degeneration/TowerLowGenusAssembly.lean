module

public import RequestProject.Jorgenson.Degeneration.TowerLowGenusModels
public import RequestProject.Jorgenson.Degeneration.TowerLowGenusTorusR

/-!
# The low-genus input of the route-D tower, proved

* **`h32` of M0v5 is not satisfiable as stated** (`not_flatTorusModel_towerPairOne_base₀`): the
  genus-1 base of pair 1 of `towerSupply3 hL` is the flat torus on the *extended* atlas
  `torusAtlasR (towerB 1) _ 1` (8 charts), while `FlatTorusModel` fixes the atlas `torusBaseAtlas`
  (6 charts), so the record equality in `FlatTorusModel` fails. (The other disjunct,
  `TateModelOnTargets`, would need the carrier `FlatTorus` to *be* the type `Fiber tateBase τ`.)
  It *is* a `TorusRModel` (`towerPairOne_base₀_torusRModel`), for which J = 0 is proved
  (`TorusRModel.J_eq_zero`).
* `GenusOneModelR X := GenusOneModel X ∨ TorusRModel X`, the class `tateClassR` with C1′
  (`c1'_tateClassR`), `LowGenusModelsR S F` (`tate32B₀` a `GenusOneModelR`), the `PairSupply`
  `pairSupplyEvR`, and the core `m0v2_coreR` (as `m0v2_core`, with `tateClassR`).
* **`lowGenusModelsR_tower3 hL`**: every clause for `towerSupply3 hL`, proved (`hF₀` by
  `towerSupply3_hF₀`, `h32` by `towerPairOne_base₀_torusRModel`, the pair-0 bases as in M0v5).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerLowGenus

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFayFinal
open ArithCoh.Jorgenson.ForwardElliptic (originalEllipticTau)

/-! ### The genus-1 base of pair 1 -/

variable (hL : LiftBilinearMarkedR)

/-- **The genus-1 base of pair 1 of the route-D tower is a `TorusRModel`**: the flat torus of
height `3` on `torusAtlasR 3 _ 1`, spin character `(true, true)` (kind `.diagonal`), period
matrix `(3i)` (`towerTorusMarkingQ_periodMatrix`) and zero characteristic. -/
theorem towerPairOne_base₀_torusRModel :
    TorusRModel (((towerSupply3 hL).geom 1).pair.base₀
      ((towerFayBaseDataEv3 hL).fay 1).N₀ ((towerFayBaseDataEv3 hL).fay 1).P₀) := by
  refine ⟨towerB 1, towerB_pos 1, 1, .diagonal, true, true, _, Unit, inferInstance,
    inferInstance, ((towerFayBaseDataEv3 hL).fay 1).P₀.oldPeriodMatrix, 0, 0, rfl, rfl, rfl, ?_⟩
  have hΩ : ((towerFayBaseDataEv3 hL).fay 1).P₀.oldPeriodMatrix = Ωt (towerB 1) :=
    ((towerFayBaseDataEv3 hL).fay 1).hΩ₀.trans
      (towerTorusMarkingQ_periodMatrix (towerB 1) (towerB_pos 1) 1)
  rw [hΩ]
  have h1 : (Ωt (towerB 1) : Matrix Unit Unit ℂ) =
      fun _ _ : Unit => originalEllipticTau 0 (towerB 1) := by
    funext i j
    simp [Ωt, originalEllipticTau]
  rw [h1]
  rfl

/-- **`h32` of M0v5 cannot be discharged through `FlatTorusModel`**: the atlas of the genus-1 base
of pair 1 has `8` charts (`torusAtlasR _ _ 1`), the atlas of every `torusSurfaceWith` has `6`
(`torusBaseAtlas`). -/
theorem not_flatTorusModel_towerPairOne_base₀ :
    ¬ FlatTorusModel (((towerSupply3 hL).geom 1).pair.base₀
      ((towerFayBaseDataEv3 hL).fay 1).N₀ ((towerFayBaseDataEv3 hL).fay 1).P₀) := by
  rintro ⟨b, hb, c, ε, δ, M, κ, _, _, Ω, α, β, -, -, hX, -⟩
  have h := congrArg (fun X : GeometricSurface => @Fintype.card X.atlas.ι X.atlas.fintype) hX
  change @Fintype.card (IdxR 1) inferInstance = @Fintype.card Idx inferInstance at h
  simp [Fintype.card_sum, Fintype.card_prod] at h

/-! ### The widened genus-1 class -/

/-- Genus-one models, widened by the flat tori on the extended atlases. -/
def GenusOneModelR (X : GeometricSurface) : Prop := GenusOneModel X ∨ TorusRModel X

theorem GenusOneModelR.J_eq_zero {X : GeometricSurface} (h : GenusOneModelR X)
    (h0 : (spinCocycle X.spin).h0 = 0) : X.J = 0 := by
  rcases h with h | h
  · exact h.J_eq_zero h0
  · exact h.J_eq_zero h0

/-- The widened genus-1 class used for C1′. -/
def tateClassR (X : AdmSurf) : Prop := thetaGenus X.1 = 1 ∧ GenusOneModelR X.1

/-- **C1′ on `tateClassR`, proved.** -/
theorem c1'_tateClassR : GenusLawCurves.C1' admGenus admJ tateClassR :=
  fun X hX => ⟨hX.1, hX.2.J_eq_zero X.2.2.1⟩

/-- **The low-genus input with the widened genus-1 class** (only `tate32B₀` is widened). -/
structure LowGenusModelsR (S : SupplyOfPairs) (F : FayBaseDataEv S) where
  tate21F₀ : ∀ᶠ m in atTop, GenusOneModel
    ((S.geom 0).pair.fibre₀ (F.fay 0).N₀ (F.fay 0).P₀ (F.fay 0).k₀ m)
  tate21B₁ : GenusOneModel ((S.geom 0).pair.base₁ (F.fay 0).N₁ (F.fay 0).P₁)
  tate32B₀ : GenusOneModelR ((S.geom 1).pair.base₀ (F.fay 1).N₀ (F.fay 1).P₀)
  p1B₀ : P1ModelOnTargets ((S.geom 0).pair.base₀ (F.fay 0).N₀ (F.fay 0).P₀)

/-- The old low-genus input gives the widened one. -/
def LowGenusModelsOnTargets.toR {S : SupplyOfPairs} {F : FayBaseDataEv S}
    (L : LowGenusModelsOnTargets S F) : LowGenusModelsR S F where
  tate21F₀ := L.tate21F₀
  tate21B₁ := L.tate21B₁
  tate32B₀ := Or.inl L.tate32B₀
  p1B₀ := L.p1B₀

section Assembly

variable (S : SupplyOfPairs) (F : FayBaseDataEv S) (T : CitedThetaEv S F)
  (Jo : CitedJoLuOnPairs S)

/-- **The `PairSupply` with the widened genus-1 class.** -/
def pairSupplyEvR (L : LowGenusModelsR S F) (hC4 : ∀ n, (S.geom n).pair.C4) :
    GenusLawCurves.PairSupply admGenus admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) tateClassR where
  pair := supplyPairEv S F T Jo hC4
  pair21_B₀ := P1ModelOnTargets.J_eq_of_admissible L.p1B₀ (supplyPairEv S F T Jo hC4 0).B₀.2
  pair21_B₁ := ⟨by
      have h := (supplyPairEv S F T Jo hC4 0).genus_B₁
      simp only [admGenus] at h
      omega, Or.inl L.tate21B₁⟩
  pair21_F₀ := by
    have h1 := supplyPairEv_F₀ S F T Jo hC4 0
    have h2 := (supplyPairEv S F T Jo hC4 0).genus_F₀
    have h3 := L.tate21F₀
    refine (h1.and (h2.and h3)).mono fun m hm => ⟨hm.2.1, ?_⟩
    rw [hm.1]
    exact Or.inl hm.2.2
  pair32_B₀ := ⟨by
      have h := (supplyPairEv S F T Jo hC4 1).genus_B₀
      simp only [admGenus] at h
      omega, L.tate32B₀⟩

include T Jo in
/-- **Core of M0v2 with the widened genus-1 class**, with C4 on every pair. -/
theorem m0v2_coreR (L : LowGenusModelsR S F) (hD : CitedDeligne)
    (hC4 : ∀ n, (S.geom n).pair.C4) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 := by
  have hP1 : admGenus (p1Adm T.mP1 T.hmP1 T.p1_h0) = 0 := thetaGenus_p1Surface T.mP1 T.hmP1
  have key := GenusLawCurves.theorem_3_13_curves hP1 (c1_adm hD) (c2_adm hD) c1'_tateClassR
    (pairSupplyEvR S F T Jo L hC4)
  have hJP1 : admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) = a0 := p1Surface_J_eq_a0
  rcases hX with ⟨hA, hX⟩ | rfl
  · refine (key ⟨X, hA⟩ ?_).trans (by rw [hJP1])
    rcases hX with h | ⟨h1, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, Or.inl h⟩)
  · exact (key (p1Adm T.mP1 T.hmP1 T.p1_h0) (Or.inr (Or.inr rfl))).trans (by rw [hJP1]; rfl)

end Assembly

/-- **Theorem 3.13 (M0v4 form) with the widened low-genus input**: C5 as `CitedThetaEvV3`, the
matched gate for C4. -/
theorem jorgenson_theorem_3_13_M0v4R (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsR S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEvV3 S F) (hG : GluingGateMatched S) (X : GeometricSurface)
    (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0v2_coreR S F T.toCitedThetaEv Jo L hD (c4_of_gateMatchedEv S F T.toCitedThetaEv hG) X hX

/-! ### The route-D tower -/

/-- **Every low-genus clause of the route-D supply, proved**, for every `hL`. -/
def lowGenusModelsR_tower3 : LowGenusModelsR (towerSupply3 hL) (towerFayBaseDataEv3 hL) where
  tate21F₀ := towerSupply3_hF₀ hL
  tate21B₁ := pairZero_base₁_genusOneModel'
  tate32B₀ := Or.inr (towerPairOne_base₀_torusRModel hL)
  p1B₀ := pairZero_base₀_p1ModelOnTargets _ _

end ArithCoh.Jorgenson.Degeneration.TowerLowGenus
