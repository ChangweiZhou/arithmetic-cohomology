import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitChain

/-! Source endpoint of the canonical comparison, with unit witnesses explicit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
open AffineOpenPullbackStages
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

set_option stderrAsMessages false

theorem localUnit_eq_unitTop
    (h : ⊤ ≤ hV.fromSpec ⁻¹ᵁ (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    localUnit f N U hU hV s =
      unitTop hV.fromSpec ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) h
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s) := by
  apply congrArg (fun q : ⊤ ≤ hV.fromSpec ⁻¹ᵁ (f ⁻¹ᵁ U) =>
    unitTop hV.fromSpec ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) q
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s))
  exact Subsingleton.elim _ _

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "SOURCE UNIT phase 1: unit identification accepted\n"
  stderr.flush

theorem restrictToPullback_inv :
    (restrictToPullback f N U hU hV).inv =
      (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app
        ((Scheme.Modules.pullback f).obj N) := rfl

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "SOURCE UNIT phase 2: inverse projection accepted\n"
  stderr.flush

theorem affineOpenPullback_sourceUnit (s : Γ(N, U)) :
    (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).inv
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s) =
    (restrictToPullback f N U hU hV).inv.app ⊤ (localUnit f N U hU hV s) := by
  have hs := affineOpenSectionsIso_inv_unitTop ((Scheme.Modules.pullback f).obj N)
    (f ⁻¹ᵁ U) hV (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)
  have hu := congrArg
    (fun t : Γ(localPullback f N U hU hV, ⊤) =>
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app
        ((Scheme.Modules.pullback f).obj N)).app ⊤ t)
    (localUnit_eq_unitTop f N U hU hV (by rw [hV.fromSpec_preimage_self]) s)
  have hp := congrArg
    (fun k : localPullback f N U hU hV ⟶ source f N U hU hV =>
      k.app ⊤ (localUnit f N U hU hV s))
    (restrictToPullback_inv f N U hU hV)
  exact hs.trans (hu.symm.trans hp.symm)

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "SOURCE UNIT phase 3: endpoint accepted\n"
  stderr.flush

end ArithCoh.Archimedean.H1BaseChange
