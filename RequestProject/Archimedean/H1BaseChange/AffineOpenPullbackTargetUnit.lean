import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSourceUnit

/-! Target endpoint of the canonical comparison, using explicit unit normalization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
open AffineOpenPullbackStages

theorem affineOpenPullback_targetUnit {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec)
      ((affineOpenSectionsIso N U hU).inv s) = targetUnit f N U hU hV s := by
  have h0 := affinePullbackSectionsUnit_eq_unitTop (f.app U)
    (N.restrict hU.fromSpec) ((affineOpenSectionsIso N U hU).inv s)
  have h1 := congrArg
    (fun t : Γ(N.restrict hU.fromSpec, ⊤) =>
      unitTop (Spec.map (f.app U)) (N.restrict hU.fromSpec) ⊤ le_top t)
    (affineOpenSectionsIso_inv_unitTop N U hU s)
  exact h0.trans (h1.trans
    (targetUnit_eq_unitTop f N U hU hV (by rw [hU.fromSpec_preimage_self]) s).symm)

end ArithCoh.Archimedean.H1BaseChange
