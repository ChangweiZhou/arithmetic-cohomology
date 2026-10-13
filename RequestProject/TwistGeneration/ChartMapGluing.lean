module

public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.TwistGeneration.ChartMapCore

/-!
# Maps from canonical twists, constructed by actual sheaf gluing

A dual-compatible family of sections gives a morphism from a chart-cocycle
module. Specializing to the canonical negative projective twist gives the map
whose chart frames are sent to the specified coefficient sections.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}}

end ArithCoh.Geom

namespace ArithCoh.Projective
open ArithCoh.Geom
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules)
  (m : ℕ) (t : ∀ j, Γ(F, standardOpen R N j))
  (ht : ∀ j k, moduleRes F inf_le_left (t j) =
    coordinateRatio R N j k ^ m • moduleRes F inf_le_right (t k))

include ht

lemma twistCoefficient_dual_compatible (j k : Fin (N + 1)) :
    (coordinatePowerCocycle R N (-(m : ℤ))).transition j k •
      moduleRes F inf_le_left (t j) = moduleRes F inf_le_right (t k) := by
  rw [ht j k, ← mul_smul]
  have hu : (coordinatePowerCocycle R N (-(m : ℤ))).transition j k *
      coordinateRatio R N j k ^ m = 1 := by
    change (↑(coordinateRatioUnit R N j k ^ (-(m : ℤ))) :
      Γ(space R N, standardOpen R N j ⊓ standardOpen R N k)) *
      (coordinateRatioUnit R N j k : Γ(space R N,
        standardOpen R N j ⊓ standardOpen R N k)) ^ m = 1
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  rw [hu, one_smul]

/-- A compatible coefficient tuple constructs an actual map from the canonical
negative twist. Its overlap convention is `t_j = (X_k/X_j)^m t_k`. -/
def twistMapOfCompatible : PNTwist R N (-(m : ℤ)) ⟶ F :=
  chartMap (standardOpen R N) (coordinatePowerCocycle R N (-(m : ℤ))) F
    (standardOpen_covers R N) t (twistCoefficient_dual_compatible R N F m t ht)

/-- The constructed sheaf map sends the canonical chart frame to `t_j`. -/
@[simp] lemma twistMapOfCompatible_app_frame (j : Fin (N + 1)) :
    (twistMapOfCompatible R N F m t ht).app (standardOpen R N j)
      ((twistChartSections R N (-(m : ℤ)) j le_rfl).symm 1) = t j :=
  chartMap_app_frame (standardOpen R N) (coordinatePowerCocycle R N (-(m : ℤ))) F
    (standardOpen_covers R N) t (twistCoefficient_dual_compatible R N F m t ht) j

/-- The same map is coordinate multiplication on every subopen of a chart. -/
lemma twistMapOfCompatible_app_on_chart (j : Fin (N + 1))
    {W : (space R N).Opens} (hj : W ≤ standardOpen R N j)
    (s : Γ(PNTwist R N (-(m : ℤ)), W)) :
    (twistMapOfCompatible R N F m t ht).app W s =
      twistChartSections R N (-(m : ℤ)) j hj s • moduleRes F hj (t j) :=
  chartMap_app_on_chart (standardOpen R N) (coordinatePowerCocycle R N (-(m : ℤ))) F
    (standardOpen_covers R N) t (twistCoefficient_dual_compatible R N F m t ht) j hj s

end ArithCoh.Projective
