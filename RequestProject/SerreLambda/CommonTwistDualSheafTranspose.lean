module

public import RequestProject.PNSerreDuality.S3BDualSheafComplex

/-! Genuine omega-complementary transposes of finite-twist sheaf maps,
glued by the existing chart-section construction. Only these concrete
finite sums are used; no internal-Hom or general resolution theory is added. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNCoh ArithCoh.PN
  ArithCoh.Geom ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R] {N : ℕ}

/-- Equality on actual standard-chart subopens detects equality of sheaf maps. -/
theorem commonTwistDualSheaf_hom_ext {M P : (space R N).Modules} (g h : M ⟶ P)
    (heq : ∀ (V : (space R N).Opens) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
      (s : Γ(M, V)), g.app V s = h.app V s) : g = h := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let V := W.unop
  change g.app V s = h.app V s
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨P.presheaf, P.isSheaf⟩
    (fun a => V ⊓ stdOpen R N a) V (fun a => homOfLE inf_le_left)
    (chartMap_cover (stdOpen R N) (standardOpen_covers R N) V) _ _ (fun a => ?_)
  change moduleRes P inf_le_left (g.app V s) = moduleRes P inf_le_left (h.app V s)
  rw [← modules_app_res, ← modules_app_res]
  exact heq _ a inf_le_right _

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {n : A → ℤ} {n' : B → ℤ}

/-- The original local multiplication transpose as a genuine chart-compatible family. -/
def commonTwistDualSheafChartMap (g : twistSum R N n ⟶ twistSum R N n') (k : ℤ) :
    DualChartSectionMap (stdOpen R N)
      (twistSum R N (fun b => k - n' b)) (twistSum R N (fun a => k - n a)) where
  app V a ha := twistSumSectionTranspose g k a ha
  chart_independent V a a' ha ha' := twistSumSectionTranspose_chart_independent g k a a' ha ha'
  res V V' a ha h y := twistSumSectionTranspose_res g k a ha h y

/-- The actual complementary-twist sheaf transpose of a finite-twist map. -/
def commonTwistDualSheafTranspose (g : twistSum R N n ⟶ twistSum R N n') (k : ℤ) :
    twistSum R N (fun b => k - n' b) ⟶ twistSum R N (fun a => k - n a) :=
  (commonTwistDualSheafChartMap g k).sheafMap (standardOpen_covers R N)

/-- Its section map is exactly the prescribed multiplication transpose. -/
theorem commonTwistDualSheafTranspose_app (g : twistSum R N n ⟶ twistSum R N n') (k : ℤ)
    (V : (space R N).Opens) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b => k - n' b), V)) :
    (commonTwistDualSheafTranspose g k).app V y = twistSumSectionTranspose g k a ha y :=
  (commonTwistDualSheafChartMap g k).sheafMap_app (standardOpen_covers R N) V a ha y

/-- The genuine transpose of zero is zero, checked by the existing perfect
complementary-twist section pairing. -/
theorem commonTwistDualSheafTranspose_zero (k : ℤ) :
    commonTwistDualSheafTranspose (0 : twistSum R N n ⟶ twistSum R N n') k = 0 := by
  apply commonTwistDualSheaf_hom_ext
  intro V a ha y
  rw [commonTwistDualSheafTranspose_app]
  change twistSumSectionTranspose (0 : twistSum R N n ⟶ twistSum R N n') k a ha y = 0
  apply (twistSumSectionHomEquiv n k a ha).injective
  rw [twistSumSectionHomEquiv_transpose, map_zero]
  apply LinearMap.ext
  intro x
  change (twistSumSectionHomEquiv n' k a ha y) 0 = 0
  exact map_zero _

/-- The genuine sheaf transpose reverses composition, with no scalar sign. -/
theorem commonTwistDualSheafTranspose_comp
    {C : Type} [Fintype C] [DecidableEq C] {n'' : C → ℤ}
    (g : twistSum R N n ⟶ twistSum R N n')
    (h : twistSum R N n' ⟶ twistSum R N n'') (k : ℤ) :
    commonTwistDualSheafTranspose (g ≫ h) k =
      commonTwistDualSheafTranspose h k ≫ commonTwistDualSheafTranspose g k := by
  apply commonTwistDualSheaf_hom_ext
  intro V a ha y
  change (commonTwistDualSheafTranspose (g ≫ h) k).app V y =
    (commonTwistDualSheafTranspose g k).app V ((commonTwistDualSheafTranspose h k).app V y)
  rw [commonTwistDualSheafTranspose_app (g ≫ h) k V a ha y,
    commonTwistDualSheafTranspose_app g k V a ha
      ((commonTwistDualSheafTranspose h k).app V y),
    commonTwistDualSheafTranspose_app h k V a ha y]
  apply (twistSumSectionHomEquiv n k a ha).injective
  rw [twistSumSectionHomEquiv_transpose (g ≫ h) k a ha y,
    twistSumSectionHomEquiv_transpose g k a ha (twistSumSectionTranspose h k a ha y),
    twistSumSectionHomEquiv_transpose h k a ha y]
  rfl

/-- The accepted original S3B dual differential is this same genuine transpose. -/
theorem commonTwistDualSheafTranspose_s3bDifferential
    [IsNoetherianRing R] (F : (space R N).Modules) [F.IsFinitePresentation] (m : ℕ) :
    commonTwistDualSheafTranspose (s3bTwistDifferential R N F m) (-((N : ℤ) + 1)) =
      s3bDualSheafDifferential R N F m := by
  apply commonTwistDualSheaf_hom_ext
  intro V a ha y
  calc
    (commonTwistDualSheafTranspose (s3bTwistDifferential R N F m)
      (-((N : ℤ) + 1))).app V y =
        twistSumSectionTranspose (s3bTwistDifferential R N F m)
          (-((N : ℤ) + 1)) a ha y :=
      commonTwistDualSheafTranspose_app (s3bTwistDifferential R N F m)
        (-((N : ℤ) + 1)) V a ha y
    _ = (s3bDualSheafDifferential R N F m).app V y :=
      (s3bDualSheafDifferential_app R N F V a ha m y).symm

end ArithCoh.SerreLambda
