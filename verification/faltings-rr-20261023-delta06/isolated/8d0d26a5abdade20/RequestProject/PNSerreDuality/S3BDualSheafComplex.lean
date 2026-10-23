module

public import RequestProject.PNSerreDuality.S3BAffineDualRow
public import RequestProject.TwistGeneration.ChartMapGluing

/-!
# The actual all-column S3B dual sheaf complex

The local transpose was defined from the original sheaf entries and canonical
twist multiplication. Its chart independence and restriction compatibility now
glue it to a genuine morphism of sheaves. The square-zero relation is checked
on charts through the prescribed Hom row. Every natural-number column is kept.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNCoh ArithCoh.PN
  ArithCoh.Geom

namespace ArithCoh.PNSerre

/- The abstract gluing boundary keeps the substantial twist/resolution terms
out of the sheaf-gluing kernel conversions. -/
structure DualChartSectionMap {X : Scheme.{0}} {I : Type} (U : I → X.Opens)
    (M P : X.Modules) where
  app : ∀ (W : X.Opens) (i : I), W ≤ U i →
    Γ(M, W) →ₗ[Γ(X, W)] Γ(P, W)
  chart_independent : ∀ (W : X.Opens) (i j : I) (hi : W ≤ U i) (hj : W ≤ U j),
    app W i hi = app W j hj
  res : ∀ (W W' : X.Opens) (i : I) (hi : W ≤ U i) (h : W' ≤ W)
    (s : Γ(M, W)),
    moduleRes P h (app W i hi s) =
      app W' i (h.trans hi) (moduleRes M h s)

namespace DualChartSectionMap

variable {X : Scheme.{0}} {I : Type} {U : I → X.Opens} {M P : X.Modules}
  (f : DualChartSectionMap U M P) (hU : (⨆ i, U i) = ⊤)

include hU

theorem existsUnique_section (W : X.Opens) (s : Γ(M, W)) :
    ∃! z : Γ(P, W), ∀ i, moduleRes P inf_le_left z =
      f.app (W ⊓ U i) i inf_le_right (moduleRes M inf_le_left s) := by
  have hcover : W ≤ ⨆ i : I, W ⊓ U i :=
    chartMap_cover (X := X) (ι := I) U hU W
  refine TopCat.Sheaf.existsUnique_gluing' (C := AddCommGrpCat.{0}) (X := X) ⟨P.presheaf, P.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    hcover
    (fun i => f.app (W ⊓ U i) i inf_le_right (moduleRes M inf_le_left s)) ?_
  intro i j
  change moduleRes P inf_le_left
      (f.app (W ⊓ U i) i inf_le_right (moduleRes M inf_le_left s)) =
    moduleRes P inf_le_right
      (f.app (W ⊓ U j) j inf_le_right (moduleRes M inf_le_left s))
  rw [f.res, f.res]
  simp only [moduleRes_comp]
  let K : X.Opens := (W ⊓ U i) ⊓ (W ⊓ U j)
  exact congrArg
    (fun g : Γ(M, K) →ₗ[Γ(X, K)] Γ(P, K) =>
      g (moduleRes M (show K ≤ W from inf_le_left.trans inf_le_left) s))
    (f.chart_independent K i j
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

def sectionMap (W : X.Opens) (s : Γ(M, W)) : Γ(P, W) :=
  (f.existsUnique_section hU W s).exists.choose

theorem sectionMap_restrict (W : X.Opens) (s : Γ(M, W)) (i : I) :
    moduleRes P inf_le_left (f.sectionMap hU W s) =
      f.app (W ⊓ U i) i inf_le_right (moduleRes M inf_le_left s) :=
  (f.existsUnique_section hU W s).exists.choose_spec i

theorem sectionMap_add (W : X.Opens) (s t : Γ(M, W)) :
    f.sectionMap hU W (s + t) = f.sectionMap hU W s + f.sectionMap hU W t := by
  have hcover : W ≤ ⨆ i : I, W ⊓ U i :=
    chartMap_cover (X := X) (ι := I) U hU W
  refine TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{0}) (X := X) ⟨P.presheaf, P.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    hcover _ _ (fun i => ?_)
  change moduleRes P inf_le_left _ = moduleRes P inf_le_left _
  rw [map_add, f.sectionMap_restrict, f.sectionMap_restrict,
    f.sectionMap_restrict, map_add, map_add]

theorem sectionMap_smul (W : X.Opens) (r : Γ(X, W)) (s : Γ(M, W)) :
    f.sectionMap hU W (r • s) = r • f.sectionMap hU W s := by
  have hcover : W ≤ ⨆ i : I, W ⊓ U i :=
    chartMap_cover (X := X) (ι := I) U hU W
  refine TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{0}) (X := X) ⟨P.presheaf, P.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    hcover _ _ (fun i => ?_)
  change moduleRes P inf_le_left _ = moduleRes P inf_le_left _
  rw [moduleRes_smul, f.sectionMap_restrict, f.sectionMap_restrict,
    moduleRes_smul, map_smul]

theorem sectionMap_res {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M, W)) :
    f.sectionMap hU W' (moduleRes M h s) = moduleRes P h (f.sectionMap hU W s) := by
  have hcover : W' ≤ ⨆ i : I, W' ⊓ U i :=
    chartMap_cover (X := X) (ι := I) U hU W'
  refine TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{0}) (X := X) ⟨P.presheaf, P.isSheaf⟩
    (fun i => W' ⊓ U i) W' (fun i => homOfLE inf_le_left)
    hcover _ _ (fun i => ?_)
  have hh := congrArg (moduleRes P (inf_le_inf_right (U i) h))
    (f.sectionMap_restrict hU W s i)
  change moduleRes P inf_le_left _ = moduleRes P inf_le_left _
  rw [f.sectionMap_restrict]
  simp only [moduleRes_comp, f.res] at hh ⊢
  exact hh.symm

def sheafMap : M ⟶ P :=
  ⟨{ app := fun W => ModuleCat.ofHom
       { toFun := f.sectionMap hU W.unop
         map_add' := f.sectionMap_add hU W.unop
         map_smul' := f.sectionMap_smul hU W.unop }
     naturality := fun {W W'} g => by
       ext s
       exact f.sectionMap_res hU g.unop.le s }⟩

theorem sheafMap_app (W : X.Opens) (i : I) (hi : W ≤ U i) (s : Γ(M, W)) :
    (f.sheafMap hU).app W s = f.app W i hi s := by
  have hh := congrArg (moduleRes P (le_inf le_rfl hi))
    (f.sectionMap_restrict hU W s i)
  simpa only [moduleRes_comp, moduleRes_refl, f.res] using hh

end DualChartSectionMap

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The literal local transpose supplies a chart-compatible family of section maps. -/
def s3bDualChartSectionMap (m : ℕ) :
    DualChartSectionMap (stdOpen R N)
      (s3bAffineDualTerm R N F m) (s3bAffineDualTerm R N F (m + 1)) where
  app V a ha := s3bAffineDualDifferential R N F V a ha m
  chart_independent V a a' ha ha' :=
    twistSumSectionTranspose_chart_independent (s3bTwistDifferential R N F m)
      (-((N : ℤ) + 1)) a a' ha ha'
  res V V' a ha h y :=
    twistSumSectionTranspose_res (s3bTwistDifferential R N F m)
      (-((N : ℤ) + 1)) a ha h y

/-- The genuine global dual sheaf differential, glued from the actual transpose. -/
def s3bDualSheafDifferential (m : ℕ) :
    s3bAffineDualTerm R N F m ⟶ s3bAffineDualTerm R N F (m + 1) :=
  (s3bDualChartSectionMap R N F m).sheafMap (standardOpen_covers R N)

/-- On every subopen of every standard chart, the global morphism is precisely
the independently defined section transpose of the original differential. -/
theorem s3bDualSheafDifferential_app (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N F m, V)) :
    (s3bDualSheafDifferential R N F m).app V y =
      s3bAffineDualDifferential R N F V a ha m y :=
  (s3bDualChartSectionMap R N F m).sheafMap_app (standardOpen_covers R N) V a ha y

/-- The linear section map, without evaluating at a particular section. -/
theorem s3bDualSheafDifferential_app_linear (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    ((s3bDualSheafDifferential R N F m).val.app (op V)).hom =
      s3bAffineDualDifferential R N F V a ha m := by
  apply LinearMap.ext
  exact s3bDualSheafDifferential_app R N F V a ha m

/-- Local square zero follows from the actual Hom row, through its prescribed
complementary-twist pairing equivalence. -/
theorem s3bAffineDualDifferential_squared (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N F m, V)) :
    s3bAffineDualDifferential R N F V a ha (m + 1)
      (s3bAffineDualDifferential R N F V a ha m y) = 0 := by
  apply (s3bAffineHomRowTermEquiv R N F V a ha (m + 1 + 1)).injective
  rw [map_zero, ← s3bAffineHomRowTermEquiv_d, ← s3bAffineHomRowTermEquiv_d]
  exact congrArg (fun g => g (s3bAffineHomRowTermEquiv R N F V a ha m y))
    ((s3bAffineHomRow R N F V).d_comp_d m (m + 1) (m + 1 + 1))

/-- Consecutive genuine sheaf differentials compose to zero. -/
theorem s3bDualSheafDifferential_comp (m : ℕ) :
    s3bDualSheafDifferential R N F m ≫
      s3bDualSheafDifferential R N F (m + 1) = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let V := W.unop
  change (s3bDualSheafDifferential R N F (m + 1)).app V
    ((s3bDualSheafDifferential R N F m).app V s) = 0
  refine TopCat.Sheaf.eq_of_locally_eq'
    ⟨(s3bAffineDualTerm R N F (m + 1 + 1)).presheaf,
      (s3bAffineDualTerm R N F (m + 1 + 1)).isSheaf⟩
    (fun a => V ⊓ stdOpen R N a) V (fun a => homOfLE inf_le_left)
    (chartMap_cover (stdOpen R N) (standardOpen_covers R N) V) _ _ (fun a => ?_)
  change moduleRes (s3bAffineDualTerm R N F (m + 1 + 1)) inf_le_left
    ((s3bDualSheafDifferential R N F (m + 1)).app V
      ((s3bDualSheafDifferential R N F m).app V s)) =
    moduleRes (s3bAffineDualTerm R N F (m + 1 + 1)) inf_le_left 0
  rw [← modules_app_res, ← modules_app_res, map_zero,
    s3bDualSheafDifferential_app R N F _ a inf_le_right,
    s3bDualSheafDifferential_app R N F _ a inf_le_right]
  exact s3bAffineDualDifferential_squared R N F _ a inf_le_right m _

/-- The actual all-column omega-dual cochain complex of module sheaves. -/
def s3bDualSheafComplex : CochainComplex (space R N).Modules ℕ :=
  CochainComplex.of (s3bAffineDualTerm R N F)
    (s3bDualSheafDifferential R N F) (s3bDualSheafDifferential_comp R N F)

@[simp] theorem s3bDualSheafComplex_X (m : ℕ) :
    (s3bDualSheafComplex R N F).X m = s3bAffineDualTerm R N F m := rfl

@[simp] theorem s3bDualSheafComplex_d (m : ℕ) :
    (s3bDualSheafComplex R N F).d m (m + 1) =
      s3bDualSheafDifferential R N F m :=
  CochainComplex.of_d _ _ _ m

/-- The complex retains the exact local transpose in every degree. -/
theorem s3bDualSheafComplex_d_app (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N F m, V)) :
    ((s3bDualSheafComplex R N F).d m (m + 1)).app V y =
      s3bAffineDualDifferential R N F V a ha m y := by
  rw [s3bDualSheafComplex_d]
  exact s3bDualSheafDifferential_app R N F V a ha m y

end ArithCoh.PNSerre
