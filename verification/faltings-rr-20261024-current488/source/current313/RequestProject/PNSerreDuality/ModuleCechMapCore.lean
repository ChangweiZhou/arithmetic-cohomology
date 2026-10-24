module

public import FaltingsRRSheafCechComplexCompatibility
public import RequestProject.PNCohomology.StandardCechCoverCore
public import RequestProject.PNCohomology.CohomologyIsoCore

/-! The six original general projective Čech-map declarations. Their actual
cochains, sheaf maps and differential compatibility are unchanged. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

abbrev actualModuleCochains (F : (space R N).Modules) (q : ℕ) :=
  concentratedCochains (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)) (q + 1)

/-- The actual sheaf map on the existing base-linear Čech term. -/
def moduleCechLinearMap {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ) :
    actualModuleCochains F q →ₗ[R] actualModuleCochains G q :=
  (baseCechSystemMap (baseAction (pnBase R N) F) (pnSys R N)
    (baseAction (pnBase R N) G) ((SheafOfModules.toSheaf _).map f)
    (toSheaf_map_baseAct_comm _ f)).concentrated (q + 1)

@[simp] lemma moduleCechLinearMap_apply {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ)
    (c : actualModuleCochains F q) (I : Finset (Fin (N + 1))) :
    (moduleCechLinearMap f q c).1 I = f.app (stdInter R N I) (c.1 I) := rfl

lemma moduleCechLinearMap_comp {F G H : (space R N).Modules} (f : F ⟶ G) (g : G ⟶ H)
    (q : ℕ) :
    (moduleCechLinearMap g q).comp (moduleCechLinearMap f q) = moduleCechLinearMap (f ≫ g) q := by
  ext c I
  rfl

@[simp] lemma moduleCechLinearMap_zero (F G : (space R N).Modules) (q : ℕ) :
    moduleCechLinearMap (0 : F ⟶ G) q = 0 := by
  ext c I
  rfl

lemma moduleCechLinearMap_d {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ)
    (c : actualModuleCochains F q) :
    moduleCechLinearMap f (q + 1)
        (concentratedDifferential (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N))
          (q + 1) c) =
      concentratedDifferential (baseCechSystem (baseAction (pnBase R N) G) (pnSys R N))
        (q + 1) (moduleCechLinearMap f q c) :=
  Subtype.ext ((baseCechSystemMap (baseAction (pnBase R N) F) (pnSys R N)
    (baseAction (pnBase R N) G) ((SheafOfModules.toSheaf _).map f)
    (toSheaf_map_baseAct_comm _ f)).comm_d c.1)

end ArithCoh.PNSerre
