module

public import RequestProject.PNCohomology.P1Agreement
public import RequestProject.Projective.CanonicalGeometryComparison
public import RequestProject.Projective.P1BaseHom

/-!
# The canonical N = 1 comparison preserves the actual base action

The F2 comparison with the established projective-line sheaf is R-linear for the
base map of the canonical structure morphism. Its underlying additive equivalence
is exactly `pn1_sheafH_addEquiv`; no unrelated vector-space identification is chosen.
This statement does not assert equality of the separate Laurent-coordinate bases
or their orientation/sign conventions.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Projective ArithCoh.Curves
  ArithCoh.P1Geom ArithCoh.SheafCoh

variable {R : Type} [CommRing R]

/-- The N = 1 base action is the established projective-line base action. -/
lemma pn1_base_eq_p1Base : pnBase R 1 = p1Base R := by
  change baseHom (structureMap R 1) = p1Base R
  rw [structureMap_one_eq_p1]
  exact baseHom_p1Struct R

/-- The canonical sheaf comparison intertwines the actual base-ring endomorphisms. -/
lemma pn1_comparison_baseAct (n : ℤ) (r : R) :
    baseAct (pnBase R 1) (PNTwist R 1 n) r ≫
        (SheafOfModules.toSheaf _).map (PNTwist_p1_iso R n).hom =
      (SheafOfModules.toSheaf _).map (PNTwist_p1_iso R n).hom ≫ scalAb R n r := by
  rw [← baseAct_p1Base R n r, ← pn1_base_eq_p1Base]
  apply Sheaf.hom_ext
  ext W s
  exact Scheme.Modules.Hom.app_smul (PNTwist_p1_iso R n).hom
    (baseSec (pnBase R 1) W.unop r) s

/-- The existing additive N = 1 cohomology comparison, with its proved R-linearity. -/
def pn1_sheafH_linearEquiv (n : ℤ) (q : ℕ) :
    HR (pnBase R 1) (PNTwist R 1 n) q ≃ₗ[R] (twistAb R n).H' q ⊤ where
  toAddEquiv := pn1_sheafH_addEquiv n q
  map_smul' r x := by
    change H'map ((SheafOfModules.toSheaf _).map (PNTwist_p1_iso R n).hom) q ⊤
        (H'map (baseAct (pnBase R 1) (PNTwist R 1 n) r) q ⊤ x) =
      H'map (scalAb R n r) q ⊤
        (H'map ((SheafOfModules.toSheaf _).map (PNTwist_p1_iso R n).hom) q ⊤ x)
    rw [← H'map_comp, ← H'map_comp, pn1_comparison_baseAct]

/-- Forgetting R-linearity recovers exactly the pre-existing F2 comparison. -/
lemma pn1_sheafH_linearEquiv_toAddEquiv (n : ℤ) (q : ℕ) :
    (pn1_sheafH_linearEquiv (R := R) n q).toAddEquiv = pn1_sheafH_addEquiv n q := rfl

/-- The comparison is the cohomology map of the canonical sheaf isomorphism. -/
lemma pn1_sheafH_linearEquiv_apply (n : ℤ) (q : ℕ)
    (x : HR (pnBase R 1) (PNTwist R 1 n) q) :
    pn1_sheafH_linearEquiv n q x =
      H'map ((SheafOfModules.toSheaf _).map (PNTwist_p1_iso R n).hom) q ⊤ x := rfl

end ArithCoh.PNCoh
