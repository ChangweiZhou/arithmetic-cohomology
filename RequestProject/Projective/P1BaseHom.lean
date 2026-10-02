module

public import RequestProject.Projective.P1Structure
public import RequestProject.BaseLinear.P1Regression

/-!
# Round 4E: the base ring map of `p1Struct` is the Round-4D map `p1Base`

`baseHom_p1Struct : baseHom (p1Struct R) = p1Base R`.  So the general Round-4D base action
attached to the actual structure morphism `ℙ¹_R → Spec R` (Mathlib's `Proj.toSpecZero`) is the
action used in the Round-4D `ℙ¹` regression (which was built by gluing chart constants).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial HomogeneousLocalization
  ArithCoh.P1Geom ArithCoh.SheafCoh ArithCoh.Geom

namespace ArithCoh.Curves

variable (R : Type u) [CommRing R]

lemma res_baseHom_p1Struct (i : Fin 2) (r : R) :
    resO (le_top : Proj.basicOpen (P1Grading R) (Xc i) ≤ ⊤) (baseHom (p1Struct R) r) =
      (Proj.awayToSection (P1Grading R) (Xc i)).hom (cst (Xc i) r) := by
  have h := congrArg (fun g => (Scheme.Hom.appTop g ≫
      (Proj.basicOpen (P1Grading R) (Xc i)).topIso.hom).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) (basicOpen_ι_p1Struct R i)
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
  rw [show (Proj.basicOpenToSpec (P1Grading R) (Xc i)).appTop =
    (Proj.basicOpenToSpec (P1Grading R) (Xc i)).app ⊤ from rfl,
    Proj.basicOpenToSpec_app_top] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    CommRingCat.hom_comp, RingHom.comp_apply] at h
  have e : (Scheme.ΓSpecIso (CommRingCat.of (Away (P1Grading R) (Xc i)))).hom.hom
      ((Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = cst (Xc i) r := by
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  rw [e] at h
  rw [← h]
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma scalChart₀_eq (r : R) :
    scalChart₀ R r = (Proj.awayToSection (P1Grading R) (Xc 0)).hom (cst (Xc 0) r) := by
  rw [scalChart₀, secEquiv₀, RingEquiv.symm_trans_apply, secAway_symm_apply]
  congr 1
  apply (chartEquiv (R := R) 0 1 zero_ne_one_fin2).injective
  simp

lemma scalChart₁_eq (r : R) :
    scalChart₁ R r = (Proj.awayToSection (P1Grading R) (Xc 1)).hom (cst (Xc 1) r) := by
  rw [scalChart₁, secEquiv₁, RingEquiv.symm_trans_apply, secAway_symm_apply]
  congr 1
  apply (chartEquiv (R := R) 1 0 one_ne_zero_fin2).injective
  simp

/-- **The base map of the actual structure morphism is `p1Base`.** -/
theorem baseHom_p1Struct : baseHom (p1Struct R) = p1Base R := by
  refine RingHom.ext fun r => p1_global_ext R ?_ ?_
  · rw [res_baseHom_p1Struct R 0 r, ← scalChart₀_eq]
    exact (p1Const_res₀ R r).symm
  · rw [res_baseHom_p1Struct R 1 r, ← scalChart₁_eq]
    exact (p1Const_res₁ R r).symm

end ArithCoh.Curves
