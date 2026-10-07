module

public import RequestProject.Archimedean.ProjectiveCoordinateGeneration
public import RequestProject.ProjectiveTwists.BasicSectionLocalization
public import RequestProject.Round4E.ProjectiveCurve

/-!
# Generation of actual projective chart sections over geometric base scalars

The scalar map on a standard projective chart is obtained by pulling back along
the actual structure morphism and restricting its global sections. The canonical
basic-open/localization equivalence sends these scalars to the actual constant
fractions. Consequently the actual sections `X_j / X_i` generate the chart ring
over this geometric scalar map.

The statement holds over every commutative ring and in every projective
dimension. It is still an algebraic statement about the original standard
charts: transport through complex base change and a closed immersion, bounded
projective patches, and analytic compactness are not constructed here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization
open ArithCoh.Geom

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- Actual base scalars on the standard chart, pulled back by the structure
morphism and then restricted from the global sections. -/
def standardChartScalar (i : Fin (N + 1)) :
    R →+* Γ(space R N, standardOpen R N i) :=
  (resO (le_top : standardOpen R N i ≤ ⊤)).comp
    ((structureMap R N).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

/-- The scalar map uses the structure morphism and the literal sheaf restriction. -/
theorem standardChartScalar_apply (i : Fin (N + 1)) (r : R) :
    standardChartScalar R N i r =
      resO (le_top : standardOpen R N i ≤ ⊤)
        ((structureMap R N).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) := rfl

/-- On a positive basic open, the actual structure morphism is the spectrum map
induced by constant homogeneous fractions. -/
theorem basicOpen_ι_structureMap {f : MvPolynomial (Fin (N + 1)) R} {m : ℕ}
    (hf : f ∈ grading R N m) (hm : 0 < m) :
    (Proj.basicOpen (grading R N) f).ι ≫ structureMap R N =
      Proj.basicOpenToSpec (grading R N) f ≫
        Spec.map (CommRingCat.ofHom
          ((algebraMap (grading R N 0) (Away (grading R N) f)).comp (constants R N))) := by
  have h : (Proj.basicOpen (grading R N) f).ι =
      (Proj.basicOpenIsoSpec (grading R N) f hf hm).hom ≫
        Proj.awayι (grading R N) f hf hm := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [h, structureMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    Proj.basicOpenIsoSpec_hom]
  rfl

/-- The genuine geometric scalar section equals the canonical section of the
corresponding constant homogeneous fraction. -/
theorem standardChartScalar_eq_awayToSection (i : Fin (N + 1)) (r : R) :
    standardChartScalar R N i r =
      (Proj.awayToSection (grading R N) (X i)).hom
        (algebraMap (grading R N 0) (Away (grading R N) (X i)) (constants R N r)) := by
  have h := congrArg (fun g => (Scheme.Hom.appTop g ≫
      (Proj.basicOpen (grading R N) (X i)).topIso.hom).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
    (basicOpen_ι_structureMap R N (coordinate_mem R N i) one_pos)
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
  rw [show (Proj.basicOpenToSpec (grading R N) (X i)).appTop =
    (Proj.basicOpenToSpec (grading R N) (X i)).app ⊤ from rfl,
    Proj.basicOpenToSpec_app_top] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    CommRingCat.hom_comp, RingHom.comp_apply] at h
  have e : (Scheme.ΓSpecIso (CommRingCat.of (Away (grading R N) (X i)))).hom.hom
      ((Spec.map (CommRingCat.ofHom
        ((algebraMap (grading R N 0) (Away (grading R N) (X i))).comp
          (constants R N)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
      algebraMap (grading R N 0) (Away (grading R N) (X i)) (constants R N r) := by
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  rw [e] at h
  rw [← h]
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The canonical basic-open equivalence respects the actual geometric base scalars. -/
theorem basicSectionRingEquiv_standardChartScalar (i : Fin (N + 1)) (r : R) :
    basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      (standardChartScalar R N i r) =
        algebraMap (grading R N 0) (Away (grading R N) (X i)) (constants R N r) := by
  apply (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm.injective
  rw [RingEquiv.symm_apply_apply, basicSectionRingEquiv_symm]
  exact standardChartScalar_eq_awayToSection R N i r

/-- Coordinate sections correspond to the actual coordinate fractions. -/
theorem basicSectionRingEquiv_coordinateSection (i j : Fin (N + 1)) :
    basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      (coordinateSection R N i j) = coordinateFraction R N i j := by
  change (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos)
    ((basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm
      (coordinateFraction R N i j)) = _
  exact RingEquiv.apply_symm_apply _ _

/-- The actual coordinate-ratio sections generate the whole chart ring over the
scalar map induced by the actual projective structure morphism. No algebra
structure is transported from the localization to define these base scalars. -/
theorem coordinateSection_adjoin_top (i : Fin (N + 1)) :
    letI : Algebra R Γ(space R N, standardOpen R N i) :=
      (standardChartScalar R N i).toAlgebra
    Algebra.adjoin R (Set.range (coordinateSection R N i)) = ⊤ := by
  letI : Algebra R Γ(space R N, standardOpen R N i) :=
    (standardChartScalar R N i).toAlgebra
  apply top_unique
  intro s hs
  clear hs
  obtain ⟨a, rfl⟩ :=
    (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm.surjective s
  have ha : a ∈ Algebra.adjoin (grading R N 0) (Set.range (coordinateFraction R N i)) := by
    rw [coordinateFraction_adjoin_top]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    change coordinateSection R N i j ∈ _
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap c =>
    obtain ⟨r, rfl⟩ := (constants_bijective R N).surjective c
    rw [basicSectionRingEquiv_symm, ← standardChartScalar_eq_awayToSection]
    exact Subalgebra.algebraMap_mem _ r
  | add a b ha hb ha' hb' =>
    rw [map_add]
    exact add_mem ha' hb'
  | mul a b ha hb ha' hb' =>
    rw [map_mul]
    exact mul_mem ha' hb'

end ArithCoh.Projective
