module

public import RequestProject.Geometry.P1Charts
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Round 4E: `ℙ¹_R → Spec R` is proper and flat

* `p1Struct R : ℙ¹_R ⟶ Spec R`: Mathlib's structure morphism `Proj.toSpecZero` followed by the
  identification `Spec (R[X₀,X₁])₀ ≅ Spec R`.
* `p1Struct_isProper`: it is proper (from Mathlib's theorem that `Proj` of a finitely generated
  graded algebra is proper over `Spec A₀`).
* `p1Struct_flat`: it is flat (checked on the standard charts `D₊(Xᵢ) ≅ Spec R[t]`).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

lemma constZero_bijective : Function.Bijective (constZero (R := R)) := by
  refine ⟨fun r s h => C_injective _ _ (congrArg Subtype.val h), fun b => ?_⟩
  refine ⟨coeff 0 b.1, Subtype.ext ?_⟩
  exact ((mem_grading_zero_iff b.1).1 b.2).symm

/-- `R ≃+* (R[X₀,X₁])₀`. -/
def constZeroEquiv : R ≃+* P1Grading R 0 :=
  RingEquiv.ofBijective (constZero (R := R)) (constZero_bijective R)

/-- **The structure morphism** `ℙ¹_R ⟶ Spec R`. -/
def p1Struct : P1Proj R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (P1Grading R) ≫ Spec.map (CommRingCat.ofHom (constZero (R := R)))

instance : IsIso (Spec.map (CommRingCat.ofHom (constZero (R := R)))) := by
  have : IsIso (CommRingCat.ofHom (constZero (R := R))) :=
    (constZeroEquiv R).toCommRingCatIso.isIso_hom
  infer_instance

lemma algebraMap_zero_comp_constZero :
    (algebraMap (P1Grading R 0) (MvPolynomial (Fin 2) R)).comp (constZero (R := R)) =
      algebraMap R (MvPolynomial (Fin 2) R) := rfl

instance : Algebra.FiniteType (P1Grading R 0) (MvPolynomial (Fin 2) R) := by
  have h : (algebraMap R (MvPolynomial (Fin 2) R)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  rw [← algebraMap_zero_comp_constZero] at h
  exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType h)

/-- **`ℙ¹_R → Spec R` is proper.** -/
instance p1Struct_isProper : IsProper (p1Struct R) := by
  unfold p1Struct; infer_instance

lemma iSup_U_eq_top :
    (⨆ i : Fin 2, Proj.basicOpen (P1Grading R) (Xc i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (P1Grading R) (Xc (R := R)) (fun i => ⟨1, Xc_mem i⟩)
    adjoin_Xc_eq_top

lemma fromZero_comp_constZero (i : Fin 2) :
    (fromZeroRingHom (P1Grading R) (Submonoid.powers (Xc (R := R) i))).comp
      (constZero (R := R)) = cst (Xc i) := rfl

lemma flat_cst {i j : Fin 2} (hij : i ≠ j) : (cst (R := R) (Xc i)).Flat := by
  have h : cst (R := R) (Xc i) =
      (chartEquiv (R := R) i j hij).symm.toRingHom.comp Polynomial.C := by
    refine RingHom.ext fun r => ?_
    apply (chartEquiv (R := R) i j hij).injective
    simp
  rw [h]
  refine RingHom.Flat.comp ?_ ?_
  · change (algebraMap R (Polynomial R)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  · exact RingHom.Flat.of_bijective (chartEquiv (R := R) i j hij).symm.bijective

/-- **`ℙ¹_R → Spec R` is flat.** -/
instance p1Struct_flat : Flat (p1Struct R) := by
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) _ (iSup_U_eq_top R)]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat)
    (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).inv, p1Struct,
    ← Category.assoc, ← Category.assoc, ← Proj.awayι, Proj.awayι_toSpecZero, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @Flat)]
  change (cst (R := R) (Xc i)).Flat
  fin_cases i
  · exact flat_cst R zero_ne_one_fin2
  · exact flat_cst R one_ne_zero_fin2

lemma basicOpen_ι_p1Struct (i : Fin 2) :
    (Proj.basicOpen (P1Grading R) (Xc i)).ι ≫ p1Struct R =
      Proj.basicOpenToSpec (P1Grading R) (Xc i) ≫
        Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i))) := by
  have h : (Proj.basicOpen (P1Grading R) (Xc i)).ι =
      (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom ≫
        Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [h, p1Struct, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    Proj.basicOpenIsoSpec_hom]
  rfl

end ArithCoh.P1Geom
