module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterPrimitive
public import RequestProject.Archimedean.ComplexFibreDolbeaultFiniteH1

/-! The derivatives of the constructed local real potentials glue to a genuine
unit-line Dolbeault form. Its class is in the original actual homology object. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterDolbeaultTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Holomorphicity of the character cocycle makes the actual derivatives agree. -/
theorem abelCharacterPrimitive_dbar_compatible (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) :
    TopCat.Presheaf.IsCompatible (complexFibreSmoothLineOnePresheaf C σ hSmooth O)
      (D.opens C σ hSmooth)
      (fun i => complexFibreOpenLineDbar C σ hSmooth O (D.opens C σ hSmooth i)
        (abelCharacterPrimitive C σ hSmooth D p χ i)) := by
  intro i j
  have hc := congrArg (complexFibreOpenLineDbar C σ hSmooth O
    (D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j))
    (abelCharacterPrimitive_coboundary C σ hSmooth D p χ i j)
  have hc0 := (abelCharacterCochain_dbar C σ hSmooth p χ i.val.outer j.val.outer).symm.trans hc
  rw [map_sub] at hc0
  have hi := LinearMap.congr_fun
    (complexFibreOpenLineDbar_restrict C σ hSmooth O (D.opens C σ hSmooth i)
      (show D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j ≤ D.opens C σ hSmooth i from inf_le_left))
    (abelCharacterPrimitive C σ hSmooth D p χ i)
  have hj := LinearMap.congr_fun
    (complexFibreOpenLineDbar_restrict C σ hSmooth O (D.opens C σ hSmooth j)
      (show D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j ≤ D.opens C σ hSmooth j from inf_le_right))
    (abelCharacterPrimitive C σ hSmooth D p χ j)
  exact hi.trans ((sub_eq_zero.mp hc0.symm).symm.trans hj.symm)

/-- The original sheaf gluing followed by restriction along the proved full cover. -/
def abelCharacterDolbeaultForm (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ :=
  complexFibreOpenLineOneRestrict C σ hSmooth O (D.iSup_opens C σ hSmooth).ge
    (complexFibreLineOneGlue C σ hSmooth O (D.opens C σ hSmooth)
      (fun i => complexFibreOpenLineDbar C σ hSmooth O (D.opens C σ hSmooth i)
        (abelCharacterPrimitive C σ hSmooth D p χ i))
      (abelCharacterPrimitive_dbar_compatible C σ hSmooth D p χ))

theorem abelCharacterDolbeaultForm_restrict (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) :
    complexFibreOpenLineOneRestrict C σ hSmooth O le_top
      (abelCharacterDolbeaultForm C σ hSmooth D p χ) =
      complexFibreOpenLineDbar C σ hSmooth O (D.opens C σ hSmooth i)
        (abelCharacterPrimitive C σ hSmooth D p χ i) := by
  unfold abelCharacterDolbeaultForm
  rw [← LinearMap.comp_apply, complexFibreOpenLineOneRestrict_comp]
  exact complexFibreLineOneGlue_restrict C σ hSmooth O (D.opens C σ hSmooth) _ _ i

/-- The cohomology class of the constructed character form, in actual unit H1. -/
def abelCharacterDolbeaultClass (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) :
    (complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1 :=
  complexFibreOpenFormDolbeaultClass C σ hSmooth O
    (abelCharacterDolbeaultForm C σ hSmooth D p χ)

/-- A zero class supplies one global primitive and actual holomorphic local residuals. -/
theorem abelCharacterDolbeaultClass_zero_residuals (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (hχ : abelCharacterDolbeaultClass C σ hSmooth D p χ = 0) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤,
      ∀ i : ↥D.disks, ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O
        (D.opens C σ hSmooth i)
        (abelCharacterPrimitive C σ hSmooth D p χ i -
          complexFibreOpenLineZeroRestrict C σ hSmooth O le_top s) := by
  obtain ⟨s, hs⟩ := (complexFibreOpenFormDolbeaultClass_eq_zero_iff C σ hSmooth O _).mp hχ
  refine ⟨s, fun i => ?_⟩
  apply (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth O _ _).mp
  rw [map_sub, sub_eq_zero]
  have hi := LinearMap.congr_fun
    (complexFibreOpenLineDbar_restrict C σ hSmooth O ⊤ (show D.opens C σ hSmooth i ≤ ⊤ from le_top)) s
  exact (abelCharacterDolbeaultForm_restrict C σ hSmooth D p χ i).symm.trans
    ((congrArg (complexFibreOpenLineOneRestrict C σ hSmooth O le_top) hs).symm.trans hi)

end ArithCoh.Archimedean.ThetaFamily
