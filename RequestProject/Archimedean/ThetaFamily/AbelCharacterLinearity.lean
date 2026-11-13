module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterDolbeault

/-! The constructed character class is real-linear. All cover and partition
choices are fixed before the character is supplied. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterLinearityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

-- Pin the inherited pointwise tower before the submodule scalar instances.
local instance abelOpenFamilyRealTower (U : ComplexFibreAnalyticOpen C σ) :
    IsScalarTower ℝ ℂ (ComplexFibreOpenLineTargetFormFamily C σ hSmooth O U) where
  smul_assoc r z f := by
    funext i x
    apply ContinuousLinearMap.ext
    intro v
    exact smul_assoc r z (f i x v)

-- These are the existing submodule instances, with unchanged scalar actions.
local instance abelOpenOneRealSMul (U : ComplexFibreAnalyticOpen C σ) :
    SMul ℝ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O U) :=
  Submodule.smul _

local instance abelOpenOneRealModule (U : ComplexFibreAnalyticOpen C σ) :
    Module ℝ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O U) :=
  Submodule.module' _

local instance abelOpenOneRealTower (U : ComplexFibreAnalyticOpen C σ) :
    IsScalarTower ℝ ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O U) :=
  Submodule.isScalarTower _

variable [ConnectedSpace (ComplexRationalPoint C σ)]

theorem abelCharacterRealPotential_add (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ ψ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) (q : D.opens C σ hSmooth i) :
    abelCharacterRealPotential C σ hSmooth D p (χ + ψ) i q =
      abelCharacterRealPotential C σ hSmooth D p χ i q +
        abelCharacterRealPotential C σ hSmooth D p ψ i q := by
  classical
  unfold abelCharacterRealPotential
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp only [LinearMap.add_apply, mul_add]
  · exact (zero_add _).symm

theorem abelCharacterRealPotential_smul (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (r : ℝ) (i : ↥D.disks) (q : D.opens C σ hSmooth i) :
    abelCharacterRealPotential C σ hSmooth D p (r • χ) i q =
      r * abelCharacterRealPotential C σ hSmooth D p χ i q := by
  classical
  unfold abelCharacterRealPotential
  rw [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  · exact (mul_zero _).symm

theorem abelCharacterPrimitive_add (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ ψ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) :
    abelCharacterPrimitive C σ hSmooth D p (χ + ψ) i =
      abelCharacterPrimitive C σ hSmooth D p χ i + abelCharacterPrimitive C σ hSmooth D p ψ i := by
  apply Subtype.ext
  funext a z
  change (abelCharacterPrimitive C σ hSmooth D p (χ + ψ) i).val a z =
    (abelCharacterPrimitive C σ hSmooth D p χ i).val a z +
      (abelCharacterPrimitive C σ hSmooth D p ψ i).val a z
  simp only [abelCharacterPrimitive_coefficient, abelCharacterRealPotential_add,
    Complex.ofReal_add, mul_add]

theorem abelCharacterPrimitive_smul (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (r : ℝ) (i : ↥D.disks) :
    abelCharacterPrimitive C σ hSmooth D p (r • χ) i =
      r • abelCharacterPrimitive C σ hSmooth D p χ i := by
  apply Subtype.ext
  funext a z
  change (abelCharacterPrimitive C σ hSmooth D p (r • χ) i).val a z =
    r • (abelCharacterPrimitive C σ hSmooth D p χ i).val a z
  rw [abelCharacterPrimitive_coefficient, abelCharacterPrimitive_coefficient,
    abelCharacterRealPotential_smul, Complex.ofReal_mul]
  change _ * ((r : ℂ) * _) = (r : ℂ) * (_ * _)
  exact mul_left_comm _ _ _

/-- Literal restriction to the constructed covering disks detects global forms. -/
theorem abelGlobalOne_ext (D : AbelSmoothDiskCover C σ hSmooth)
    (α β : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤)
    (h : ∀ i : ↥D.disks, complexFibreOpenLineOneRestrict C σ hSmooth O
      (show D.opens C σ hSmooth i ≤ ⊤ from le_top) α =
        complexFibreOpenLineOneRestrict C σ hSmooth O le_top β) : α = β := by
  apply Subtype.ext
  funext a z
  obtain ⟨E, hE, hx⟩ := D.inner_cover
    ((complexFibreLineFrameChart C σ hSmooth O a).symm z.val)
  have hz : z.val ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (D.opens C σ hSmooth ⟨E, hE⟩) a).target :=
    ⟨z.property.1, E.core_subset_outer C σ hSmooth (E.inner_subset_core C σ hSmooth hx)⟩
  exact congrArg (fun f => f.val a ⟨z.val, hz⟩) (h ⟨E, hE⟩)

theorem abelCharacterDolbeaultForm_add (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ ψ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) :
    abelCharacterDolbeaultForm C σ hSmooth D p (χ + ψ) =
      abelCharacterDolbeaultForm C σ hSmooth D p χ + abelCharacterDolbeaultForm C σ hSmooth D p ψ := by
  apply abelGlobalOne_ext C σ hSmooth D
  intro i
  let R := complexFibreOpenLineOneRestrict C σ hSmooth O
    (show D.opens C σ hSmooth i ≤ ⊤ from le_top)
  let d := complexFibreOpenLineDbar C σ hSmooth O (D.opens C σ hSmooth i)
  have hleft := (abelCharacterDolbeaultForm_restrict C σ hSmooth D p (χ + ψ) i).trans
    ((congrArg d (abelCharacterPrimitive_add C σ hSmooth D p χ ψ i)).trans (d.map_add _ _))
  have hright := (R.map_add (abelCharacterDolbeaultForm C σ hSmooth D p χ)
    (abelCharacterDolbeaultForm C σ hSmooth D p ψ)).trans
    (congrArg₂ (fun x y => x + y)
      (abelCharacterDolbeaultForm_restrict C σ hSmooth D p χ i)
      (abelCharacterDolbeaultForm_restrict C σ hSmooth D p ψ i))
  exact hleft.trans hright.symm

theorem abelCharacterDolbeaultForm_smul (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (r : ℝ) : abelCharacterDolbeaultForm C σ hSmooth D p (r • χ) =
      (r • abelCharacterDolbeaultForm C σ hSmooth D p χ :
        complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤) := by
  apply abelGlobalOne_ext C σ hSmooth D
  intro i
  let R := complexFibreOpenLineOneRestrict C σ hSmooth O
    (show D.opens C σ hSmooth i ≤ ⊤ from le_top)
  let d := complexFibreOpenLineDbar C σ hSmooth O (D.opens C σ hSmooth i)
  have hleft := (abelCharacterDolbeaultForm_restrict C σ hSmooth D p (r • χ) i).trans
    ((congrArg d (abelCharacterPrimitive_smul C σ hSmooth D p χ r i)).trans
      (d.map_smul_of_tower r _))
  have hright := (R.map_smul_of_tower r (abelCharacterDolbeaultForm C σ hSmooth D p χ)).trans
    (congrArg (fun x : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O
      (D.opens C σ hSmooth i) => r • x) (abelCharacterDolbeaultForm_restrict C σ hSmooth D p χ i))
  exact hleft.trans hright.symm

def abelCharacterDolbeaultFormMap (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) →ₗ[ℝ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ where
  toFun χ := abelCharacterDolbeaultForm C σ hSmooth D p χ
  map_add' := abelCharacterDolbeaultForm_add C σ hSmooth D p
  map_smul' r χ := abelCharacterDolbeaultForm_smul C σ hSmooth D p χ r

/-- Actual real-linear character-to-Dolbeault map, with no class or injection input. -/
def abelCharacterDolbeaultMap (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) →ₗ[ℝ]
      (complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1 :=
  ((complexFibreOpenFormDolbeaultClass C σ hSmooth O).restrictScalars ℝ).comp
    (abelCharacterDolbeaultFormMap C σ hSmooth D p)

@[simp] theorem abelCharacterDolbeaultMap_apply (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) :
    abelCharacterDolbeaultMap C σ hSmooth D p χ =
      abelCharacterDolbeaultClass C σ hSmooth D p χ := rfl

end ArithCoh.Archimedean.ThetaFamily
