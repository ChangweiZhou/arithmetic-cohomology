module

public import RequestProject.Archimedean.ComplexFibreSupportedLineExtension
public import RequestProject.SheafCohomology.CechCriterion

/-!
# The actual weighted finite Čech primitive

Supported extension constructs the explicit primitive
`b i = - ∑ j, extend (ρ j) (c i j)` from genuine smooth scalar weights.
The cocycle identity is checked in the unchanged coefficient charts.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.SheafCoh
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance smoothLineCechPrimitivePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Evaluation of an actual smooth line coefficient, retaining its additive
structure so that finite sums can be evaluated without choosing representatives. -/
def complexFibreSmoothLineZeroEval (U : ComplexFibreAnalyticOpen C σ)
    (a : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L U a).target}) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L U →+ ℂ where
  toFun f := f.val a z
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficient evaluation commutes with the literal open restriction. -/
theorem complexFibreSmoothLineZeroEval_restrict
    (U V : ComplexFibreAnalyticOpen C σ) (h : V ≤ U)
    (a : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L V a).target})
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L U) :
    complexFibreSmoothLineZeroEval C σ hSmooth L V a z
      (complexFibreOpenLineZeroRestrict C σ hSmooth L h f) =
      complexFibreSmoothLineZeroEval C σ hSmooth L U a
        ⟨z.val, z.property.1, h z.property.2⟩ f := rfl

/-- The concrete finite weighted primitive of a degree-one Čech cochain. -/
def complexFibreSmoothLineCechPrimitive {ι : Type} [Fintype ι]
    (U : ι → ComplexFibreAnalyticOpen C σ)
    (ρ : ι → ComplexRationalPoint C σ → ℝ)
    (hρ : ∀ j, ComplexFibreFrameSmoothWeight C σ hSmooth L (ρ j))
    (hs : ∀ j, tsupport (ρ j) ⊆ (U j : Set _))
    (c : ∀ i j, complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U i ⊓ U j))
    (i : ι) : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U i) :=
  - ∑ j, complexFibreLineZeroSupportedExtend C σ hSmooth L
      (U i) (U j) (ρ j) (hρ j) (hs j) (c i j)

/-- The actual weighted primitive contracts every cocycle, using only the
constructed supported extensions and the partition sum identity. -/
theorem complexFibreSmoothLineCechPrimitive_coboundary {ι : Type} [Fintype ι]
    (U : ι → ComplexFibreAnalyticOpen C σ)
    (ρ : ι → ComplexRationalPoint C σ → ℝ)
    (hρ : ∀ j, ComplexFibreFrameSmoothWeight C σ hSmooth L (ρ j))
    (hs : ∀ j, tsupport (ρ j) ⊆ (U j : Set _))
    (hSum : ∀ x, ∑ j, ρ j x = 1)
    (c : ∀ i j, complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U i ⊓ U j))
    (hc : ∀ i j k,
      complexFibreOpenLineZeroRestrict C σ hSmooth L
        (triple_le₁₂ (X := TopCat.of (ComplexRationalPoint C σ)) U i j k) (c i j) +
        complexFibreOpenLineZeroRestrict C σ hSmooth L
          (triple_le₂₃ (X := TopCat.of (ComplexRationalPoint C σ)) U i j k) (c j k) =
          complexFibreOpenLineZeroRestrict C σ hSmooth L
            (triple_le₁₃ (X := TopCat.of (ComplexRationalPoint C σ)) U i j k) (c i k))
    (i k : ι) :
    c i k =
      complexFibreOpenLineZeroRestrict C σ hSmooth L inf_le_right
        (complexFibreSmoothLineCechPrimitive C σ hSmooth L U ρ hρ hs c k) -
      complexFibreOpenLineZeroRestrict C σ hSmooth L inf_le_left
        (complexFibreSmoothLineCechPrimitive C σ hSmooth L U ρ hρ hs c i) := by
  classical
  apply Subtype.ext
  funext a z
  let x := (complexFibreLineFrameChart C σ hSmooth L a).symm z.val
  let zi : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (U i) a).target} :=
    ⟨z.val, z.property.1, z.property.2.1⟩
  let zk : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (U k) a).target} :=
    ⟨z.val, z.property.1, z.property.2.2⟩
  let e := fun i j => complexFibreLineZeroSupportedExtend C σ hSmooth L
    (U i) (U j) (ρ j) (hρ j) (hs j) (c i j)
  have hterm (j : ι) :
      (e i j).val a zi - (e k j).val a zk = ρ j x • (c i k).val a z := by
    by_cases hx : x ∈ U j
    · dsimp only [e]
      rw [complexFibreLineZeroSupportedExtend_apply_of_mem C σ hSmooth L _ _ _ _ _ _ a zi hx,
        complexFibreLineZeroSupportedExtend_apply_of_mem C σ hSmooth L _ _ _ _ _ _ a zk hx]
      have hv := congrArg
        (fun f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U i ⊓ U k ⊓ U j) =>
          f.val a ⟨z.val, z.property.1, z.property.2, hx⟩) (hc i k j)
      change (c i k).val a z +
        (c k j).val a ⟨z.val, z.property.1, z.property.2.2, hx⟩ =
          (c i j).val a ⟨z.val, z.property.1, z.property.2.1, hx⟩ at hv
      change ρ j x • (c i j).val a ⟨z.val, z.property.1, z.property.2.1, hx⟩ -
        ρ j x • (c k j).val a ⟨z.val, z.property.1, z.property.2.2, hx⟩ = _
      rw [← smul_sub, ← hv, add_sub_cancel_right]
    · dsimp only [e]
      rw [complexFibreLineZeroSupportedExtend_apply_of_not_mem C σ hSmooth L _ _ _ _ _ _ a zi hx,
        complexFibreLineZeroSupportedExtend_apply_of_not_mem C σ hSmooth L _ _ _ _ _ _ a zk hx]
      have hzero : ρ j x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs j ht))
      rw [hzero, zero_smul, sub_self]
  change complexFibreSmoothLineZeroEval C σ hSmooth L (U i ⊓ U k) a z (c i k) =
    complexFibreSmoothLineZeroEval C σ hSmooth L (U i ⊓ U k) a z
      (complexFibreOpenLineZeroRestrict C σ hSmooth L inf_le_right
        (complexFibreSmoothLineCechPrimitive C σ hSmooth L U ρ hρ hs c k) -
      complexFibreOpenLineZeroRestrict C σ hSmooth L inf_le_left
        (complexFibreSmoothLineCechPrimitive C σ hSmooth L U ρ hρ hs c i))
  rw [map_sub, complexFibreSmoothLineZeroEval_restrict,
    complexFibreSmoothLineZeroEval_restrict]
  simp only [complexFibreSmoothLineCechPrimitive, map_neg, map_sum]
  change (c i k).val a z = -(∑ j, (e k j).val a zk) - -(∑ j, (e i j).val a zi)
  calc
    (c i k).val a z = (∑ j, ρ j x) • (c i k).val a z := by rw [hSum x, one_smul]
    _ = ∑ j, ρ j x • (c i k).val a z := Finset.sum_smul
    _ = ∑ j, ((e i j).val a zi - (e k j).val a zk) :=
      Finset.sum_congr rfl (fun j _ => (hterm j).symm)
    _ = -(∑ j, (e k j).val a zk) - -(∑ j, (e i j).val a zi) := by
      rw [Finset.sum_sub_distrib]
      abel

end ArithCoh.Archimedean
