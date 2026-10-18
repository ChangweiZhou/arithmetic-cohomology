module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelSubdivisionSum

/-!
# Telescoping actual Abel subdivision sums inside one chart disk

The individual subdivision disks may be different. The checked actual-path
comparison first moves every segment to the one disk containing the whole
path. The finite sum then telescopes by the existing additive-group identity.
No homotopy or subdivision-invariance premise is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localAbelTelescopingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Every adapted subdivision gives the original endpoint increment when
the whole actual path lies in one disk. Its segment disks remain arbitrary. -/
theorem AbelPathSubdivision.sum_eq_chartIncrement
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S : AbelPathSubdivision C σ hSmooth γ) (D : AbelChartDisk C σ hSmooth)
    (hγ : range γ ⊆ D.domain C σ hSmooth) :
    S.sum = localAbelChartIncrement C σ hSmooth D.chart D.positive D.subordinate
      (hγ γ.source_mem_range) (hγ γ.target_mem_range) := by
  let F : ℕ → (Forms →ₗ[ℂ] ℂ) := fun k =>
    localAbelDualLift C σ hSmooth D.chart D.positive D.subordinate
      ⟨(φ D.chart) (γ (S.time k)), (hγ ⟨S.time k, rfl⟩).2⟩
  have hsub (k : Fin S.length) :
      range (γ.subpath (S.time k) (S.time (k + 1))) ⊆ D.domain C σ hSmooth := by
    rw [γ.range_subpath]
    rintro _ ⟨t, _, rfl⟩
    exact hγ ⟨t, rfl⟩
  have hseg (k : Fin S.length) : S.segmentIncrement k = F (k + 1) - F k := by
    exact localAbelChartIncrement_eq_of_path C σ hSmooth
      (S.disk k).chart D.chart (S.disk k).positive D.positive
      (S.disk k).subordinate D.subordinate
      (γ.subpath (S.time k) (S.time (k + 1))) (S.subpath_range k) (hsub k)
  calc
    S.sum = ∑ k : Fin S.length, (F (k + 1) - F k) :=
      Finset.sum_congr rfl (fun k _ => hseg k)
    _ = ∑ k ∈ Finset.range S.length, (F (k + 1) - F k) :=
      Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k) S.length
    _ = F S.length - F 0 := Finset.sum_range_sub F S.length
    _ = _ := by
      simp only [F, S.first, S.last, γ.source, γ.target]
      rfl

/-- Two arbitrary adapted subdivisions agree on any path contained in one
actual disk. This is the local refinement law, before a global comparison. -/
theorem AbelPathSubdivision.sum_eq_on_disk
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S T : AbelPathSubdivision C σ hSmooth γ) (D : AbelChartDisk C σ hSmooth)
    (hγ : range γ ⊆ D.domain C σ hSmooth) : S.sum = T.sum :=
  (S.sum_eq_chartIncrement C σ hSmooth D hγ).trans
    (T.sum_eq_chartIncrement C σ hSmooth D hγ).symm

end ArithCoh.Archimedean.ThetaFamily
