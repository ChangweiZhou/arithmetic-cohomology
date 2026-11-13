module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDualOverlap
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Path

/-!
# Chart independence of actual Abel increments along a path

A continuous path contained in two subordinate physical chart disks has its
coordinate image in one connected component of the actual open overlap.
The proved constant dual-vector overlap law then cancels at its endpoints.
No differentiability of the path or period-group assumption is needed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localAbelPathPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The physical open disk in the actual curve chart. -/
def localAbelChartDisk (i : I) (c : ℂ) (r : ℝ) : Set (ComplexRationalPoint C σ) :=
  (φ i).source ∩ (φ i) ⁻¹' ball c r

theorem localAbelChartDisk_isOpen (i : I) (c : ℂ) (r : ℝ) :
    IsOpen (localAbelChartDisk C σ hSmooth i c r) :=
  (φ i).isOpen_inter_preimage isOpen_ball

/-- Actual dual-valued endpoint increment in one subordinate chart disk. -/
def localAbelChartIncrement (i : I) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ball c r ⊆ (φ i).target) {p q : ComplexRationalPoint C σ}
    (hp : p ∈ localAbelChartDisk C σ hSmooth i c r)
    (hq : q ∈ localAbelChartDisk C σ hSmooth i c r) : Forms →ₗ[ℂ] ℂ :=
  localAbelDualLift C σ hSmooth i hr hB ⟨(φ i) q, hq.2⟩ -
    localAbelDualLift C σ hSmooth i hr hB ⟨(φ i) p, hp.2⟩

/-- A genuine continuous path in two physical chart disks makes their
actual dual-valued primitive increments equal, even on disconnected overlaps. -/
theorem localAbelChartIncrement_eq_of_path (i j : I)
    {ci cj : ℂ} {ri rj : ℝ} (hri : 0 < ri) (hrj : 0 < rj)
    (hi : ball ci ri ⊆ (φ i).target) (hj : ball cj rj ⊆ (φ j).target)
    {p q : ComplexRationalPoint C σ} (γ : Path p q)
    (hγi : range γ ⊆ localAbelChartDisk C σ hSmooth i ci ri)
    (hγj : range γ ⊆ localAbelChartDisk C σ hSmooth j cj rj) :
    localAbelChartIncrement C σ hSmooth i hri hi
      (hγi γ.source_mem_range) (hγi γ.target_mem_range) =
    localAbelChartIncrement C σ hSmooth j hrj hj
      (hγj γ.source_mem_range) (hγj γ.target_mem_range) := by
  let T := (φ i).symm.trans (φ j)
  let a := fun t => (φ i) (γ t)
  have hai (t) : γ t ∈ (φ i).source := (hγi ⟨t, rfl⟩).1
  have haj (t) : γ t ∈ (φ j).source := (hγj ⟨t, rfl⟩).1
  have hcoord (t) : T (a t) = (φ j) (γ t) := by
    change (φ j) ((φ i).symm ((φ i) (γ t))) = _
    rw [(φ i).left_inv (hai t)]
  have haT (t) : a t ∈ T.source := by
    change a t ∈ (φ i).target ∩ (φ i).symm ⁻¹' (φ j).source
    refine ⟨(φ i).map_source (hai t), ?_⟩
    change (φ i).symm ((φ i) (γ t)) ∈ (φ j).source
    rw [(φ i).left_inv (hai t)]
    exact haj t
  have hac : Continuous a := (φ i).continuousOn.comp_continuous γ.continuous hai
  let U := ball ci ri ∩ (T.source ∩ T ⁻¹' ball cj rj)
  have hU : IsOpen U := isOpen_ball.inter (T.isOpen_inter_preimage isOpen_ball)
  have haU : range a ⊆ U := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(hγi ⟨t, rfl⟩).2, haT t, ?_⟩
    change T (a t) ∈ ball cj rj
    rw [hcoord t]
    exact (hγj ⟨t, rfl⟩).2
  let W := connectedComponentIn U (a 0)
  have haW : range a ⊆ W :=
    (isPreconnected_range hac).subset_connectedComponentIn ⟨0, rfl⟩ haU
  have hWU : W ⊆ U := connectedComponentIn_subset U (a 0)
  have h := localAbelDualLift_overlap_difference C σ hSmooth i j hri hrj hi hj
    W hU.connectedComponentIn isPreconnected_connectedComponentIn
    (fun _ hz => (hWU hz).1) (fun _ hz => (hWU hz).2.1)
    (fun _ hz => (hWU hz).2.2)
    ⟨a 1, haW ⟨1, rfl⟩⟩ ⟨a 0, haW ⟨0, rfl⟩⟩
  ext ω
  have he := congrArg (fun l : Forms →ₗ[ℂ] ℂ => l ω) h
  change holomorphicFormLocalPrimitive C σ hSmooth ω i ci (a 1) -
      holomorphicFormLocalPrimitive C σ hSmooth ω j cj (T (a 1)) =
    holomorphicFormLocalPrimitive C σ hSmooth ω i ci (a 0) -
      holomorphicFormLocalPrimitive C σ hSmooth ω j cj (T (a 0)) at he
  rw [hcoord 1, hcoord 0] at he
  simp only [a, γ.source, γ.target] at he
  change holomorphicFormLocalPrimitive C σ hSmooth ω i ci ((φ i) q) -
      holomorphicFormLocalPrimitive C σ hSmooth ω i ci ((φ i) p) =
    holomorphicFormLocalPrimitive C σ hSmooth ω j cj ((φ j) q) -
      holomorphicFormLocalPrimitive C σ hSmooth ω j cj ((φ j) p)
  linear_combination he

end ArithCoh.Archimedean.ThetaFamily
