import FaltingsCanonicalCartierGauge
import FaltingsCanonicalCartierPoints
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.ProjectiveTwists.FiniteChartTrivial

/-! # Roadmap M2 (Lane K): chart line bundles represented by rational functions

On an integral scheme, fix a cover `V : ι → Opens` all of whose members contain the generic
point. `FrrCanonicalRep V hV F φ` (for `φ : ι → K(X)ˣ`) says: `F ≅ chartModule V g` for a cocycle
`g` whose transitions have germs `φ_i / φ_j` in the function field.

* `frrCanonicalRep_unit`, `frrCanonicalRep_tensor`, `frrCanonicalRep_inverse`: `O` is represented
  by `1`, tensor products by products, and a tensor inverse by the inverse function;
* `frrCanonicalRep_of_frames`: a sheaf with frames on `V` is represented by any `φ` matching
  its frame cocycle;
* `frrCanonicalRep_iso`: if `φ_i` and `ψ_i` differ by units of `Γ(V_i)`, the represented
  sheaves are isomorphic (gauge change).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.Faltings.CanonicalCartier
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} (V : ι → X.Opens)
  (hV : ∀ i, genericPoint X ∈ V i)

/-- The germ of a cocycle transition. -/
def frrCanonicalCocGerm (g : ChartCocycle V) (i j : ι) : X.functionField :=
  frrCanonicalGermK X (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j)

/-- `F` is the chart line bundle of a cocycle with germs `φ_i / φ_j`. -/
def FrrCanonicalRep (F : X.Modules) (φ : ι → X.functionFieldˣ) : Prop :=
  ∃ g : ChartCocycle V, (∀ i j, frrCanonicalCocGerm V hV g i j * (φ j : X.functionField) = φ i) ∧
    Nonempty (F ≅ chartModule V g)

variable {V hV}

theorem frrCanonicalRep_congr {F G : X.Modules} (e : F ≅ G) {φ : ι → X.functionFieldˣ}
    (h : FrrCanonicalRep V hV F φ) : FrrCanonicalRep V hV G φ := by
  obtain ⟨g, hg, ⟨e'⟩⟩ := h
  exact ⟨g, hg, ⟨e.symm ≪≫ e'⟩⟩

theorem frrCanonicalRep_of_frames {F : X.Modules} (hcov : (⨆ i, V i) = ⊤)
    (A : ∀ i, ModuleTrivialOn F (V i)) (φ : ι → X.functionFieldˣ)
    (h : ∀ i j, frrCanonicalCocGerm V hV (lineFrameCocycle V A) i j * (φ j : X.functionField) =
      φ i) : FrrCanonicalRep V hV F φ :=
  ⟨lineFrameCocycle V A, h, ⟨(lineFrameIso V A hcov).symm⟩⟩

theorem frrCanonicalRep_unit (hcov : (⨆ i, V i) = ⊤) :
    FrrCanonicalRep V hV (SheafOfModules.unit X.ringCatSheaf) (fun _ => 1) := by
  refine frrCanonicalRep_of_frames hcov (fun i => unitFrame (V i)) _ (fun i j => ?_)
  rw [frrCanonicalCocGerm, unitFrameCocycle_transition, map_one, one_mul]

theorem frrCanonicalRep_tensor (hcov : (⨆ i, V i) = ⊤) {F G : X.Modules}
    {φ ψ : ι → X.functionFieldˣ} (hF : FrrCanonicalRep V hV F φ)
    (hG : FrrCanonicalRep V hV G ψ) :
    FrrCanonicalRep V hV (sheafTensor F G) (fun i => φ i * ψ i) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := hF
  obtain ⟨g', hg', ⟨e'⟩⟩ := hG
  refine ⟨productChartCocycle g g', fun i j => ?_,
    ⟨sheafTensorIso e e' ≪≫ chartTensorIso (fun _ _ => rfl) hcov⟩⟩
  have h1 := hg i j
  have h2 := hg' i j
  simp only [frrCanonicalCocGerm] at h1 h2 ⊢
  change frrCanonicalGermK X _ _ (g.transition i j * g'.transition i j) * _ = _
  rw [map_mul, Units.val_mul, Units.val_mul, ← h1, ← h2]
  ring

theorem frrCanonicalRep_inverse (hcov : (⨆ i, V i) = ⊤) {F G : X.Modules}
    {φ : ι → X.functionFieldˣ} (hF : FrrCanonicalRep V hV F φ) (hFl : LocallyRankOne F)
    (hGl : LocallyRankOne G) (eFG : sheafTensor F G ≅ SheafOfModules.unit X.ringCatSheaf) :
    FrrCanonicalRep V hV G (fun i => (φ i)⁻¹) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := hF
  let gi := cocycleInv g
  have hone : ∀ i j, (productChartCocycle g gi).transition i j = 1 :=
    fun i j => cocycle_mul_inv_transition g i j
  let eM : sheafTensor F (chartModule V gi) ≅ SheafOfModules.unit X.ringCatSheaf :=
    sheafTensorIso e (Iso.refl _) ≪≫ chartTensorIso (fun _ _ => rfl) hcov ≪≫
      chartOneIso V (productChartCocycle g gi) hone hcov
  have hMl : LocallyRankOne (chartModule V gi) := chartModule_locallyRankOne gi hcov
  refine ⟨gi, fun i j => ?_, ⟨inverseLineIso F G _ hFl hGl hMl eFG eM⟩⟩
  have h1 := hg j i
  simp only [frrCanonicalCocGerm] at h1 ⊢
  change frrCanonicalGermK X _ _ (resO (le_of_eq (inf_comm (V i) (V j))) (g.transition j i)) * _ = _
  rw [frrCanonicalGermK_res]
  have hφi := (φ i).ne_zero
  have hφj := (φ j).ne_zero
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp
  exact h1

/-- **Gauge comparison of represented line bundles.** -/
theorem frrCanonicalRep_iso {F G : X.Modules} {φ ψ : ι → X.functionFieldˣ}
    (hF : FrrCanonicalRep V hV F φ) (hG : FrrCanonicalRep V hV G ψ)
    (u : ∀ i, (Γ(X, V i))ˣ)
    (hu : ∀ i, frrCanonicalGermK X (V i) (hV i) (u i : Γ(X, V i)) * (φ i : X.functionField) = ψ i) :
    Nonempty (F ≅ G) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := hF
  obtain ⟨g', hg', ⟨e'⟩⟩ := hG
  refine ⟨e ≪≫ frrCanonicalGaugeIso u (fun i j => ?_) ≪≫ e'.symm⟩
  apply frrCanonicalGermK_injective (V i ⊓ V j) ⟨hV i, hV j⟩
  rw [map_mul, map_mul, frrCanonicalGermK_res, frrCanonicalGermK_res]
  have h1 := hg i j
  have h2 := hg' i j
  have h3 := hu i
  have h4 := hu j
  simp only [frrCanonicalCocGerm] at h1 h2
  have hφj := (φ j).ne_zero
  have hψj := (ψ j).ne_zero
  have hφi := (φ i).ne_zero
  -- germ(u_i) germ(g_ij) = germ(g'_ij) germ(u_j)
  have hu_j : frrCanonicalGermK X (V j) (hV j) (u j : Γ(X, V j)) =
      (ψ j : X.functionField) / φ j := by rw [← h4]; field_simp
  have hu_i : frrCanonicalGermK X (V i) (hV i) (u i : Γ(X, V i)) =
      (ψ i : X.functionField) / φ i := by rw [← h3]; field_simp
  have hg_ij : frrCanonicalGermK X (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) =
      (φ i : X.functionField) / φ j := by rw [← h1]; field_simp
  have hg'_ij : frrCanonicalGermK X (V i ⊓ V j) ⟨hV i, hV j⟩ (g'.transition i j) =
      (ψ i : X.functionField) / ψ j := by rw [← h2]; field_simp
  rw [hu_i, hu_j, hg_ij, hg'_ij]
  field_simp

end ArithCoh.Faltings.CanonicalCartier
