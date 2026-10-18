module
public import RequestProject.RelativeCanonical.ModuleRankFramesCore
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual transition matrices and determinant transition functions of local
finite-free sheaf frames. Every restriction law is derived from the given sheaf
frames; no matrix cocycle is postulated. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ}

lemma ModuleRankFrameOn.symm_res {U W W' : X.Opens} (A : ModuleRankFrameOn F U n)
    (hW : W ≤ U) (h : W' ≤ W) (v : Fin n → Γ(X, W)) :
    F.presheaf.map (homOfLE h).op ((A.e W hW).symm v) =
      (A.e W' (h.trans hW)).symm (fun j => resO h (v j)) := by
  apply (A.e W' (h.trans hW)).injective
  ext j
  rw [A.res W W' hW h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

/-- Coordinates j → coordinates i on an actual common subopen. -/
def frameTransition (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
    (Fin n → Γ(X, W)) ≃ₗ[Γ(X, W)] (Fin n → Γ(X, W)) :=
  ((A j).e W hj).symm.trans ((A i).e W hi)

def frameTransitionMatrix (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
    Matrix (Fin n) (Fin n) Γ(X, W) :=
  LinearMap.toMatrix' (frameTransition U A i j W hi hj).toLinearMap

@[simp] theorem frameTransitionMatrix_apply (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (a b : Fin n) :
    frameTransitionMatrix U A i j W hi hj a b =
      (A i).e W hi (((A j).e W hj).symm (Pi.single b 1)) a :=
  LinearMap.toMatrix'_apply _ _ _

theorem frameTransitionMatrix_id (i : ι) (W : X.Opens) (hi : W ≤ U i) :
    frameTransitionMatrix U A i i W hi hi = 1 := by
  have h : (frameTransition U A i i W hi hi).toLinearMap = LinearMap.id := by
    ext v j
    simp [frameTransition]
  rw [frameTransitionMatrix, h, LinearMap.toMatrix'_id]

theorem frameTransitionMatrix_comp (i j k : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    frameTransitionMatrix U A i j W hi hj * frameTransitionMatrix U A j k W hj hk =
      frameTransitionMatrix U A i k W hi hk := by
  rw [frameTransitionMatrix, frameTransitionMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  ext v a
  simp [frameTransition]

/-- Restrictions commute with every entry of the actual transition matrix. -/
theorem frameTransitionMatrix_res (i j : ι) (W W' : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (h : W' ≤ W) :
    (frameTransitionMatrix U A i j W hi hj).map (resO h) =
      frameTransitionMatrix U A i j W' (h.trans hi) (h.trans hj) := by
  ext a b
  simp only [Matrix.map_apply, frameTransitionMatrix_apply]
  rw [← (A i).res W W' hi h]
  rw [(A j).symm_res hj h]
  have hb : (fun k : Fin n => resO h ((Pi.single b (1 : Γ(X, W)) : Fin n → Γ(X, W)) k)) =
      Pi.single b (1 : Γ(X, W')) := by
    ext k
    by_cases hk : b = k <;> simp [Pi.single_apply, hk]
  rw [hb]

end ArithCoh.RelativeCanonical
