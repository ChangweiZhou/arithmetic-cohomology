module
public import RequestProject.Parshin.PrymBoundary.Length
public import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

def fixedF (a : Fin 8 → R) := quartic (a 0) (rootsCubic (a 2) (a 3) (a 4))
def fixedG (a : Fin 8 → R) := quartic (a 1) (rootsCubic (a 5) (a 6) (a 7))
def fixedU (a : Fin 8 → R) := (a 1-a 0)*(a 1-a 3)*(a 1-a 4)
def fixedV (a : Fin 8 → R) := (a 0-a 1)*(a 0-a 5)*(a 0-a 6)*(a 0-a 7)

theorem quartic_evaluation (a x : R) (r : Fin 3 → R) :
    evaluate x (extended (quartic a r))=(x-a)*cubic r x := by
  simp [evaluate,extended,quartic,cubic]
  ring

theorem fixed_evaluations (a : Fin 8 → R) :
    evaluate (a 0) (extended (fixedF a))=0 ∧
    evaluate (a 1) (extended (fixedF a))=(a 1-a 2)*fixedU a ∧
    evaluate (a 0) (extended (fixedG a))=fixedV a ∧
    evaluate (a 1) (extended (fixedG a))=0 := by
  simp only [fixedF,fixedG,quartic_evaluation,cubic_factors]
  unfold fixedU fixedV
  refine ⟨by ring,by ring,by ring,by ring⟩

theorem fixed_units (a : Fin 8 → R) (h : UnitAway a {1,2}) :
    IsUnit (a 1-a 0) ∧ IsUnit (fixedU a) ∧ IsUnit (fixedV a) := by
  have hu (i j : Fin 8) (hi : i ≠ j) (hk : ({i,j} : Edge) ≠ {1,2}) := h i j hi hk
  refine ⟨hu 1 0 (by decide) (by decide),?_,?_⟩
  · exact ((hu 1 0 (by decide) (by decide)).mul (hu 1 3 (by decide) (by decide))).mul
      (hu 1 4 (by decide) (by decide))
  · exact (((hu 0 1 (by decide) (by decide)).mul (hu 0 5 (by decide) (by decide))).mul
      (hu 0 6 (by decide) (by decide))).mul (hu 0 7 (by decide) (by decide))

theorem fixed_image_kernel (a : Fin 8 → R) (h : UnitAway a {1,2}) :
    LinearMap.range (branchMatrix a).mulVecLin=
      LinearMap.ker (nodeFunctional (a 1) (a 1-a 2)) := by
  obtain ⟨hab,hu,hv⟩ := fixed_units a h
  obtain ⟨hFa,hFb,hGa,hGb⟩ := fixed_evaluations a
  exact image_eq_kernel (a 0) (a 1) (a 1-a 2) (fixedU a) (fixedV a)
    (fixedF a) (fixedG a) hab hu hv hFa hFb hGa hGb

def fixedCokernelEquiv (a : Fin 8 → R) (h : UnitAway a {1,2}) :
    (Six R ⧸ LinearMap.range (branchMatrix a).mulVecLin) ≃ₗ[R]
      R ⧸ Ideal.span {a 1-a 2} :=
  (Submodule.quotEquivOfEq _ _ (fixed_image_kernel a h)).trans
    ((nodeFunctional (a 1) (a 1-a 2)).quotKerEquivOfSurjective
      (nodeFunctional_surjective (a 1) (a 1-a 2)))

theorem fixed_cokernel_length [IsDomain R] [IsDiscreteValuationRing R]
    (a : Fin 8 → R) (h : UnitAway a {1,2}) (ht : a 1-a 2 ≠ 0) :
    Module.length R (Six R ⧸ LinearMap.range (branchMatrix a).mulVecLin)=
      IsDiscreteValuationRing.addVal R (a 1-a 2) := by
  rw [(fixedCokernelEquiv a h).length_eq,quotient_length _ ht]

theorem fixed_determinant_order [IsDomain R] [IsDiscreteValuationRing R]
    (a : Fin 8 → R) (h : UnitAway a {1,2}) :
    IsDiscreteValuationRing.addVal R (branchMatrix a).det=
      IsDiscreteValuationRing.addVal R (a 1-a 2) := by
  rw [seven_factor_determinant]
  simp only [branchDet,IsDiscreteValuationRing.addVal_mul]
  have hu (i j : Fin 8) (hi : i ≠ j) (hk : ({i,j} : Edge) ≠ {1,2}) :
      IsDiscreteValuationRing.addVal R (a i-a j)=0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (h i j hi hk)
  rw [hu 1 0 (by decide) (by decide),hu 1 3 (by decide) (by decide),
    hu 1 4 (by decide) (by decide),hu 0 5 (by decide) (by decide),
    hu 0 6 (by decide) (by decide),hu 0 7 (by decide) (by decide)]
  simp

theorem collision_evaluation_agrees (b c : R) (h : Six R) :
    nodeFunctional b (b-c) h=nodeFunctional c (b-c) h := by
  let f := Ideal.Quotient.mk (Ideal.span {b-c})
  have he : f b=f c := by
    apply sub_eq_zero.mp
    rw [←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  change f (evaluate b h)=f (evaluate c h)
  simp only [evaluate,map_add,map_mul,map_pow,he]

theorem y_direction_retained (a : Fin 8 → R) :
    (branchMatrix a).mulVec ![0,0,0,0,0,1]=![0,0,0,0,0,1] := by
  ext i; fin_cases i <;> simp [branchMatrix,jointMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem closed_image_kernel {K : Type*} [Field K] (a : Fin 8 → K)
    (h : UnitAway a {1,2}) (hc : a 1=a 2) :
    LinearMap.range (branchMatrix a).mulVecLin=LinearMap.ker (evalLinear (a 2)) := by
  ext z
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  obtain ⟨hab,hu,hv⟩ := fixed_units a h
  obtain ⟨hFa,hFb,hGa,hGb⟩ := fixed_evaluations a
  have he := image_iff_divisible (a 0) (a 1) (a 1-a 2) (fixedU a) (fixedV a)
    (fixedF a) (fixedG a) hab hu hv hFa hFb hGa hGb z
  simpa [branchMatrix,fixedF,fixedG,hc,evalLinear,sub_self] using he

theorem closed_rank_five {K : Type*} [Field K] (a : Fin 8 → K)
    (h : UnitAway a {1,2}) (hc : a 1=a 2) : (branchMatrix a).rank=5 := by
  rw [Matrix.rank,closed_image_kernel a h hc]
  have hs : Function.Surjective (evalLinear (a 2)) := by
    intro z; exact ⟨![z,0,0,0,0,0],by simp [evalLinear,evaluate]⟩
  have hh := (evalLinear (a 2)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hh
  have h6 : Module.finrank K (Six K)=6 := by simp [Six]
  have h1 : Module.finrank K K=1 := Module.finrank_self K
  have hn : 1+Module.finrank K (LinearMap.ker (evalLinear (a 2)))=6 := by
    simpa only [h6,h1] using hh
  exact Nat.add_left_cancel (hn.trans (by decide : (6:ℕ)=1+5))
end ArithCoh.Parshin.PrymBoundary
