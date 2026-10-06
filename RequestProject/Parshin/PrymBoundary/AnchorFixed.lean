module
public import RequestProject.Parshin.PrymBoundary.Fixed
public import RequestProject.Parshin.PrymBoundary.Anchor
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

theorem opposite_linear_remainder (a b : R) (r : Fin 3 → R) :
    rem₁ a b (extended (quartic b r))=cubic r a := by
  simp [rem₁,extended,quartic,cubic]
  ring

theorem anchor_remainder_units (a : Fin 8 → R) (h : UnitAway a {0,1}) :
    IsUnit (rem₁ (a 0) (a 1) (extended (fixedF a))) ∧
    IsUnit (rem₁ (a 0) (a 1) (extended (fixedG a))) := by
  simp only [fixedF,fixedG,quartic_linear_remainder,opposite_linear_remainder,cubic_factors]
  constructor
  · exact ((h 1 2 (by decide) (by decide)).mul (h 1 3 (by decide) (by decide))).mul
      (h 1 4 (by decide) (by decide))
  · exact ((h 0 5 (by decide) (by decide)).mul (h 0 6 (by decide) (by decide))).mul
      (h 0 7 (by decide) (by decide))

def anchorFixedCokernelEquiv (a : Fin 8 → R) (h : UnitAway a {0,1}) :
    (Six R ⧸ LinearMap.range (branchMatrix a).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {a 0-a 1} :=
  anchorCokernelEquiv (a 0) (a 1) (fixedF a) (fixedG a)
    (fixed_evaluations a).1 (fixed_evaluations a).2.2.2
    (anchor_remainder_units a h).1 (anchor_remainder_units a h).2

theorem anchor_fixed_length [IsDomain R] [IsDiscreteValuationRing R]
    (a : Fin 8 → R) (h : UnitAway a {0,1}) (ht : a 0-a 1 ≠ 0) :
    Module.length R (Six R ⧸ LinearMap.range (branchMatrix a).mulVecLin)=
      IsDiscreteValuationRing.addVal R (a 0-a 1) := by
  rw [(anchorFixedCokernelEquiv a h).length_eq,quotient_length _ ht]

theorem anchor_closed_image {K : Type*} [Field K] (a : Fin 8 → K)
    (h : UnitAway a {0,1}) (hc : a 0=a 1) :
    LinearMap.range (branchMatrix a).mulVecLin=LinearMap.ker (evalLinear (a 0)) := by
  ext z
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  have he := anchor_image_iff (a 0) (a 1) (fixedF a) (fixedG a)
    (fixed_evaluations a).1 (fixed_evaluations a).2.2.2
    (anchor_remainder_units a h).1 (anchor_remainder_units a h).2 z
  simpa [branchMatrix,fixedF,fixedG,hc,evalLinear,sub_self] using he

theorem anchor_closed_rank {K : Type*} [Field K] (a : Fin 8 → K)
    (h : UnitAway a {0,1}) (hc : a 0=a 1) : (branchMatrix a).rank=5 := by
  rw [Matrix.rank,anchor_closed_image a h hc]
  have hs : Function.Surjective (evalLinear (a 0)) := by
    intro z; exact ⟨![z,0,0,0,0,0],by simp [evalLinear,evaluate]⟩
  have hh := (evalLinear (a 0)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hh
  have h6 : Module.finrank K (Six K)=6 := by simp [Six]
  have h1 : Module.finrank K K=1 := Module.finrank_self K
  have hn : 1+Module.finrank K (LinearMap.ker (evalLinear (a 0)))=6 := by
    simpa only [h6,h1] using hh
  exact Nat.add_left_cancel (hn.trans (by decide : (6:ℕ)=1+5))
end ArithCoh.Parshin.PrymBoundary
