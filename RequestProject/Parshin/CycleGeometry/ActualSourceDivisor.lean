import RequestProject.Parshin.SourceChannelSeventeen.ShadowGroupBridge
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.RingTheory.ClassGroup
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.CycleGeometry.Divisors
open SourceChannelSeventeen
abbrev EPoint := Bridge.E.toAffine.Point
abbrev Pic := Additive (ClassGroup Bridge.E.toAffine.CoordinateRing)
def pointClass : EPoint →+ Pic := WeierstrassCurve.Affine.Point.toClass

def liftPoint (p : Shadow.Point) (hp : Shadow.onCurve p) : EPoint := by
  cases p with
  | none => exact 0
  | some p =>
    rcases p with ⟨x,y⟩
    exact .some ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp
      (by rw [WeierstrassCurve.Affine.equation_iff]; simpa [Bridge.E,Shadow.onCurve] using hp))

theorem coords_lift (p : Shadow.Point) (hp : Shadow.onCurve p) : Bridge.coords (liftPoint p hp)=p := by
  cases p <;> simp [liftPoint,Bridge.coords]

theorem affine_images_on_curve (p : ℕ × ℕ) (hp : p ∈ Shadow.displayedAffinePoints) :
    Shadow.onCurve (Shadow.image p) := by
  simp only [Shadow.displayedAffinePoints,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def infinityPoint : EPoint := liftPoint Shadow.T Shadow.shadow_on_curve.2.1
def point_0_0 : EPoint := .some (x:=0) (y:=0) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_3_21 : EPoint := .some (x:=3) (y:=21) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_3_22 : EPoint := .some (x:=3) (y:=22) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_4_10 : EPoint := .some (x:=4) (y:=10) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_5_16 : EPoint := .some (x:=5) (y:=16) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_8_5 : EPoint := .some (x:=8) (y:=5) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_8_38 : EPoint := .some (x:=8) (y:=38) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_10_12 : EPoint := .some (x:=10) (y:=12) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_11_22 : EPoint := .some (x:=11) (y:=22) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_13_11 : EPoint := .some (x:=13) (y:=11) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_17_11 : EPoint := .some (x:=17) (y:=11) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_17_32 : EPoint := .some (x:=17) (y:=32) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_18_24 : EPoint := .some (x:=18) (y:=24) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_19_35 : EPoint := .some (x:=19) (y:=35) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_22_28 : EPoint := .some (x:=22) (y:=28) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_27_19 : EPoint := .some (x:=27) (y:=19) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_28_39 : EPoint := .some (x:=28) (y:=39) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_29_21 : EPoint := .some (x:=29) (y:=21) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_29_22 : EPoint := .some (x:=29) (y:=22) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_31_20 : EPoint := .some (x:=31) (y:=20) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def point_37_26 : EPoint := .some (x:=37) (y:=26) ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Bridge.E_nonsingular).mp (by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [Bridge.E] <;> decide +kernel))
def affineImages : List EPoint := [point_18_24,point_22_28,point_22_28,point_18_24,point_29_21,point_29_21,point_31_20,point_31_20,point_3_21,point_3_21,point_3_22,point_8_5,point_8_5,point_3_22,point_10_12,point_10_12,point_29_22,point_29_22,point_0_0,point_13_11,point_13_11,point_0_0,point_19_35,point_19_35,point_11_22,point_11_22,point_17_11,point_17_11,point_37_26,point_8_38,point_8_38,point_37_26,point_5_16,point_27_19,point_27_19,point_5_16,point_4_10,point_17_32,point_17_32,point_4_10,point_28_39,point_28_39]

def projectedPoints : List EPoint := affineImages ++ [infinityPoint,infinityPoint]

theorem projected_coordinates : projectedPoints.map Bridge.coords =
    Shadow.displayedAffinePoints.map Shadow.image ++ [Shadow.T,Shadow.T] := by
  decide +kernel

theorem coords_fold (ps : List EPoint) (p : EPoint) :
    Bridge.coords (ps.foldl (·+·) p) = (ps.map Bridge.coords).foldl Shadow.add (Bridge.coords p) := by
  induction ps generalizing p with
  | nil => rfl
  | cons a ps ih => simp only [List.foldl_cons,List.map_cons,ih,Bridge.coords_add]

def projectedSum : EPoint := projectedPoints.foldl (·+·) 0

theorem actual_projected_sum : projectedSum=Bridge.S := by
  apply Bridge.coords_injective
  unfold projectedSum
  rw [coords_fold,projected_coordinates,List.foldl_append]
  exact Shadow.direct_divisor_sum

theorem infinity_point_eleven : (11:ℕ) • infinityPoint=0 := by
  apply Bridge.coords_injective
  rw [Bridge.coords_nsmul]
  change Shadow.multiple 11 Shadow.T=none
  exact Shadow.infinity_point_order.1

abbrev Divisor := FreeAbelianGroup EPoint
def classMap : Divisor →+ Pic := FreeAbelianGroup.lift pointClass
def degree : Divisor →+ ℤ := FreeAbelianGroup.lift (fun _ => 1)
def pointDivisor (p : EPoint) : Divisor := FreeAbelianGroup.of p
def fixedPointPush : Divisor := (projectedPoints.map pointDivisor).sum
/-- The displayed degree-four candidate canonical push divisor on E.
The equality pi_* K_C = 2[O]+2[T] remains to be proved geometrically. -/
def canonicalPush : Divisor := 2 • pointDivisor 0+2 • pointDivisor infinityPoint
/-- The displayed cleared divisor, without any rational division. Its
identification with the Frobenius/Poincare extraction remains geometric. -/
def clearedFrobenius : Divisor := 44 • canonicalPush-4 • fixedPointPush

theorem fixed_push_degree : degree fixedPointPush=44 := by
  simp [fixedPointPush,degree,pointDivisor,projectedPoints,affineImages,map_list_sum]

theorem canonical_push_degree : degree canonicalPush=4 := by
  simp [canonicalPush,degree,pointDivisor]

theorem cleared_degree_zero : degree clearedFrobenius=0 := by
  simp [clearedFrobenius,fixed_push_degree,canonical_push_degree]

theorem point_divisor_class (p : EPoint) : classMap (pointDivisor p)=pointClass p := by
  simp [classMap,pointDivisor]

theorem fold_class (ps : List EPoint) (p : EPoint) :
    pointClass (ps.foldl (·+·) p)=pointClass p+(ps.map pointClass).sum := by
  induction ps generalizing p with
  | nil => simp
  | cons a ps ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,map_add]; abel

theorem fixed_push_class : classMap fixedPointPush=pointClass Bridge.S := by
  have h := fold_class projectedPoints 0
  simp only [map_zero,zero_add] at h
  have hf : (⇑classMap ∘ pointDivisor)=⇑pointClass := by funext p; exact point_divisor_class p
  calc
    classMap fixedPointPush=(projectedPoints.map pointClass).sum := by
      rw [fixedPointPush,map_list_sum,List.map_map,hf]
    _=pointClass projectedSum := h.symm
    _=pointClass Bridge.S := congrArg pointClass actual_projected_sum

theorem cleared_frobenius_class : classMap clearedFrobenius= -((4:ℕ) • pointClass Bridge.S) := by
  have hT : (11:ℕ) • pointClass infinityPoint=0 := by rw [← map_nsmul,infinity_point_eleven,map_zero]
  have h88 : (44:ℕ) • ((2:ℕ) • pointClass infinityPoint)=0 := by
    calc
      (44:ℕ) • ((2:ℕ) • pointClass infinityPoint)=(8:ℕ) • ((11:ℕ) • pointClass infinityPoint) := by simp [smul_smul]
      _=0 := by rw [hT,smul_zero]
  simp only [clearedFrobenius,map_sub,map_nsmul,canonicalPush,map_add,
    point_divisor_class,map_zero,smul_zero,zero_add,fixed_push_class,h88,zero_sub]


end ArithCoh.Parshin.CycleGeometry.Divisors
