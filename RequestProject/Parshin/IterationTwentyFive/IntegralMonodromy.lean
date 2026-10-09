import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import RequestProject.Parshin.IterationTwentyFour.IntegralCycles

/-! Actual integer matrix cokernels. Identifying this quotient with a geometric
Neron component group is an explicit separate equivalence, never an axiom. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFive

variable {I : Type*} [Fintype I] [DecidableEq I]

def integralCokernel (A : Matrix I I ℤ) :=
  (I → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)

theorem integer_matrix_injective (A : Matrix I I ℤ) (hA : A.det≠0) :
    Function.Injective (Matrix.toLin' A) := by
  intro x y hxy
  have h := congrArg (fun z => A.adjugate.mulVec z) hxy
  change A.adjugate.mulVec (A.mulVec x) = A.adjugate.mulVec (A.mulVec y) at h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  funext i
  have hi := congrFun h i
  change A.det*x i=A.det*y i at hi
  exact mul_left_cancel₀ hA hi

theorem integralCokernel_card (A : Matrix I I ℤ) (hA : A.det≠0) :
    Nat.card (integralCokernel A) = A.det.natAbs := by
  let f := Matrix.toLin' A
  let e := LinearEquiv.ofInjective f (integer_matrix_injective A hA)
  have h := Submodule.natAbs_det_equiv (LinearMap.range f) e
  have he : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : (I → ℤ) →+ LinearMap.range f) = f := by
    ext x i
    rfl
  rw [he] at h
  simpa [f,integralCokernel,LinearMap.det_toLin'] using h.symm

def integerCycleGram (k : Fin 5) (n : Fin 6 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  IterationTwentyFour.integerCycles k * Matrix.diagonal n *
    (IterationTwentyFour.integerCycles k).transpose

open IterationTwentyFour

def maximalCotrees (k : Fin 5) : Finset (Finset (Fin 6)) :=
  ![cotrees1,cotrees2,cotrees3,cotrees4,cotrees5] k

theorem integerCycleGram_det_packet (k : Fin 5) (n : Fin 6 → ℤ) :
    ((integerCycleGram k n).det : ℝ) = packet (maximalCotrees k) (fun e => (n e:ℝ)) := by
  have hmap : (integerCycleGram k n).map (Int.castRingHom ℝ) =
      cycleGram ((integerCycles k).map (Int.castRingHom ℝ)) (fun e => (n e:ℝ)) := by
    ext i j
    simp [integerCycleGram,cycleGram,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul]
  have hd := congrArg Matrix.det hmap
  change ((integerCycleGram k n).map (fun z : ℤ => (z:ℝ))).det = _ at hd
  rw [← Int.cast_det] at hd
  change ((integerCycleGram k n).det : ℝ) = _ at hd
  rw [hd]
  have hc1 : (integerCycles 0).map (fun z : ℤ => (z:ℝ)) = cycles1 := integerCycles1_real
  have hc2 : (integerCycles 1).map (fun z : ℤ => (z:ℝ)) = cycles2 := integerCycles2_real
  have hc3 : (integerCycles 2).map (fun z : ℤ => (z:ℝ)) = cycles3 := integerCycles3_real
  have hc4 : (integerCycles 3).map (fun z : ℤ => (z:ℝ)) = cycles4 := integerCycles4_real
  have hc5 : (integerCycles 4).map (fun z : ℤ => (z:ℝ)) = cycles5 := integerCycles5_real
  fin_cases k <;>
    simp [maximalCotrees,hc1,hc2,hc3,hc4,hc5,cycleGram1_det,cycleGram2_det,
      cycleGram3_det,cycleGram4_det,cycleGram5_det]

theorem integerCycleGram_det_positive (k : Fin 5) (n : Fin 6 → ℤ)
    (hn : ∀ e,0<n e) : 0 < (integerCycleGram k n).det := by
  have hnonempty : (maximalCotrees k).Nonempty := by
    fin_cases k <;> simp [maximalCotrees,cotrees1_nonempty,cotrees2_nonempty,
      cotrees3_nonempty,cotrees4_nonempty,cotrees5_nonempty]
  have hp : 0 < ((integerCycleGram k n).det:ℝ) := by
    rw [integerCycleGram_det_packet]
    exact packet_positive hnonempty (fun e => by exact_mod_cast hn e)
  exact_mod_cast hp

theorem integerCycleGram_card_packet (k : Fin 5) (n : Fin 6 → ℤ)
    (hn : ∀ e,0<n e) :
    (Nat.card (integralCokernel (integerCycleGram k n)):ℝ) =
      packet (maximalCotrees k) (fun e => (n e:ℝ)) := by
  rw [integralCokernel_card _ (integerCycleGram_det_positive k n hn).ne']
  rw [Nat.cast_natAbs,abs_of_pos (by exact_mod_cast integerCycleGram_det_positive k n hn)]
  exact integerCycleGram_det_packet k n

/-- The actual quotient is constructed even when the geometric identification
has not yet been realized. -/
theorem integerCycleGram_cokernel_card (k : Fin 5) (n : Fin 6 → ℤ)
    (h : (integerCycleGram k n).det≠0) :
    Nat.card (integralCokernel (integerCycleGram k n)) = (integerCycleGram k n).det.natAbs :=
  integralCokernel_card _ h

/-- External geometric comparison must supply an equivalence of groups/types;
no equality of their orders is included among the hypotheses. -/
theorem componentGroup_card_of_equiv (A : Matrix I I ℤ) (hA : A.det≠0)
    (Phi : Type*) (comparison : Phi ≃ integralCokernel A) :
    Nat.card Phi = A.det.natAbs := by
  rw [Nat.card_congr comparison, integralCokernel_card A hA]

end ArithCoh.Parshin.IterationTwentyFive
