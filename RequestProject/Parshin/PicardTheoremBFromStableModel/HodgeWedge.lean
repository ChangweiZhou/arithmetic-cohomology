import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic

/-! The Hodge frame identity for an actual alternating map, including the
translation x=z+r. Identification with the geometric determinant line is
an additional input. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
variable {R E L : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup L] [Module R L]

theorem hodge_wedge (f : AlternatingMap R E L (Fin 3))
    (s r : R) (a b c : E) : f ![s • a,b-r • a,c]=s • f ![a,b,c] := by
  have hupdate : Function.update ![a,b,c] (1 : Fin 3) (b-r • a)=![a,b-r • a,c] := by
    ext i; fin_cases i <;> simp
  have hrepeat : f (Function.update ![a,b,c] (1 : Fin 3) a)=0 := by
    apply f.map_eq_zero_of_eq (i:=0) (j:=1)
    · simp
    · decide
  have hshift : f ![a,b-r • a,c]=f ![a,b,c] := by
    rw [← hupdate, f.map_update_sub, f.map_update_smul, hrepeat]
    simp only [smul_zero, sub_zero]
    congr 1
    ext i; fin_cases i <;> simp
  rw [f.map_vecCons_smul, hshift]
end ArithCoh.Parshin.PicardTheoremBFromStableModel
