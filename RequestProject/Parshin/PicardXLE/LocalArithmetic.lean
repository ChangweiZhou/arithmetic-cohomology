import RequestProject.Parshin.PicardXLE.Frame
import RequestProject.Parshin.PicardXLE.UnitCubes

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLE
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Unit property of the explicitly computed candidate discriminant factor.
No ternary discriminant transformation theorem is assumed or asserted here. -/
theorem discriminant_factor_unit (t : ℤ_[3]) (ht : IsUnit t) :
    IsUnit (256*t^3-27) := by
  apply PadicInt.isUnit_iff.mpr
  have h256 : ‖(256:ℤ_[3])‖=1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hn : ‖256*t^3‖=1 := by
    rw [norm_mul,norm_pow,h256,PadicInt.isUnit_iff.mp ht]
    norm_num
  have h27 : ‖(-27:ℤ_[3])‖<1 := by
    rw [norm_neg]
    exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide)
  have he := PadicInt.norm_add_eq_max_of_ne
    (show ‖256*t^3‖≠‖(-27:ℤ_[3])‖ by rw [hn];exact h27.ne.symm)
  rw [hn,max_eq_left h27.le] at he
  simpa only [sub_eq_add_neg] using he

/-- Exact norm of the actual coefficient transition. It becomes a Hodge
index only after the geometric adjunction/lattice identification. -/
theorem determinant_norm {K : Type*} [NormedField K] (l a : K) (hl : l^8=3) :
    ‖(frameMatrix l a).det‖=‖(3:K)‖^2 := by
  rw [frame_determinant_nine l a hl]
  have h9 : (9:K)=3^2 := by ring
  rw [h9,norm_pow]

end ArithCoh.Parshin.PicardXLE
