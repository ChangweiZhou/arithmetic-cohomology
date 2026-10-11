import RequestProject.Parshin.PicardXLD.MainCoverBasis
import RequestProject.Parshin.PicardXLD.MainNormalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLD
open ArithCoh.Parshin.FermatTameNormalization
variable {k : Type*} [Field k]

def mainBaseUnit (z H a : kˣ) : (MainCover (z:k) (H:k))ˣ :=
  Units.map (algebraMap k (MainCover (z:k) (H:k))).toMonoidHom a

/-- y is produced inside the actual cover algebra; its defining relations
are conclusions, not inputs specifying a desired Hodge basis. -/
def mainYUnit (z H : kˣ) : (MainCover (z:k) (H:k))ˣ :=
  mainRootUnit z H^2*(mainBaseUnit z H H)⁻¹

theorem main_cover_equations (z H : kˣ) :
    (mainRootUnit z H:MainCover (z:k) (H:k))^3=
      algebraMap k _ (z:k)*(algebraMap k _ (H:k))^2 ∧
    (mainYUnit z H:MainCover (z:k) (H:k))*algebraMap k _ (H:k)=
      (mainRootUnit z H:MainCover (z:k) (H:k))^2 := by
  constructor
  · rw [mainRootUnit_spec,kummerRoot_pow,map_mul,map_pow]
  · have h : mainYUnit z H*mainBaseUnit z H H=mainRootUnit z H^2 := by
      dsimp [mainYUnit];group
    exact congrArg (fun a : (MainCover (z:k) (H:k))ˣ=>(a:MainCover (z:k) (H:k))) h

theorem main_cover_square (z H : kˣ) :
    (mainYUnit z H:MainCover (z:k) (H:k))^2=
      algebraMap k _ (z:k)*(mainRootUnit z H:MainCover (z:k) (H:k)) := by
  have he := main_cover_equations z H
  exact main_square_relation _ _ _ (mainBaseUnit z H H) he.1 he.2

/-- The original main coefficient functions agree with the independent
coefficient pair in the constructed cover algebra. -/
theorem main_cover_coefficient_identification (z H : kˣ) :
    algebraMap k (MainCover (z:k) (H:k)) (z:k)*
      (↑((mainYUnit z H)⁻¹):MainCover (z:k) (H:k))^2=mainCoefficients z H 0 ∧
    (↑((mainYUnit z H)⁻¹):MainCover (z:k) (H:k))=mainCoefficients z H 1 := by
  have hsq : mainYUnit z H^2=mainBaseUnit z H z*mainRootUnit z H := by
    apply Units.ext
    exact main_cover_square z H
  have hfirst : mainBaseUnit z H z*((mainYUnit z H)⁻¹)^2=(mainRootUnit z H)⁻¹ := by
    rw [inv_pow,hsq,mul_inv_rev]
    simp [mul_comm,mul_left_comm,mul_assoc]
  have hsecond : (mainYUnit z H)⁻¹=mainBaseUnit z H H*((mainRootUnit z H)⁻¹)^2 := by
    simp [mainYUnit,mul_inv_rev,inv_pow]
  constructor
  · exact congrArg (fun a : (MainCover (z:k) (H:k))ˣ=>(a:MainCover (z:k) (H:k))) hfirst
  · exact congrArg (fun a : (MainCover (z:k) (H:k))ˣ=>(a:MainCover (z:k) (H:k))) hsecond

end ArithCoh.Parshin.PicardXLD
