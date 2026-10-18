import RequestProject.Parshin.DepthTwoKZero.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
def MtoT : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then (-1) else (-1))) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then (-1) else (if i.val<5 then 0 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-1) else 2)) else (if i.val<4 then (-2) else (if i.val<5 then 1 else 0)))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 1)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-1) else 2)) else (if i.val<4 then (-1) else (if i.val<5 then 0 else (-1))))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else (-2))) else (if i.val<4 then 2 else (if i.val<5 then 0 else (-1)))))))))
def TtoM : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 3 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 1)))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 1)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 0))))))))
def GtoTp : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then (-1) else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else (-1))) else (if i.val<4 then (-1) else (if i.val<5 then 0 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 2)) else (if i.val<4 then 0 else (if i.val<5 then (-1) else (-1))))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 0)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 2))))))))
def TptoG : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 4 else 2)) else (if i.val<4 then 3 else (if i.val<5 then 2 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-1) else 0)) else (if i.val<4 then (-1) else (if i.val<5 then 0 else 0)))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 0)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-2) else (-1))) else (if i.val<4 then (-2) else (if i.val<5 then (-1) else 0))))))))
def GtoT : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else (-4))) else (if i.val<4 then 3 else (if i.val<5 then 0 else (-2))))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 4 else (-6))) else (if i.val<4 then 5 else (if i.val<5 then (-1) else (-2))))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-4) else 8)) else (if i.val<4 then (-7) else (if i.val<5 then 2 else (-2))))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 4)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-4) else 8)) else (if i.val<4 then (-7) else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 4 else (-8))) else (if i.val<4 then 8 else (if i.val<5 then 0 else (-4)))))))))
def GtoKernel : Matrix (Fin 6) (Fin 3) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<1 then 0 else (if i.val<2 then (-1) else 1))) else (if i.val<2 then (fun i => (if i.val<1 then 1 else (if i.val<2 then (-2) else 2))) else (fun i => (if i.val<1 then (-1) else (if i.val<2 then 3 else (-4)))))) else (if i.val<4 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 1))) else (if i.val<5 then (fun i => (if i.val<1 then (-1) else (if i.val<2 then 2 else (-3)))) else (fun i => (if i.val<1 then 1 else (if i.val<2 then (-2) else 3)))))))
def targetZ : Matrix (Fin 6) (Fin 6) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 2 else (if i.val<5 then 2 else 1)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 1)))))) else (if i.val<4 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 1)))) else (if i.val<5 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then (-1) else 0)) else (if i.val<4 then (-1) else (if i.val<5 then (-1) else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))))
def targetC : Matrix (Fin 3) (Fin 6) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 2)) else (if i.val<4 then 3 else (if i.val<5 then 2 else 1)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 3 else (if i.val<5 then 1 else 0)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 1 else (if i.val<5 then 0 else 0)))))))
def Kstar : Matrix (Fin 6) (Fin 3) ℚ := (fun i => (if i.val<3 then (if i.val<1 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))) else (if i.val<2 then (fun i => (if i.val<1 then 1 else (if i.val<2 then 0 else 0))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 0))))) else (if i.val<4 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 2))) else (if i.val<5 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 0))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 1)))))))
def Ar : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then 1 else (if i.val<2 then 0 else (-1/2)))) else (if i.val<2 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else (-1/2)))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else (1/2)))))))
def Ai : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))) else (if i.val<2 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))))))
def Br : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then (1/8) else (if i.val<2 then (1/4) else 0))) else (if i.val<2 then (fun i => (if i.val<1 then (1/4) else (if i.val<2 then (5/8) else 0))) else (fun i => (if i.val<1 then (3/8) else (if i.val<2 then (3/8) else (3/4)))))))
def Bi : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then (1/8) else (if i.val<2 then 0 else 0))) else (if i.val<2 then (fun i => (if i.val<1 then 0 else (if i.val<2 then (1/8) else 0))) else (fun i => (if i.val<1 then (1/8) else (if i.val<2 then (1/8) else (1/4)))))))
def inverseAr : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then 1 else (if i.val<2 then 0 else 1))) else (if i.val<2 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 1))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 2))))))
def inverseAi : Matrix (Fin 3) (Fin 3) ℚ := (fun i => (if i.val<1 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))) else (if i.val<2 then (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))) else (fun i => (if i.val<1 then 0 else (if i.val<2 then 0 else 0))))))
theorem source_basis_change : sourceBasis*MtoT=T ∧ T*TtoM=sourceBasis ∧
 MtoT*TtoM=1 ∧ TtoM*MtoT=1 := by decide +kernel
theorem target_basis_change : targetBasis*GtoTp=targetSymplectic ∧ targetSymplectic*TptoG=targetBasis ∧
 GtoTp*TptoG=1 ∧ TptoG*GtoTp=1 := by decide +kernel
theorem target_contains_source_and_kernel : targetBasis*GtoT=T ∧ targetBasis*GtoKernel=(1/4:ℚ) • (T*Kstar) := by decide +kernel
theorem source_kernel_contains_target : T*targetZ+(1/4:ℚ) • (T*Kstar*targetC)=targetBasis := by decide +kernel
theorem MtoT_integral : ∀ i j, (MtoT i j).den=1 := by decide +kernel
theorem TtoM_integral : ∀ i j, (TtoM i j).den=1 := by decide +kernel
theorem GtoTp_integral : ∀ i j, (GtoTp i j).den=1 := by decide +kernel
theorem TptoG_integral : ∀ i j, (TptoG i j).den=1 := by decide +kernel
theorem GtoT_integral : ∀ i j, (GtoT i j).den=1 := by decide +kernel
theorem GtoKernel_integral : ∀ i j, (GtoKernel i j).den=1 := by decide +kernel
theorem targetZ_integral : ∀ i j, (targetZ i j).den=1 := by decide +kernel
theorem targetC_integral : ∀ i j, (targetC i j).den=1 := by decide +kernel
theorem A_inverse : Ar*inverseAr-Ai*inverseAi=1 ∧ Ar*inverseAi+Ai*inverseAr=0 := by decide +kernel
theorem normalized_period : Ar*X-Ai*Y=(8:ℚ) • Br ∧ Ar*Y+Ai*X=(8:ℚ) • Bi := by decide +kernel

theorem positive_lower_form (x y z : ℝ) (h : x≠0 ∨ y≠0 ∨ z≠0) :
 0<3*x^2+4*x*y+8*x*z+3*y^2+8*y*z+7*z^2 := by
 have hid : 3*x^2+4*x*y+8*x*z+3*y^2+8*y*z+7*z^2=
 3*(x+2/3*y+4/3*z)^2+5/3*(y+4/5*z)^2+3/5*z^2 := by ring
 have h1 := sq_nonneg (x+2/3*y+4/3*z)
 have h2 := sq_nonneg (y+4/5*z)
 have h3 := sq_nonneg z
 by_contra hn
 have hz2 : z^2=0 := by nlinarith
 have hz := sq_eq_zero_iff.mp hz2
 have hy2 : (y+4/5*z)^2=0 := by nlinarith
 have hy := sq_eq_zero_iff.mp hy2
 rw [hz] at hy
 norm_num at hy
 have hx2 : (x+2/3*y+4/3*z)^2=0 := by nlinarith
 have hx := sq_eq_zero_iff.mp hx2
 rw [hy,hz] at hx
 norm_num at hx
 exact h.elim (fun hh => hh hx) (fun hh => hh.elim (fun hh => hh hy) (fun hh => hh hz))
end ArithCoh.Parshin.DepthTwoKZero
