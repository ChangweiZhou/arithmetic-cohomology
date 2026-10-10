import RequestProject.Parshin.CorrelatedWedge.Scaling
import RequestProject.Parshin.UnitCentre.Algebra

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators ComplexConjugate
namespace ArithCoh.Parshin.CorrelatedWedge

def gridX : Fin 12→ℂ := ![1,1,1,Complex.I,Complex.I,Complex.I,-1,-1,-1,-Complex.I,-Complex.I,-Complex.I]
def gridB (r : ℂ) : Fin 12→ℂ := ![0,1,r,0,1,r,0,1,r,0,1,r]
def grid1 (r : ℂ) : Matrix (Fin 12) (Fin 3) ℂ := fun i => ![1,gridX i,gridB r i]
def grid2 (r : ℂ) : Matrix (Fin 12) (Fin 6) ℂ := fun i =>
  ![1,gridX i,(gridX i)^2,gridB r i,gridB r i*gridX i,(gridB r i)^2]
def gram1 (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![12,0,4*(1+r);0,12,0;4*(2-r),0,8]
def gram2 (r : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![12,0,0,4*(1+r),0,4*r;
     0,12,0,0,4*(1+r),0;
     0,0,12,0,0,0;
     4*(2-r),0,0,8,0,4*(1+r);
     0,4*(2-r),0,0,8,0;
     4*(1-r),0,0,4*(2-r),0,8]

lemma grid1_gram (r : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) :
    (grid1 r).conjTranspose*grid1 r=gram1 r := by
  have hp := UnitCentre.root_powers r hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grid1,gridX,gridB,gram1,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,hc,star_add,star_mul,star_neg,star_pow,Complex.star_def] <;>
    (try simp only [←Complex.star_def,hc]) <;> ring_nf <;>
    (try simp only [Complex.I_sq,hp.1,hp.2.1,hp.2.2.1]) <;> ring

lemma grid2_gram (r : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) :
    (grid2 r).conjTranspose*grid2 r=gram2 r := by
  have hp := UnitCentre.root_powers r hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grid2,gridX,gridB,gram2,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,hc,star_add,star_mul,star_neg,star_pow,Complex.star_def] <;>
    (try simp only [←Complex.star_def,hc]) <;> ring_nf <;>
    (try simp only [Complex.I_sq,hp.1,hp.2.1,hp.2.2.1]) <;> ring

lemma gram1_det (r : ℂ) (hr : r^2-r+1=0) : (gram1 r).det=576 := by
  simp [gram1,Matrix.det_fin_three]
  linear_combination 192*hr
lemma gram2_det (r : ℂ) (hr : r^2-r+1=0) : (gram2 r).det=36864 := by
  simp [gram2,Matrix.det_succ_row_zero (n := 5),Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3),Fin.succAbove,Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range,Finset.sum_range_succ]
  linear_combination (24576*r^2-24576*r+110592)*hr

/-- A unit complex rotation changes the quartic grid but not its Gram determinant. -/
def rotate1 (q : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1,q,1]
def rotate2 (q : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal ![1,q,q^2,1,q,1]
lemma rotate1_det (q : ℂ) : (rotate1 q).det=q := by
  simp [rotate1,Matrix.det_diagonal,Fin.prod_univ_succ]
lemma rotate2_det (q : ℂ) : (rotate2 q).det=q^4 := by
  simp [rotate2,Matrix.det_diagonal,Fin.prod_univ_succ]
  ring

/-- Normalization by sqrt(2) and 2, in the stated unweighted monomial frames. -/
def limit1 (r q : ℂ) : Matrix (Fin 12) (Fin 3) ℂ :=
  grid1 r*rotate1 q*Matrix.diagonal (fun _ => ((Real.sqrt 2:ℝ):ℂ)⁻¹)
def limit2 (r q : ℂ) : Matrix (Fin 12) (Fin 6) ℂ :=
  grid2 r*rotate2 q*Matrix.diagonal (fun _ => (2:ℂ)⁻¹)

lemma grid1_mass (r : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) :
    CompactPlucker.packetMass (grid1 r)=576 := by
  rw [←packet_gram,grid1_gram r hr hc,gram1_det r hr]
  norm_num
lemma grid2_mass (r : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) :
    CompactPlucker.packetMass (grid2 r)=36864 := by
  rw [←packet_gram,grid2_gram r hr hc,gram2_det r hr]
  norm_num

lemma limit1_mass (r q : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) (hq : ‖q‖=1) :
    CompactPlucker.packetMass (limit1 r q)=72 := by
  unfold limit1
  rw [packet_mass_mul,packet_mass_mul,rotate1_det,hq,grid1_mass r hr hc]
  simp [Matrix.det_diagonal,Fin.prod_univ_succ,norm_mul,norm_inv,norm_pow]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : (Real.sqrt 2)^6=8 := by
    calc _ = ((Real.sqrt 2)^2)^3 := by ring
         _ = 8 := by rw [hs]; norm_num
  field_simp
  norm_num [abs_of_nonneg (Real.sqrt_nonneg 2),hs6]
lemma limit2_mass (r q : ℂ) (hr : r^2-r+1=0) (hc : star r=1-r) (hq : ‖q‖=1) :
    CompactPlucker.packetMass (limit2 r q)=9 := by
  unfold limit2
  rw [packet_mass_mul,packet_mass_mul,rotate2_det,norm_pow,hq,grid2_mass r hr hc]
  norm_num [Matrix.det_diagonal,Fin.prod_univ_succ,norm_mul,norm_inv,norm_pow]
end ArithCoh.Parshin.CorrelatedWedge
