import RequestProject.Parshin.IterationFourteen.HodgeBlock
import RequestProject.Parshin.PrymBoundaryAnalytic.CollarLogRadius
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.IterationFourteen
open IterationThirteen PrymBoundaryAnalytic

/-- The coefficient is obtained from an actual finite Laurent-cylinder
integral. Identification with a collar in a global curve is separate. -/
theorem actual_residue_energy_limit {N : ℕ} {w : ℂ} (hw : w^2= -3)
    (f g : Fin N → ℂ) :
    Tendsto (fun rho : ℝ => collarEnergy (branchCoefficient w) f g (-Real.log rho)-
      (2*Real.pi/75)*(-Real.log rho)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*∑ n : Fin N,
        (Complex.normSq (f n)+Complex.normSq (g n))/(n.val+1))) := by
  have h := collarEnergy_regular_limit (branchCoefficient w) f g
  have he : (fun rho : ℝ => collarEnergy (branchCoefficient w) f g (-Real.log rho)-
      2*Real.pi*(-Real.log rho)*Complex.normSq (branchCoefficient w)) =
    (fun rho : ℝ => collarEnergy (branchCoefficient w) f g (-Real.log rho)-
      (2*Real.pi/75)*(-Real.log rho)) := by
    funext rho
    rw [branchCoefficient_normSq hw]
    ring
  rwa [he] at h

theorem actual_pure_residue_energy {w : ℂ} (hw : w^2= -3) (L : ℝ) :
    collarEnergy (branchCoefficient w) (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0) L=
      (2*Real.pi/75)*L := by
  rw [collarEnergy_exact,branchCoefficient_normSq hw]
  simp
  ring

theorem log_radius_unit_change (a rho k : ℝ) (ha : 0<a) (hr : 0<rho) :
    k*(-Real.log (a*rho))-k*(-Real.log rho)= -k*Real.log a := by
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hr)]
  ring

def singularGram (L k : ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![((k*L:ℝ):ℂ),0,0]+B
def regularMinor (B : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  B 1 1*B 2 2-B 1 2*B 2 1

theorem singularGram_det (L k : ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (singularGram L k B).det=(k*L:ℝ)*regularMinor B+B.det := by
  simp [singularGram,regularMinor,Matrix.det_fin_three,Matrix.diagonal,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

/-- Convergent regular Gram entries suffice for a leading ratio. They do
not by themselves give a bounded determinant remainder. -/
theorem singularGram_det_ratio {A : Type*} {l : Filter A}
    (L : A → ℝ) (k : ℝ) (B : A → Matrix (Fin 3) (Fin 3) ℂ)
    (B0 : Matrix (Fin 3) (Fin 3) ℂ)
    (hL : Tendsto L l atTop) (hB : Tendsto B l (𝓝 B0)) :
    Tendsto (fun a => (singularGram (L a) k (B a)).det/(L a:ℂ)) l
      (𝓝 ((k:ℂ)*regularMinor B0)) := by
  have hi : Tendsto (fun a => (L a)⁻¹) l (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp hL
  have hic : Tendsto (fun a => (((L a)⁻¹:ℝ):ℂ)) l (𝓝 (0:ℂ)) := hi.ofReal
  have hm : Tendsto (fun a => regularMinor (B a)) l (𝓝 (regularMinor B0)) := by
    unfold regularMinor
    exact ((hB.apply_nhds 1).apply_nhds 1).mul ((hB.apply_nhds 2).apply_nhds 2) |>.sub
      (((hB.apply_nhds 1).apply_nhds 2).mul ((hB.apply_nhds 2).apply_nhds 1))
  have hd : Tendsto (fun a => (B a).det) l (𝓝 B0.det) :=
    (continuous_id.matrix_det.tendsto B0).comp hB
  have ht := ((tendsto_const_nhds (x:=(k:ℂ))).mul hm).add (hd.mul hic)
  have he : (fun a => (singularGram (L a) k (B a)).det/(L a:ℂ)) =ᶠ[l]
    (fun a => (k:ℂ)*regularMinor (B a)+(B a).det*((L a)⁻¹:ℝ)) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with a ha
    have hn : (L a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
    rw [singularGram_det]
    push_cast
    field_simp
  have ht' : Tendsto (fun a => (k:ℂ)*regularMinor (B a)+(B a).det*((L a)⁻¹:ℝ))
      l (𝓝 ((k:ℂ)*regularMinor B0)) := by simpa using ht
  exact ht'.congr' he.symm

/-- Exact algebraic obstruction to strengthening convergence to O(1):
a regular block perturbation of size e creates a term k*L*e. -/
theorem regular_block_error (L k a b e : ℝ) :
    (singularGram L k (Matrix.diagonal ![(0:ℂ),((a+e:ℝ):ℂ),((b:ℝ):ℂ)])).det-
      (k*a*b*L:ℝ)=(k*b*L*e:ℝ) := by
  rw [singularGram_det]
  simp [regularMinor,Matrix.det_diagonal,Fin.prod_univ_succ]
  push_cast
  ring

end ArithCoh.Parshin.IterationFourteen
