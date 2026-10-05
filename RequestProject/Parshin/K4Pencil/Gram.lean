module
public import RequestProject.Parshin.K4Pencil.Growth
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ComplexOrder BigOperators
open Matrix
namespace ArithCoh.Parshin.K4Pencil
open ArithCoh.Parshin.Ramification

theorem psi_mono {l m : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, l i ≤ m i) :
    psi l ≤ psi m := by
  have hm0 : ∀ i, 0 ≤ m i := fun i => (hl i).trans (hm i)
  have hl0 := hl 0; have hl1 := hl 1; have hl2 := hl 2
  have hl3 := hl 3; have hl4 := hl 4; have hl5 := hl 5
  have hm0' := hm0 0; have hm1 := hm0 1; have hm2 := hm0 2
  have hm3 := hm0 3; have hm4 := hm0 4; have hm5 := hm0 5
  unfold psi
  gcongr <;> first | exact hm _ | positivity

theorem psi_half_bound {L : ℝ} (hL : 0 ≤ L) {l : Fin 6 → ℝ}
    (hl : ∀ i, L/2 ≤ l i) : 2*L^3 ≤ psi l := by
  have h := psi_mono (l := fun _ => L/2) (by intro i; positivity) hl
  rw [K4_equal_width] at h
  nlinarith

def principalTwo (E : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :=
  E.submatrix ![i,j] ![i,j]

theorem diagonal_det_expansion (lam : Fin 3 → ℂ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    (diagonal lam+E).det = lam 0*lam 1*lam 2+
      lam 1*lam 2*E 0 0+lam 0*lam 2*E 1 1+lam 0*lam 1*E 2 2+
      lam 0*(principalTwo E 1 2).det+lam 1*(principalTwo E 0 2).det+
      lam 2*(principalTwo E 0 1).det+E.det := by
  simp [det_fin_three,det_fin_two,principalTwo,diagonal,Matrix.add_apply]
  <;> ring

theorem diagonal_det_mono {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {E : Matrix (Fin 3) (Fin 3) ℂ} (hE : E.PosSemidef) :
    (diagonal (fun i => (lam i:ℂ))).det.re ≤ (diagonal (fun i => (lam i:ℂ))+E).det.re := by
  have h₀ := (hE.diag_nonneg (i := 0)).1
  have h₁ := (hE.diag_nonneg (i := 1)).1
  have h₂ := (hE.diag_nonneg (i := 2)).1
  have h₁₂ := ((hE.submatrix ![1,2]).det_nonneg).1
  have h₀₂ := ((hE.submatrix ![0,2]).det_nonneg).1
  have h₀₁ := ((hE.submatrix ![0,1]).det_nonneg).1
  have hd : 0 ≤ E.det.re := hE.det_nonneg.1
  change 0 ≤ (E 0 0).re at h₀
  change 0 ≤ (E 1 1).re at h₁
  change 0 ≤ (E 2 2).re at h₂
  have hl0 := hlam 0; have hl1 := hlam 1; have hl2 := hlam 2
  rw [diagonal_det_expansion]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.mul_im,mul_zero,add_zero]
  have heq : (diagonal (fun i => (lam i:ℂ))).det.re = lam 0*lam 1*lam 2 := by
    simp [det_fin_three,diagonal]
  rw [heq]
  change lam 0*lam 1*lam 2 ≤ lam 0*lam 1*lam 2+lam 1*lam 2*(E 0 0).re+
    lam 0*lam 2*(E 1 1).re+lam 0*lam 1*(E 2 2).re+
    lam 0*(principalTwo E 1 2).det.re+lam 1*(principalTwo E 0 2).det.re+
    lam 2*(principalTwo E 0 1).det.re+E.det.re
  have : 0 ≤ lam 1*lam 2*(E 0 0).re := by positivity
  have : 0 ≤ lam 0*lam 2*(E 1 1).re := by positivity
  have : 0 ≤ lam 0*lam 1*(E 2 2).re := by positivity
  have : 0 ≤ lam 0*(principalTwo E 1 2).det.re := mul_nonneg (hlam 0) h₁₂
  have : 0 ≤ lam 1*(principalTwo E 0 2).det.re := mul_nonneg (hlam 1) h₀₂
  have : 0 ≤ lam 2*(principalTwo E 0 1).det.re := mul_nonneg (hlam 2) h₀₁
  linarith

/-- A standard spectral decomposition and a PSD remainder suffice; no
particular determinant lower bound is a hypothesis. -/
theorem gram_det_mono {Q E : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q.PosSemidef) (hE : E.PosSemidef) : Q.det.re ≤ (Q+E).det.re := by
  let V := star hQ.isHermitian.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix (Fin 3) (Fin 3) ℂ) V
  have hdiag := hQ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hp : (f E).PosSemidef := by
    change ((V : Matrix (Fin 3) (Fin 3) ℂ)*E*star (V : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef
    exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr hE
  have hd (A : Matrix (Fin 3) (Fin 3) ℂ) : (f A).det = A.det := by
    change ((V : Matrix (Fin 3) (Fin 3) ℂ)*A*star (V : Matrix (Fin 3) (Fin 3) ℂ)).det = A.det
    rw [det_mul,det_mul]
    have hv := congrArg Matrix.det (Unitary.coe_mul_star_self V)
    rw [det_mul,det_one] at hv
    simp only [Unitary.coe_star] at hv
    calc
      (V : Matrix (Fin 3) (Fin 3) ℂ).det*A.det*(star (V : Matrix (Fin 3) (Fin 3) ℂ)).det =
        ((V : Matrix (Fin 3) (Fin 3) ℂ).det*(star (V : Matrix (Fin 3) (Fin 3) ℂ)).det)*A.det := by ring
      _ = A.det := by rw [hv,one_mul]
  have h := diagonal_det_mono hQ.eigenvalues_nonneg hp
  have hdiag' : f Q = diagonal (fun i => (hQ.isHermitian.eigenvalues i:ℂ)) := hdiag
  rw [← hdiag',← map_add,hd,hd] at h
  exact h
end ArithCoh.Parshin.K4Pencil
