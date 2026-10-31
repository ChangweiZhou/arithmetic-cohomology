import RequestProject.Siegel.SiegelGamma

/-! # Holomorphy of the Siegel action

* `siegelAct_differentiableAt`: `Z ↦ (AZ + B)(CZ + D)⁻¹` is holomorphic (coordinates
  `Fin g → Fin g → ℂ`) wherever `det (CZ + D) ≠ 0` (inverse via the adjugate);
* `SiegelHolo f`: `DifferentiableOn ℂ f 𝔥_g` in those coordinates (the consumer's notion;
  `𝔥_g` is not open there, so this is within-differentiability);
* `SiegelHolo.comp`: stable under real symplectic substitutions.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type} [Fintype n]
  [DecidableEq n]

theorem siegel_differentiableAt_prod {ι : Type} (s : Finset ι) (u : ι → E → ℂ) {x : E}
    (h : ∀ i, DifferentiableAt ℂ (u i) x) :
    DifferentiableAt ℂ (fun t => ∏ i ∈ s, u i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

theorem siegel_differentiableAt_det {A : E → Matrix n n ℂ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) x) :
    DifferentiableAt ℂ (fun t => (A t).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum (fun σ _ => ?_)
  simp only [Units.smul_def]
  refine DifferentiableAt.const_smul ?_ _
  exact siegel_differentiableAt_prod _ (fun i t => A t (σ i) i) (fun i => hA _ _)

theorem siegel_differentiableAt_inv {A : E → Matrix n n ℂ} {x : E}
    (hA : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) x) (hdet : (A x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun t => (A t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine DifferentiableAt.mul ((siegel_differentiableAt_det hA).inv hdet) ?_
  simp only [Matrix.adjugate_apply]
  refine siegel_differentiableAt_det (fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hA k l

end Diff

/-- Entries of the coordinates. -/
theorem siegel_differentiableAt_entry (i j : Fin g) (Z : Fin g → Fin g → ℂ) :
    DifferentiableAt ℂ (fun X : Fin g → Fin g → ℂ => X i j) Z := by
  fun_prop

/-- **The Siegel action is holomorphic** where `CZ + D` is invertible. -/
theorem siegelAct_differentiableAt (P : SiegelMat g) {Z : Fin g → Fin g → ℂ}
    (hdet : (siegelDen P Z).det ≠ 0) :
    DifferentiableAt ℂ (fun X : Fin g → Fin g → ℂ => (siegelAct P X : Fin g → Fin g → ℂ)) Z := by
  have hnum : ∀ i j, DifferentiableAt ℂ (fun X : Fin g → Fin g → ℂ => siegelNum P X i j) Z := by
    intro i j
    simp only [siegelNum, Matrix.add_apply, Matrix.mul_apply]
    exact (DifferentiableAt.fun_sum fun k _ =>
      (differentiableAt_const _).mul (siegel_differentiableAt_entry k j Z)).add
        (differentiableAt_const _)
  have hden : ∀ i j, DifferentiableAt ℂ (fun X : Fin g → Fin g → ℂ => siegelDen P X i j) Z := by
    intro i j
    simp only [siegelDen, Matrix.add_apply, Matrix.mul_apply]
    exact (DifferentiableAt.fun_sum fun k _ =>
      (differentiableAt_const _).mul (siegel_differentiableAt_entry k j Z)).add
        (differentiableAt_const _)
  rw [differentiableAt_pi]; intro i
  rw [differentiableAt_pi]; intro j
  simp only [siegelAct, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hnum i k).mul
    (siegel_differentiableAt_inv (A := fun X : Fin g → Fin g → ℂ => siegelDen P X) hden hdet k j)

/-- Holomorphy on `𝔥_g` in the coordinates `Fin g → Fin g → ℂ` (the consumer's notion). -/
def SiegelHolo (f : (Fin g → Fin g → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (siegelSpace g : Set (Fin g → Fin g → ℂ))

theorem SiegelHolo.comp {f : (Fin g → Fin g → ℂ) → ℂ} (hf : SiegelHolo f) {P : SiegelMat g}
    (hP : P ∈ symplecticGroup (Fin g) ℝ) : SiegelHolo (fun Z => f (siegelAct P Z)) := by
  intro Z hZ
  exact (hf _ (siegelAct_mem hP hZ)).comp Z
    (siegelAct_differentiableAt P (siegelDen_det_ne_zero hP hZ)).differentiableWithinAt
    (fun X hX => siegelAct_mem hP hX)

end ArithCoh.Siegel
