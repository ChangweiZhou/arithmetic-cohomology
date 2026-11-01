module

public import RequestProject.Jorgenson.ForwardSquareThetaFEPairCore

/-! Uncompiled actual square-theta completed Mellin function. Its entire
regular part, reciprocity and pole residues are produced from the actual
Gaussian functional-equation pair. No Laurent constant is prescribed. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

def squareCompletedMellin₀ : ℂ → ℂ := squareThetaFEPair.Λ₀

def squareCompletedMellin : ℂ → ℂ := squareThetaFEPair.Λ

theorem squareThetaFEPair_symm : squareThetaFEPair.symm = squareThetaFEPair := by
  unfold squareThetaFEPair WeakFEPair.symm
  congr 1 <;> simp

theorem squareCompletedMellin₀_differentiable :
    Differentiable ℂ squareCompletedMellin₀ := squareThetaFEPair.differentiable_Λ₀

theorem squareCompletedMellin_eq (s : ℂ) :
    squareCompletedMellin s = squareCompletedMellin₀ s - 1 / s - 1 / (1 - s) := by
  simp [squareCompletedMellin, squareCompletedMellin₀, WeakFEPair.Λ, squareThetaFEPair]

theorem squareCompletedMellin_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t => squareThetaComplex t - 1) s (squareCompletedMellin s) :=
  squareThetaFEPair.hasMellin hs

theorem squareCompletedMellin₀_functional_equation (s : ℂ) :
    squareCompletedMellin₀ (1 - s) = squareCompletedMellin₀ s := by
  have h := squareThetaFEPair.functional_equation₀ s
  rw [squareThetaFEPair_symm] at h
  simpa only [squareThetaFEPair, Complex.ofReal_one, one_smul] using h

theorem squareCompletedMellin_functional_equation (s : ℂ) :
    squareCompletedMellin (1 - s) = squareCompletedMellin s := by
  have h := squareThetaFEPair.functional_equation s
  rw [squareThetaFEPair_symm] at h
  simpa only [squareThetaFEPair, Complex.ofReal_one, one_smul] using h

theorem squareCompletedMellin_differentiableAt {s : ℂ} (hs : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ squareCompletedMellin s :=
  squareThetaFEPair.differentiableAt_Λ (Or.inl hs) (Or.inl (by simpa [squareThetaFEPair] using hs1))

theorem squareCompletedMellin_residue_one :
    Tendsto (fun s : ℂ => (s - 1) * squareCompletedMellin s) (𝓝[≠] 1) (𝓝 1) := by
  simpa only [squareThetaFEPair, Complex.ofReal_one, smul_eq_mul, one_mul] using
    squareThetaFEPair.Λ_residue_k

theorem squareCompletedMellin_residue_zero :
    Tendsto (fun s : ℂ => s * squareCompletedMellin s) (𝓝[≠] 0) (𝓝 (-1)) := by
  simpa only [squareThetaFEPair, smul_eq_mul] using squareThetaFEPair.Λ_residue_zero

/-- The finite part is an actual value of the entire Mellin integral, not an input. -/
def squareCompletedFinitePart : ℂ := squareCompletedMellin₀ 1 - 1

theorem squareCompletedMellin_finite_part :
    Tendsto (fun s : ℂ => squareCompletedMellin s - 1 / (s - 1))
      (𝓝 1) (𝓝 squareCompletedFinitePart) := by
  have he (s : ℂ) : squareCompletedMellin s - 1 / (s - 1) =
      squareCompletedMellin₀ s - 1 / s := by
    rw [squareCompletedMellin_eq, show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
    ring
  simp_rw [he]
  simpa [squareCompletedFinitePart] using
    (squareCompletedMellin₀_differentiable.continuous.continuousAt.sub
      ((show ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1 from continuousAt_const).div
        continuousAt_id (one_ne_zero : (1 : ℂ) ≠ 0))).tendsto

end ArithCoh.Jorgenson.ForwardThetaGaussian
