module

public import RequestProject.Jorgenson.ForwardSphereSpinComplete
public import RequestProject.Jorgenson.ForwardJorgensonGenusZero

/-!
# The geometric spin multiplicities match the genus-zero spin tables

`sphereSpinorModeTerm s k = 2(k+1) ((k+1)²)^{-s}` (ForwardJorgensonGenusZero, half of the
D²-table `sphereDiracSqMultiplicity k = 4(k+1)`, `sphereDiracSqEigenvalue k = (k+1)²` of
ForwardSphereSpinZetaCore). Here these entries are identified with the d-Laplacian
`Lop (k+1)` on `S = O(-1)`:

* `spinTable_eigenvalue_eq`: the eigenvalue of `E_k` is `sphereDiracSqEigenvalue k`;
* `spinTable_multiplicity_eq`: `2 · dim E_k = sphereDiracSqMultiplicity k`;
* `sphereSpinorModeTerm_eq_geometric`: the spinor zeta mode is
  `dim(E_k) · (λ_k)^{-s}`, with `E_k` the actual geometric eigenspace;
* `spinTable_Vk`: on the polynomial sections `V_k` of weight level `k`, the eigenvalues of
  `Lop (k+1)` are exactly the table eigenvalues `λ_j`, `j ≤ k`, and the `λ_j`-eigenspace has
  dimension `sphereDiracSqMultiplicity j / 2`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.SpinComplete

open SpinGeometric SpinMult

theorem spinTable_eigenvalue_eq (k : ℕ) :
    (((k : ℂ) + 1) ^ 2) = ((sphereDiracSqEigenvalue k : ℝ) : ℂ) := by
  simp [sphereDiracSqEigenvalue]

theorem E_le_eigenspace_table (k : ℕ) :
    E k ≤ Module.End.eigenspace (LopL (k + 1)) ((sphereDiracSqEigenvalue k : ℝ) : ℂ) := by
  rw [← spinTable_eigenvalue_eq]; exact E_le_eigenspace k

theorem spinTable_multiplicity_eq (k : ℕ) :
    2 * Module.finrank ℂ (E k) = sphereDiracSqMultiplicity k := by
  rw [finrank_E, sphereDiracSqMultiplicity]; ring

/-- The spinor zeta mode of ForwardJorgensonGenusZero, rewritten with the geometric
multiplicity `dim E_k` and eigenvalue. -/
theorem sphereSpinorModeTerm_eq_geometric (s : ℂ) (k : ℕ) :
    sphereSpinorModeTerm s k = (Module.finrank ℂ (E k) : ℂ) *
      Complex.exp (-s * (Real.log (sphereDiracSqEigenvalue k) : ℂ)) := by
  rw [sphereSpinorModeTerm_multiplicity, finrank_E]; push_cast; ring

/-- **Table match on `V_k`**: the eigenvalues of `Lop (k+1)` on `V_k` are exactly the table
eigenvalues `sphereDiracSqEigenvalue j` (`j ≤ k`), with eigenspace of dimension
`sphereDiracSqMultiplicity j / 2 = 2(j+1)`. -/
theorem spinTable_Vk (k : ℕ) :
    (∀ μ : ℂ, (∃ P ∈ Vk k, P ≠ 0 ∧ Lop (k + 1) P = μ • P) ↔
      ∃ j ≤ k, μ = ((sphereDiracSqEigenvalue j : ℝ) : ℂ)) ∧
    ∀ j ≤ k, 2 * Module.finrank ℂ (Vk k ⊓ Module.End.eigenspace (LopL (k + 1))
      ((sphereDiracSqEigenvalue j : ℝ) : ℂ) : Submodule ℂ R2) = sphereDiracSqMultiplicity j := by
  refine ⟨fun μ => ?_, fun j hj => ?_⟩
  · simp only [← spinTable_eigenvalue_eq]; exact Vk_spectrum k μ
  · rw [← spinTable_eigenvalue_eq, finrank_Vk_inf_eigenspace hj, sphereDiracSqMultiplicity]; ring

/-- **Top table entry on `V_k`**: the eigenvalue `sphereDiracSqEigenvalue k = (k+1)²` of
`Lop (k+1)` on `V_k` has eigenspace `E_k`, of dimension `2(k+1) = sphereDiracSqMultiplicity k / 2`
(the spinor half of the `D²` table). -/
theorem spinTable_Vk_top (k : ℕ) :
    Vk k ⊓ Module.End.eigenspace (LopL (k + 1)) ((sphereDiracSqEigenvalue k : ℝ) : ℂ) = E k ∧
      2 * Module.finrank ℂ (Vk k ⊓ Module.End.eigenspace (LopL (k + 1))
        ((sphereDiracSqEigenvalue k : ℝ) : ℂ) : Submodule ℂ R2) = sphereDiracSqMultiplicity k := by
  rw [← spinTable_eigenvalue_eq, Vk_inf_eigenspace_top]
  exact ⟨rfl, spinTable_multiplicity_eq k⟩

end ArithCoh.Jorgenson.ForwardSphere.SpinComplete
