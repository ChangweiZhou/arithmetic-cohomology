module

public import RequestProject.Theta.Core.Theta

/-!
# Genus one: comparison with Mathlib's `jacobiTheta₂` (milestone T1)

For a one-element index type, `riemannTheta Ω z = jacobiTheta₂ (z ∗) (Ω ∗ ∗)`.
-/

@[expose] public noncomputable section

open Complex Matrix
open scoped Real

namespace ArithCoh.Theta

/-- **g = 1**: the Riemann theta function is Mathlib's `jacobiTheta₂`. -/
theorem riemannTheta_jacobiTheta₂ {ι : Type*} [Fintype ι] [Unique ι] (Ω : Matrix ι ι ℂ)
    (z : ι → ℂ) : riemannTheta Ω z = jacobiTheta₂ (z default) (Ω default default) := by
  unfold riemannTheta jacobiTheta₂
  rw [← (Equiv.funUnique ι ℤ).symm.tsum_eq]
  congr 1
  funext k
  simp only [thetaTerm, jacobiTheta₂_term, Fintype.sum_unique, Equiv.funUnique_symm_apply,
    uniqueElim_const]
  congr 1
  ring

/-- **g = 1**, with `Fin 1`: `θ(w, (τ)) = jacobiTheta₂ w τ`. -/
theorem riemannTheta_fin_one (τ w : ℂ) :
    riemannTheta (Matrix.of fun _ _ => τ : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => w) =
      jacobiTheta₂ w τ :=
  riemannTheta_jacobiTheta₂ _ _

end ArithCoh.Theta
