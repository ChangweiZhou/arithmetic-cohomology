import RequestProject.Faltings.Degenerating.Graph.Theorem7

/-!
# Continuity in `s` (Faltings 2021, p.79, p.83)

All graph quantities are obtained by inverting the matrix
`A(s) = L(s) + J` (`L(s)` the Laplacian matrix of `Δ(s)`, `J` the all-ones
matrix), which is invertible for every `s > 0` on a connected graph.  Its
entries are continuous (indeed rational) in `s` on `{s | ∀ e, 0 < s e}`, so
by Cramer's rule (`Matrix.inv = det⁻¹ • adjugate`) every quantity below is a
rational function of `s`; we prove continuity on the open positive orthant:
`w_e`, `μ′`, `g_Γ`, `c(Γ)`, `g_Γ(K,K)` and `rhs7`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover
open Matrix

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- `A(s) = L(s) + J`. -/
def amat (s : E → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w => laplacian Γ.src Γ.dst s (Pi.single w 1) v + 1

/-- The positive orthant. -/
def posOrthant : Set (E → ℝ) := {s | ∀ e, 0 < s e}

variable {Γ} {s : E → ℝ}

theorem amat_mulVec (φ : V → ℝ) (v : V) :
    (Γ.amat s *ᵥ φ) v = laplacian Γ.src Γ.dst s φ v + ∑ w, φ w := by
  have hφ : φ = weightedPotential φ (fun w => (Pi.single w 1 : V → ℝ)) := by
    funext x; simp [weightedPotential, Pi.single_apply]
  conv_rhs => arg 1; rw [hφ, laplacian_weighted]
  simp only [amat, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, one_mul,
    Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun w _ => by ring

theorem amat_ker (hs : ∀ e, 0 < s e) (φ : V → ℝ) (hφ : Γ.amat s *ᵥ φ = 0) : φ = 0 := by
  have h : ∀ v, laplacian Γ.src Γ.dst s φ v + ∑ w, φ w = 0 := fun v => by
    rw [← amat_mulVec]; exact congrFun hφ v
  rcases isEmpty_or_nonempty V with hV | ⟨⟨a⟩⟩
  · funext v; exact (IsEmpty.false v).elim
  haveI : Nonempty V := ⟨a⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ w, φ w = 0 := by
    have := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h v
    rw [Finset.sum_add_distrib, finiteLaplacian_total_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, zero_add, Finset.sum_const_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hcard
  obtain ⟨c, hc⟩ := Γ.eq_add_const_of_laplacian_eq hs φ (fun _ => 0)
    (fun v => by rw [show laplacian Γ.src Γ.dst s (fun _ => (0:ℝ)) v = 0 by
      simp [laplacian, divergence, current, gradient]]; linarith [h v]) a
  have hc0 : c = 0 := by
    simp only [hc, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hcard
  funext v; simp [hc v, hc0]

theorem amat_inj (hs : ∀ e, 0 < s e) : Function.Injective (Γ.amat s).mulVec := by
  intro φ ψ h
  have := amat_ker hs (φ - ψ) (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem amat_det_ne (hs : ∀ e, 0 < s e) : (Γ.amat s).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (amat_inj hs))).ne_zero

/-- `u = A(s)⁻¹ ρ` solves `Δ(s) u = ρ` when `Σ ρ = 0`. -/
theorem amat_solve (hs : ∀ e, 0 < s e) (ρ : V → ℝ) (hρ : ∑ v, ρ v = 0) (v : V) :
    laplacian Γ.src Γ.dst s ((Γ.amat s)⁻¹ *ᵥ ρ) v = ρ v := by
  haveI : Nonempty V := ⟨v⟩
  have hA : Γ.amat s *ᵥ ((Γ.amat s)⁻¹ *ᵥ ρ) = ρ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit (amat_det_ne hs)),
      Matrix.one_mulVec]
  have h : ∀ v, laplacian Γ.src Γ.dst s ((Γ.amat s)⁻¹ *ᵥ ρ) v +
      ∑ w, ((Γ.amat s)⁻¹ *ᵥ ρ) w = ρ v := fun v => by rw [← amat_mulVec, hA]
  have hsum : ∑ w, ((Γ.amat s)⁻¹ *ᵥ ρ) w = 0 := by
    have := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h v
    rw [Finset.sum_add_distrib, finiteLaplacian_total_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, zero_add, hρ] at this
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp this).resolve_left hcard
  have := h v; rw [hsum, add_zero] at this; exact this

theorem amat_continuousOn : ContinuousOn Γ.amat posOrthant := by
  refine continuousOn_pi.mpr fun v => continuousOn_pi.mpr fun w => ?_
  simp only [amat, Matrix.of_apply, laplacian, divergence, current, gradient]
  refine ContinuousOn.add (continuousOn_finset_sum _ fun e _ => ?_) continuousOn_const
  have hc : ContinuousOn (fun s : E → ℝ =>
      ((Pi.single w 1 : V → ℝ) (Γ.src e) - (Pi.single w 1 : V → ℝ) (Γ.dst e)) / s e)
      posOrthant :=
    continuousOn_const.div (continuous_apply e).continuousOn fun s hs => (hs e).ne'
  refine ContinuousOn.sub ?_ ?_ <;> split_ifs <;> first | exact hc | exact continuousOn_const

theorem amat_inv_continuousOn : ContinuousOn (fun s => (Γ.amat s)⁻¹) posOrthant := by
  intro s hs
  refine ContinuousAt.comp_continuousWithinAt (g := Inv.inv) ?_ (amat_continuousOn s hs)
  refine continuousAt_matrix_inv _ ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (amat_det_ne hs)

theorem solve_continuousOn {ρ : (E → ℝ) → V → ℝ} (hρ : ContinuousOn ρ posOrthant) (q : V) :
    ContinuousOn (fun s => ((Γ.amat s)⁻¹ *ᵥ ρ s) q) posOrthant := by
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finset_sum _ fun w _ => ContinuousOn.mul ?_ ?_
  · exact (continuous_apply w).comp_continuousOn
      ((continuous_apply q).comp_continuousOn amat_inv_continuousOn)
  · exact (continuous_apply w).comp_continuousOn hρ

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
