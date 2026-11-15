import RequestProject.Faltings.Degenerating.Graph.Continuity

/-!
# Continuity of `w_e`, `μ′`, `g_Γ`, `c(Γ)`, `g_Γ(K,K)` and `rhs7` in `s`

Explicit formulas through `A(s)⁻¹` (`weight_eq_amat`, `gG_eq_amat`) and
continuity on the positive orthant.  Together with `rhs7_scale`, `rhs7` is a
continuous function on `s > 0`, homogeneous of degree 1.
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

variable {Γ : GenusGraph V E} {s : E → ℝ}

theorem dipole_sum (a b : V) : ∑ v, dipole a b v = 0 := by
  simp [dipole, vertexCharge, Finset.sum_sub_distrib]

theorem weight_eq_amat (hs : ∀ e, 0 < s e) (e : E) :
    Γ.weight s e = 1 - (((Γ.amat s)⁻¹ *ᵥ dipole (Γ.src e) (Γ.dst e)) (Γ.src e) -
      ((Γ.amat s)⁻¹ *ᵥ dipole (Γ.src e) (Γ.dst e)) (Γ.dst e)) / s e := by
  have hdiv : divergence Γ.src Γ.dst (Pi.single e 1) = dipole (Γ.src e) (Γ.dst e) := by
    funext v
    have h := edgeUnitFlow_divergence Γ.src Γ.dst e v
    have hu : (edgeUnitFlow e : E → ℝ) = Pi.single e 1 := by
      funext x; simp [edgeUnitFlow, Pi.single_apply]
    rw [hu] at h; exact h
  have hcur := Γ.current_eq_of_laplacian_eq hs
    (Γ.pot s (divergence Γ.src Γ.dst (Pi.single e 1)))
    ((Γ.amat s)⁻¹ *ᵥ dipole (Γ.src e) (Γ.dst e)) fun v => by
      rw [Γ.pot_spec hs _ (Γ.sum_divergence _), amat_solve hs _ (dipole_sum _ _), hdiv]
  show Γ.proj s (Pi.single e 1) e = _
  simp only [proj, Pi.single_eq_same]
  rw [hcur]; rfl

theorem weight_continuousOn (e : E) : ContinuousOn (fun s => Γ.weight s e) posOrthant := by
  refine ContinuousOn.congr (f := fun s => 1 - (((Γ.amat s)⁻¹ *ᵥ dipole (Γ.src e) (Γ.dst e))
    (Γ.src e) - ((Γ.amat s)⁻¹ *ᵥ dipole (Γ.src e) (Γ.dst e)) (Γ.dst e)) / s e) ?_
    fun s hs => weight_eq_amat hs e
  refine continuousOn_const.sub (ContinuousOn.div (ContinuousOn.sub ?_ ?_)
    (continuous_apply e).continuousOn fun s hs => (hs e).ne') <;>
  exact solve_continuousOn continuousOn_const _

theorem halfSum_continuousOn {a : (E → ℝ) → E → ℝ} (ha : ∀ e, ContinuousOn (fun s => a s e)
    posOrthant) (v : V) : ContinuousOn (fun s => Γ.halfSum (a s) v) posOrthant := by
  unfold halfSum
  refine ContinuousOn.add (continuousOn_finset_sum _ fun e _ => ?_)
    (continuousOn_finset_sum _ fun e _ => ?_) <;> split_ifs <;>
    first | exact ha e | exact continuousOn_const

theorem muPrime_continuousOn (v : V) : ContinuousOn (fun s => Γ.muPrime s v) posOrthant :=
  continuousOn_const.add ((halfSum_continuousOn weight_continuousOn v).div_const _)

theorem gG_eq_amat (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (p q : V) :
    Γ.gG s p q = ((Γ.amat s)⁻¹ *ᵥ fun v => Γ.muPrime s v - vertexCharge p v) q -
      ∑ x, Γ.muPrime s x * ((Γ.amat s)⁻¹ *ᵥ fun v => Γ.muPrime s v - vertexCharge p v) x := by
  have hμ := muPrime_sum (Γ := Γ) hs hg
  set u := (Γ.amat s)⁻¹ *ᵥ fun v => Γ.muPrime s v - vertexCharge p v
  have := green_unique (Γ := Γ) hs hμ p (fun q => u q - ∑ x, Γ.muPrime s x * u x) (fun v => ?_) ?_
  · exact (congrFun this q).symm
  · rw [laplacian_sub_const, amat_solve hs _ (charge_sum hμ p)]
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, sub_self]

theorem gG_continuousOn (hg : 0 < Γ.genusTotal) (p q : V) :
    ContinuousOn (fun s => Γ.gG s p q) posOrthant := by
  have hρ : ContinuousOn (fun s => fun v => Γ.muPrime s v - vertexCharge p v) posOrthant :=
    continuousOn_pi.mpr fun v => (muPrime_continuousOn v).sub continuousOn_const
  refine ContinuousOn.congr ?_ fun s hs => gG_eq_amat hs hg p q
  exact (solve_continuousOn hρ q).sub (continuousOn_finset_sum _ fun x _ =>
    (muPrime_continuousOn x).mul (solve_continuousOn hρ x))

/-- **Continuity of Theorem 7's graph part** on `s > 0`. -/
theorem rhs7_continuousOn (hg : 0 < Γ.genusTotal) : ContinuousOn Γ.rhs7 posOrthant := by
  have hKK : ContinuousOn Γ.gKK posOrthant :=
    continuousOn_finset_sum _ fun v _ => continuousOn_finset_sum _ fun w _ =>
      continuousOn_const.mul (gG_continuousOn hg v w)
  have hc : ContinuousOn Γ.cGam posOrthant :=
    (continuousOn_finset_sum _ fun v _ =>
      (muPrime_continuousOn v).mul (gG_continuousOn hg v v)).neg
  unfold rhs7
  refine ((hKK.add (continuousOn_const.mul hc)).add
    (continuousOn_finset_sum _ fun e _ => (continuous_apply e).continuousOn)).add
    (continuousOn_const.mul (continuousOn_finset_sum _ fun e _ =>
      ((weight_continuousOn e).pow 2).mul (continuous_apply e).continuousOn))

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
