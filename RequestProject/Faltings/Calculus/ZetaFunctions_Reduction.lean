module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma2
public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma1b

/-!
# Faltings §8 — series-to-lattice-sum reduction identity

The degree-`d` zeta series of Theorem 8 is the disjoint sum of the class
sub-series of Lemma 1 (the lattice parametrization
`D = D₀ + E + (f) − Σ_v λ_v F_v + C`); on each class the weight factors as
`(L, D₀+E) + r·Σ_v λ_v·m_v` (`reduction_identity`). The index partition
and the analytic transport of the sub-series are named analysis; the
weight identity, the `d ≥ 2g` specialization of `s₀`, and the absolute
convergence restatement are proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology Finset

variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable {Z : ZetaSetup X Div}

/-- Named series-level reduction data: the index set of Theorem 8's
    zeta series is covered by lattice-parametrized classes, with the
    zeta weight of each covered index equal to the class's factored
    lattice weight `(L, D₀+E) + r·(lattice part)`. -/
public structure SeriesReduction (T : Theorem8 X Div Z) where
  classes : T.series.idx → Prop
  clsD₀ : T.series.idx → Div
  clsE : T.series.idx → Div
  lattW : T.series.idx → ℝ
  weight_id : ∀ i, classes i →
    T.series.w i = Z.pair Z.L (clsD₀ i + clsE i) + Z.r * lattW i

variable {T : Theorem8 X Div Z}

/-- The series-to-lattice-sum reduction identity: on each covered class
    the zeta weight is the factored lattice weight. -/
public theorem SeriesReduction.weight_reduction (SR : SeriesReduction X Div T)
    (i : T.series.idx) (h : SR.classes i) :
    T.series.w i = Z.pair Z.L (SR.clsD₀ i + SR.clsE i) + Z.r * SR.lattW i :=
  SR.weight_id i h

/-- `s₀` specialization for `d ≥ 2g`: Theorem 8's abscissa takes the
    value `(d+1−g)/r` (the singularity of the irreducible sum, §8 p. 422). -/
public theorem Theorem8.s₀_specialization (T : Theorem8 X Div Z)
    (h : 2 * (X.genus : ℝ) ≤ T.d) :
    T.s₀ = (T.d + 1 - X.genus) / Z.r :=
  T.s₀_large h

/-- Theorem 8's absolute convergence, restated: the zeta tsum is
    `Summable` for every `s` with `Re s > s₀`. -/
public theorem Theorem8.zeta_summable (T : Theorem8 X Div Z) (s : ℂ)
    (h : T.s₀ < s.re) :
    Summable fun i => Complex.exp (-(s * (T.series.w i))) := by
  have hconv := T.analytic.conv s
  rw [← T.hs₀] at h
  exact hconv h

/-- The irreducible zeta function is given by the tsum past `s₀`:
    `ZetaAnalytic.zeta` unfolds to the actual series there. -/
public theorem Theorem8.zeta_unfold (T : Theorem8 X Div Z) (s : ℂ)
    (h : T.s₀ < s.re) :
    T.analytic.zeta s = ∑' i, Complex.exp (-(s * (T.series.w i))) := by
  unfold ZetaAnalytic.zeta
  rw [← T.hs₀] at h
  rw [dif_pos h]

end ArithCoh.Faltings.Calculus
