import RequestProject.Parshin.IterationTwentySeven.EpsilonUpper
import RequestProject.Parshin.IterationTwentySeven.CompactFamily
import RequestProject.Parshin.IterationTwentySix.OddEpsilon

/-! A bounded dyadic model boundary yields bounded homogeneous graph costs;
together with the proved odd expression this gives the conditional slope 7.
Actual epsilon, the stable graph census and both geometric identifications
are supplied explicitly, not deduced from compactness alone. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentySix
variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G]

theorem epsilon_family_growth_from_compact
    (F : G → (E → ℝ) → ℝ)
    (hc : ∀ g,ContinuousOn (F g) (Set.Icc (0 : E → ℝ) 1))
    (hh : ∀ g t x,0≤t → x∈nonnegativeCone → F g (t • x)=t*F g x)
    (hz : ∀ g,F g 0=0)
    (boundaryNorm : ℤ_[2] → ℝ)
    (boundaryContinuous : ContinuousOn boundaryNorm dyadicParameterSet)
    (boundaryPositive : ∀ u∈dyadicParameterSet,0<boundaryNorm u)
    (graphs : ℕ → G) (lengths : ℕ → E → ℝ)
    (hn : ∀ k,lengths k∈nonnegativeCone)
    (boundaryComparison : ∀ k,(∑ e,lengths k e)=
      -Real.log (boundaryNorm ((24*k+3:ℕ):ℤ_[2])))
    (epsilon : ℕ → ℝ)
    (epsilonComparison : ∀ k,epsilon k=oddEpsilonExpression (familyParameter k)+F (graphs k) (lengths k)) :
    ∃ C : ℝ,∀ k,|epsilon k-7*Real.log (familyParameter k)|≤C := by
  obtain ⟨Cg,hCg,hgraph⟩ := finite_graph_uniform_upper F hc hh hz
  obtain ⟨Cb,_,hb⟩ := dyadic_model_log_bound boundaryNorm boundaryContinuous boundaryPositive
  refine ⟨1+|oddEpsilonConstant|+Cg*Cb,?_⟩
  intro k
  have hm := hgraph (graphs k) (lengths k) (hn k)
  rw [boundaryComparison k] at hm
  have hm' : |F (graphs k) (lengths k)|≤Cg*Cb := by
    have hle : -Real.log (boundaryNorm ((24*k+3:ℕ):ℤ_[2]))≤Cb :=
      (neg_le_abs _).trans (hb k)
    exact hm.trans (mul_le_mul_of_nonneg_left hle hCg)
  have hN := familyParameter_ge_three k
  have hodd := odd_epsilon_explicit_remainder hN
  have hsq : 9≤(familyParameter k)^2 := by nlinarith
  have hden : 0<(familyParameter k)^2 := by positivity
  have hsmall : 9/(familyParameter k)^2≤1 := (div_le_one hden).mpr hsq
  rw [epsilonComparison]
  obtain ⟨h1,h2⟩ := abs_le.mp hodd
  obtain ⟨h3,h4⟩ := abs_le.mp hm'
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le oddEpsilonConstant,le_abs_self oddEpsilonConstant]

end ArithCoh.Parshin.IterationTwentySeven
