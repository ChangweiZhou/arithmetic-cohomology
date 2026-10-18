import ActualGlobalRealified

/-!
# Global realified objects of actual local pilot parameters

Source: IUT II Definition 4.9(viii), and IUT III Remark 3.9.4(iv)-(v).
The inputs are genuine local elements at a finite set of number-field places.
The realified object retains their arithmetic divisor, including the inverse
section convention for a small lattice q O and the n-th-root normalization
(n = 2ℓ in the q-pilot application). The global category and its degree are
the actual arithmetic-divisor model, with its proved product formula.

This constructs the numerical/global-object part from the given native
parameters. It does not assert that the IUT algorithm outputs this object,
provide the missing full prime-strip localization diagram, or impose a
theta-hull bound as a hypothesis.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualNativeGlobalPilot

open NumberField Arakelov Frobenioid Frobenioid.ArithLineBundle'
open scoped Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The bundle of the actual lattices q_w O_w. With the fixed generic section
1, its finite section norms are inverse generator norms; this fixes the sign. -/
def latticeBundle (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) : ArithLineBundle K where
  fin w := if hw : w ∈ bad then (q w hw : completionAt K w)⁻¹ else 1
  fin_ne_zero w := by
    split_ifs
    · exact inv_ne_zero (q w _).ne_zero
    · exact one_ne_zero
  finite_fin := bad.finite_toSet.subset (by
    intro w hw
    by_contra h
    have hn : w ∉ bad := h
    exact hw (by rw [dif_neg hn, norm_one]))
  inf _ := 1
  inf_pos _ := one_pos

theorem latticeBundle_finDeg (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) (w : FinitePlace K) :
    (latticeBundle bad q).finDeg w =
      if hw : w ∈ bad then Real.log ‖(q w hw : completionAt K w)‖ else 0 := by
  classical
  by_cases hw : w ∈ bad
  · simp [ArithLineBundle.finDeg, latticeBundle, hw, Real.log_inv]
  · simp [ArithLineBundle.finDeg, latticeBundle, hw]

theorem latticeBundle_degree (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) :
    (latticeBundle bad q).deg = ∑ w ∈ bad.attach,
      Real.log ‖(q w.1 w.2 : completionAt K w.1)‖ := by
  classical
  rw [ArithLineBundle.deg]
  have hi : ∑ v, (latticeBundle bad q).infDeg v = 0 := by
    simp [ArithLineBundle.infDeg, latticeBundle]
  rw [hi, add_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := bad) (by
    intro w hw
    by_contra hn
    have hnb : w ∉ bad := hn
    exact hw (by rw [latticeBundle_finDeg, dif_neg hnb]))]
  rw [← Finset.sum_attach bad]
  apply Finset.sum_congr rfl
  intro w _
  rw [latticeBundle_finDeg, dif_pos w.2]

/-- The source's fractional root is represented inside the genuine global
REALIFIED Frobenioid, so no root in the number field itself is presumed. -/
def pilotObject (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) (n : ℕ) : GlobalRealified K :=
  ⟨pt, ((n : ℝ)⁻¹) • toDiv (latticeBundle bad q)⟩

theorem pilotObject_degree (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) (n : ℕ) :
    (pilotObject bad q n).degree =
      (∑ w ∈ bad.attach, Real.log ‖(q w.1 w.2 : completionAt K w.1)‖) / n := by
  change degArith K (((n : ℝ)⁻¹) • toDiv (latticeBundle bad q)) = _
  rw [map_smul, degArith_toDiv, latticeBundle_degree]
  simp only [smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- In particular, the 2ℓ normalization is explicit, rather than selected
after the bound or absorbed into a freely chosen degree map. -/
theorem qPilotObject_degreeNorm (bad : Finset (FinitePlace K))
    (q : ∀ w ∈ bad, (completionAt K w)ˣ) (ell : ℕ) :
    (pilotObject bad q (2 * ell)).degreeNorm =
      (∑ w ∈ bad.attach, Real.log ‖(q w.1 w.2 : completionAt K w.1)‖) /
        ((2 * ell : ℕ) * Module.finrank ℚ K) := by
  rw [GlobalRealified.degreeNorm, pilotObject_degree, div_div]

/-- Multiplying generators by local norm-one units changes neither the
global realified object nor its prescribed arithmetic divisor. This is a
statement about this numerical/global portion, not forgetting unit actions
from the full prime-strip construction. -/
theorem pilotObject_eq_of_norms (bad : Finset (FinitePlace K))
    (q r : ∀ w ∈ bad, (completionAt K w)ˣ) (n : ℕ)
    (h : ∀ w (hw : w ∈ bad), ‖(q w hw : completionAt K w)‖ = ‖(r w hw : completionAt K w)‖) :
    pilotObject bad q n = pilotObject bad r n := by
  have hd : toDiv (latticeBundle bad q) = toDiv (latticeBundle bad r) := by
    apply toDiv_congr
    · intro w
      by_cases hw : w ∈ bad
      · simp [latticeBundle, hw, h w hw]
      · simp [latticeBundle, hw]
    · intro v
      rfl
  unfold pilotObject
  rw [hd]

end Iut.SourceFaithful.ActualNativeGlobalPilot
