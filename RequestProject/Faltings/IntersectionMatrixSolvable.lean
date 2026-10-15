import RequestProject.Faltings.IntersectionMatrixRadical
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 4(a): solvability of the fibre projection linear system

The geometric input to Faltings's §5 orthogonal decomposition is Zariski's
lemma: the intersection matrix of the components of a (connected, reduced)
fibre is negative semi-definite with radical spanned by the full fibre.
Given this numerical input (proved in `IntersectionMatrix` and
`IntersectionMatrixRadical`), the remaining step is pure linear algebra:

> For symmetric NSD `M`, the system `M * a = b` is solvable whenever `b`
> is orthogonal to `ker M`.

The proof goes through `EuclideanSpace`: a symmetric operator satisfies
`range = (ker)ᗮ` (`LinearMap.IsSymmetric.orthogonal_range`), so `b ⊥ ker`
lands in the range. This is the linear-algebra heart that turns Zariski's
lemma into the vertical projection `verticalPart` of an Arakelov divisor.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

namespace ArithCoh.Faltings.Arithmetic

variable {V : Type*} [Fintype V]

/-- The fibre intersection operator on component-coefficient functions:
`(fibreOper M a) j = ∑ i, M j i * a i`. -/
def fibreOper (M : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun a := fun j => ∑ i, M j i * a i
  map_add' := by
    intro x y
    funext j
    show ∑ i, M j i * ((x + y) i) = ∑ i, M j i * x i + ∑ i, M j i * y i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext j
    show ∑ i, M j i * ((r • x) i) = r * ∑ i, M j i * x i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp]
theorem fibreOper_apply (M : V → V → ℝ) (a : V → ℝ) (j : V) :
    (fibreOper M a) j = ∑ i, M j i * a i := rfl

/-- The fibre operator is symmetric with respect to the dot product when
`M` is symmetric. -/
theorem symm_fibreOper_dotProduct (M : V → V → ℝ) (hSym : ∀ i j, M i j = M j i)
    (x y : V → ℝ) :
    ((fibreOper M x) ⬝ᵥ y) = x ⬝ᵥ (fibreOper M y) := by
  have e1 : ((fibreOper M x) ⬝ᵥ y) = ∑ i, ∑ j, M i j * x j * y i := by
    show ∑ i, ((fibreOper M x) i * y i) = _
    simp only [fibreOper_apply, Finset.sum_mul]
  have e2 : (x ⬝ᵥ (fibreOper M y)) = ∑ i, ∑ j, M i j * x j * y i := by
    show ∑ i, (x i * (fibreOper M y) i) = _
    simp only [fibreOper_apply, Finset.mul_sum]
    have step1 : ∑ i, ∑ j, x i * (M i j * y j)
        = ∑ j, ∑ i, x j * (M j i * y i) := rfl
    have step2 : (∑ j, ∑ i, x j * (M j i * y i))
        = ∑ j, ∑ i, M i j * x j * y i := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hSym j i]
      ring
    have step3 : (∑ j, ∑ i, M i j * x j * y i)
        = ∑ i, ∑ j, M i j * x j * y i := by
      exact Finset.sum_comm
    rw [step1, step2, step3]
  rw [e1, e2]

/-- The linear equivalence between coefficient functions and `EuclideanSpace`. -/
def eucEquiv : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : V => ℝ).symm.toLinearEquiv

theorem eucEquiv_ofLp (x : V → ℝ) : WithLp.ofLp (eucEquiv x) = x := rfl

/-- The `EuclideanSpace` inner product is the dot product of coefficients. -/
theorem euc_inner_eq_dotProduct (x y : V → ℝ) :
    @inner ℝ _ _ (eucEquiv x) (eucEquiv y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, eucEquiv_ofLp, eucEquiv_ofLp, star_trivial]
  show y ⬝ᵥ x = x ⬝ᵥ y
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Solvability of the fibre projection system.

For symmetric `M`, the linear system `fibreOper M a = b` (i.e. the fibre
intersection matrix times `a` equals `b`) is solvable whenever `b` is
orthogonal to the kernel. The NSD hypothesis is not needed for the bare
solvability — it enters through the kernel description
(`componentIntersection_zero_iff_fibre`: the kernel is the constants) when
this is applied to a geometric fibre. The proof transfers the symmetric
operator to `EuclideanSpace` and uses `range = (ker)ᗮ`. -/
theorem nsd_fibreOper_solvable (M : V → V → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (b : V → ℝ)
    (hb : ∀ c : V → ℝ, fibreOper M c = 0 → c ⬝ᵥ b = 0) :
    ∃ a : V → ℝ, fibreOper M a = b := by
  -- Transfer the operator to EuclideanSpace.
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun u => eucEquiv (fibreOper M (eucEquiv.symm u)),
      map_add' := by
        intro u v
        show eucEquiv (fibreOper M (eucEquiv.symm (u + v))) =
          eucEquiv (fibreOper M (eucEquiv.symm u)) +
            eucEquiv (fibreOper M (eucEquiv.symm v))
        rw [map_add, map_add, map_add]
      map_smul' := by
        intro r u
        show eucEquiv (fibreOper M (eucEquiv.symm (r • u))) =
          r • eucEquiv (fibreOper M (eucEquiv.symm u))
        rw [map_smul, map_smul, map_smul] }
  have hTapply : ∀ x : V → ℝ, T (eucEquiv x) = eucEquiv (fibreOper M x) := by
    intro x
    show eucEquiv (fibreOper M (eucEquiv.symm (eucEquiv x))) = _
    rw [LinearEquiv.symm_apply_apply]
  -- T is symmetric for the EuclideanSpace inner product.
  have hTsymm : T.IsSymmetric := by
    intro u v
    obtain ⟨x, rfl⟩ := eucEquiv.surjective u
    obtain ⟨y, rfl⟩ := eucEquiv.surjective v
    rw [hTapply, hTapply, euc_inner_eq_dotProduct, euc_inner_eq_dotProduct]
    exact symm_fibreOper_dotProduct M hSym x y
  -- Hence range T = (ker T)ᗮ.
  have hRange : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    have h := hTsymm.orthogonal_range
    have h2 : ((LinearMap.range T)ᗮ)ᗮ = (LinearMap.ker T)ᗮ := by rw [h]
    rw [Submodule.orthogonal_orthogonal] at h2
    exact h2
  -- b is orthogonal to ker T.
  have hbE : eucEquiv b ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨x, rfl⟩ := eucEquiv.surjective u
    rw [LinearMap.mem_ker, hTapply] at hu
    have hxc : fibreOper M x = 0 := eucEquiv.injective hu
    have hxb := hb x hxc
    rw [euc_inner_eq_dotProduct]
    exact hxb
  -- So b is in the range; transfer back.
  rw [← hRange] at hbE
  obtain ⟨aE, haE⟩ := hbE
  obtain ⟨x, rfl⟩ := eucEquiv.surjective aE
  refine ⟨x, ?_⟩
  have hback := congrArg eucEquiv.symm haE
  rw [hTapply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hback
  exact hback

end ArithCoh.Faltings.Arithmetic
