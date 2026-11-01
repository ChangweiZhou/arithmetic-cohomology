import RequestProject.Faltings.DeterminantThetaDegree
import RequestProject.Faltings.NeronTateReal

/-!
# Faltings 1984, §5: determinant–theta comparison + Tate's height machine

Assembles the full `ThetaHeightData` — all three of `thetaDegree`,
`thetaGrowth`, `heightNonneg` — from the named geometric inputs
`DetThetaDegreeData` (the determinant–theta degree comparison,
`DeterminantThetaDegree.lean`) and `WeilHeightData` (the Weil height
machine for the theta divisor).

`thetaGrowth` and `heightNonneg` are Tate's proved limit argument
(`tateHeight_approx`, `tateHeight_nonneg` in `NeronTateReal.lean`);
only the degree comparison is geometric input.  The remaining
unconstructed inputs are stated explicitly in
`DeterminantThetaDegree.lean`'s module docstring.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

open ArithCoh.Faltings.NeronTate

variable {D : Type*} [AddCommGroup D]
variable {A : Type*} [AddCommGroup A]

namespace DetThetaDegreeData

variable {chi : D → ℝ} {degreeK : ℝ} {E d : D}
  (C : DetThetaDegreeData chi degreeK E d)

/-- Full assembly: the determinant–theta comparison plus Tate's height
machine yields the complete `ThetaHeightData`.

`hHeightId` says the comparison's `thetaHeight` is the Weil height for
`Θ` along the Abel–Jacobi ray (the definition of the naive theta
height). -/
noncomputable def toThetaHeightData (W : WeilHeightData A) (x : A)
    (hHeightId : ∀ n : ℕ, C.thetaHeight n = W.h (n • x)) :
    ThetaHeightData chi degreeK E d :=
  NeronTate.toThetaHeightData W x chi degreeK E d C.metricConstant
    (fun n => by rw [C.thetaDegree n, hHeightId n])

/-- `ℤ`-indexed bundle identification, for the Calculus-level
`NeronTateInput`: with `heightAt n = h_Θ(n•x)` the Weil height and
`degLHS m = χ(E + m•d) − metricConstant`, one has
`degLHS n = −[K:ℚ] · heightAt n` for `n ≥ 0` — i.e. the `bundleId`
field of `NeronTateInput` along the ray. -/
theorem bundleId_int (W : WeilHeightData A) (x : A)
    (hHeightId : ∀ m : ℕ, C.thetaHeight m = W.h ((m : ℤ) • x))
    (n : ℤ) (hn : 0 ≤ n) :
    chi (E + n.toNat • d) - C.metricConstant = -degreeK * W.h (n • x) := by
  have h1 := C.bundleId_eq n.toNat
  have h2 := hHeightId n.toNat
  have h3 : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  rw [h3] at h2
  rw [h1, h2]

end DetThetaDegreeData

end ArithCoh.Faltings
