import RequestProject.Parshin.PicardNormalizationClosure.FiveGenerators
import RequestProject.Parshin.PicardTerminalGeometry.IntegralClosure

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

/-- The denominator clearing identities require only the node equation. -/
theorem conductor_identities {A : Type*} [CommRing A] (u v s : A)
    (h : u * v = s) :
    s^3 * u = v^3 * u^4 ∧ s^2 * v = v^3 * u^2 ∧
    s^4 * v^2 = v^6 * u^4 := by
  subst s
  constructor
  · ring
  constructor <;> ring

open PicardToricIntegration PicardInvariantNormalization PicardNormalizationClosure
variable {R : Type*} [CommRing R]
local instance baseAlgebra (s : R) : Algebra (SeriesNode (s^3)) (SeriesNode s) :=
  (completedBaseMap s).toAlgebra

/-- Denominator clearing on the five generators extends to every formal series.
The submodule can be the image of the completed cover. -/
theorem conductor_of_generators (s : R)
    (M : Submodule (SeriesNode (s^3)) (SeriesNode s))
    (h : ∀ i, algebraMap R (SeriesNode s) s ^ 4 * generators s i ∈ M) :
    ∀ x : SeriesNode s, algebraMap R (SeriesNode s) s ^ 4 * x ∈ M := by
  intro x
  have hx : x ∈ Submodule.span (SeriesNode (s^3)) (Set.range (generators s)) := by
    rw [five_generators_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
  | zero => simpa using M.zero_mem
  | add x y _ _ hx hy => simpa [mul_add] using M.add_mem hx hy
  | smul a x _ hx =>
      have hm := M.smul_mem a hx
      change algebraMap _ _ a * (algebraMap R (SeriesNode s) s ^ 4 * x) ∈ M at hm
      change algebraMap R (SeriesNode s) s ^ 4 * (algebraMap _ _ a * x) ∈ M
      rw [mul_left_comm]
      exact hm

/-- A conductor inclusion really annihilates the quotient module. -/
theorem conductor_annihilates_quotient {A : Type*} [CommRing A]
    (M : Submodule A A) (d : A) (h : ∀ x : A, d * x ∈ M) :
    ∀ x : A ⧸ M, d • x = 0 := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
      change Submodule.Quotient.mk (d • x) = 0
      exact (Submodule.Quotient.mk_eq_zero M).mpr (h x)

end ArithCoh.Parshin.PicardCompletedIntegralClosure
