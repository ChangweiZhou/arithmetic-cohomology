import RequestProject.Parshin.IterationTwentyOne.WeightedPetri
import Mathlib.RingTheory.OrderOfVanishing
import Mathlib.RingTheory.SimpleModule.Basic

/-! Actual cokernel of the presented weighted quadratic multiplication map.
No relative dualizing-sheaf or geometric cohomology identification is assumed. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyEight
open IterationTwentyOne
variable {R : Type*} [CommRing R]

/-- Residual W coefficient modulo the actual principal ideal (s). -/
def petriResidue (s : R) : weightedDegreeTwo s →ₗ[R] R ⧸ Ideal.span {s} :=
  (Submodule.mkQ (Ideal.span {s})).comp
    ((LinearMap.proj (5 : Fin 6)).comp (weightedDegreeTwoCoordinates s).toLinearMap)

theorem petri_residue_kernel (s : R) :
    LinearMap.ker (petriResidue s)=LinearMap.range (weightedPetri s) := by
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change Submodule.Quotient.mk ((weightedDegreeTwoCoordinates s b) 5)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    let v := weightedDegreeTwoCoordinates s b
    refine ⟨![v 0,v 1,r,v 2-r,v 3,v 4],?_⟩
    apply (weightedDegreeTwoCoordinates s).injective
    rw [weighted_petri_coordinates]
    ext i
    fin_cases i <;> simp [v]
    exact hr.symm
  · rintro ⟨a,rfl⟩
    rw [weighted_petri_coordinates]
    exact ⟨a 2,by simp⟩

theorem petri_residue_surjective (s : R) : Function.Surjective (petriResidue s) := by
  intro q
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {s}) q
  refine ⟨(weightedDegreeTwoCoordinates s).symm ![0,0,0,0,0,r],?_⟩
  simp [petriResidue]

/-- The cokernel equivalence, not merely equality of determinant orders. -/
def petriCokernelEquiv (s : R) :
    (weightedDegreeTwo s ⧸ LinearMap.range (weightedPetri s)) ≃ₗ[R]
      R ⧸ Ideal.span {s} :=
  (Submodule.quotEquivOfEq _ _ (petri_residue_kernel s).symm).trans
    ((petriResidue s).quotKerEquivOfSurjective (petri_residue_surjective s))

theorem petri_cokernel_length (s : R) :
    Module.length R (weightedDegreeTwo s ⧸ LinearMap.range (weightedPetri s)) =
      Ring.ord R s := (petriCokernelEquiv s).length_eq

/-- Powers of a non-zero-divisor have additive quotient length, proved by
actual exact quotient sequences rather than a determinant valuation premise. -/
theorem principal_power_length {s : R} (hs : s ∈ nonZeroDivisors R) (N : ℕ) :
    Ring.ord R (s^N)=N • Ring.ord R s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ,Ring.ord_mul R hs,ih,succ_nsmul]

/-- A regular parameter with simple residue module gives exactly N.
For a DVR uniformizer the simple-residue premise holds automatically:
see `LooseEnds.weighted_petri_uniformizer_pow`. -/
theorem petri_power_length {s : R} (hs : s ∈ nonZeroDivisors R)
    [IsSimpleModule R (R ⧸ Ideal.span {s})] (N : ℕ) :
    Module.length R (weightedDegreeTwo (s^N) ⧸ LinearMap.range (weightedPetri (s^N)))=N := by
  rw [petri_cokernel_length,principal_power_length hs]
  simp [Ring.ord,Module.length_eq_one]

end ArithCoh.Parshin.IterationTwentyEight
