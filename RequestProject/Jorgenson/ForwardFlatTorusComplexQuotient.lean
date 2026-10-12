module

public import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Complex-period quotient and the actual unit-torus coordinates

This constructs the coordinate map, proves its kernel consists exactly of
integer combinations of the complex periods, and descends to an additive
quotient equivalence. Topological and geometric measure identification are
separate proof obligations. Evidence is tracked in the exact source receipt.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Inverse flat coordinates, reduced modulo the actual integer subgroup. -/
def flatComplexCoordinatesHom (a b : ℝ) (hb : b ≠ 0) :
    ℂ →+ (Fin 2 → UnitAddCircle) where
  toFun z := ![((flatPeriodCoordinateEquiv a b hb).symm z).1,
    ((flatPeriodCoordinateEquiv a b hb).symm z).2]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' := by
    intro z w
    ext i
    fin_cases i <;> simp [map_add, AddCircle.coe_add]

theorem flatComplexCoordinatesHom_continuous (a b : ℝ) (hb : b ≠ 0) :
    Continuous (flatComplexCoordinatesHom a b hb) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_fst.comp (flatPeriodCoordinateEquiv a b hb).symm.continuous)
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_snd.comp (flatPeriodCoordinateEquiv a b hb).symm.continuous)

/-- The actual kernel lattice, characterized by the period generators below. -/
def flatComplexPeriodLattice (a b : ℝ) (hb : b ≠ 0) : AddSubgroup ℂ :=
  (flatComplexCoordinatesHom a b hb).ker

theorem flatComplexPeriodLattice_mem_iff (a b : ℝ) (hb : b ≠ 0) (z : ℂ) :
    z ∈ flatComplexPeriodLattice a b hb ↔
      ∃ m n : ℤ, z = (m : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) * (n : ℂ) := by
  let e := flatPeriodCoordinateEquiv a b hb
  change flatComplexCoordinatesHom a b hb z = 0 ↔ _
  constructor
  · intro hz
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    change (((e.symm z).1 : ℝ) : UnitAddCircle) = 0 at h0
    change (((e.symm z).2 : ℝ) : UnitAddCircle) = 0 at h1
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    have hp : e.symm z = ((m : ℝ), (n : ℝ)) := by
      apply Prod.ext
      · simpa using hm.symm
      · simpa using hn.symm
    refine ⟨m, n, ?_⟩
    have he := e.apply_symm_apply z
    rw [hp] at he
    simpa [e, flatPeriodCoordinateEquiv, flatPeriodCoordinate] using he.symm
  · rintro ⟨m, n, rfl⟩
    have he := e.symm_apply_apply ((m : ℝ), (n : ℝ))
    change e.symm ((m : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) * (n : ℂ)) = _ at he
    ext i
    fin_cases i
    · change (((e.symm _).1 : ℝ) : UnitAddCircle) = 0
      rw [he]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
    · change (((e.symm _).2 : ℝ) : UnitAddCircle) = 0
      rw [he]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

/-- Every actual unit-torus point has a complex-period representative. -/
theorem flatComplexCoordinatesHom_surjective (a b : ℝ) (hb : b ≠ 0) :
    Function.Surjective (flatComplexCoordinatesHom a b hb) := by
  intro q
  refine ⟨flatPeriodCoordinateEquiv a b hb ((q 0).out, (q 1).out), ?_⟩
  ext i
  fin_cases i <;>
    simp [flatComplexCoordinatesHom, Quotient.out_eq]

/-- The quotient by the proved period lattice is the Fourier torus carrier. -/
def flatComplexQuotientEquiv (a b : ℝ) (hb : b ≠ 0) :
    (ℂ ⧸ flatComplexPeriodLattice a b hb) ≃+ (Fin 2 → UnitAddCircle) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (flatComplexCoordinatesHom a b hb)
    (flatComplexCoordinatesHom_surjective a b hb)

end ArithCoh.Jorgenson.ForwardFlatTorus
