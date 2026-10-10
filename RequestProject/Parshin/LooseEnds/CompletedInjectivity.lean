import RequestProject.Parshin.PicardToricIntegration.CompletedChart

/-!
# Injectivity of the completed base map by residue slices

`PicardInvariantNormalization.completedCoverMap_injective` assumes the target
grading, `IsDomain (SeriesNode s)` and injectivity of `completedBaseMap`.
Here the base map is shown injective for **every** commutative ring and every
`s`, by comparing the nine cube-residue slices of
`expand φ = (UV - s) ψ`: the slices give `φ = (zq - s³) ψ₂₂`.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.LooseEnds
open PicardToricIntegration MvPowerSeries

variable {R : Type*} [CommRing R]

/-- Exponent shift produced by multiplying by `UV` and reading residue `r`. -/
def wrapExponent (r : CubeResidue) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if (r i).val = 0 then 1 else 0)
/-- The residue that `UV` moves onto `r`. -/
def predResidue (r : CubeResidue) : CubeResidue :=
  fun i => if (r i).val = 0 then 2 else ⟨(r i).val - 1, by omega⟩

lemma cubeSlice_sub (φ ψ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (φ - ψ) r = cubeSlice φ r - cubeSlice ψ r := by
  ext d
  change coeff _ (φ - ψ) = coeff _ φ - coeff _ ψ
  exact map_sub _ _ _

lemma cubeSlice_C_mul (a : R) (ψ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (C a * ψ) r = C a * cubeSlice ψ r := by
  ext d
  rw [coeff_C_mul]
  change coeff _ (C a * ψ) = a * coeff _ ψ
  exact coeff_C_mul _ _ _

lemma XX_eq : (MvPowerSeries.X 0 * MvPowerSeries.X 1 : BivariateSeries R) =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  change monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single 1 1) 1 = _
  rw [monomial_mul_monomial, one_mul]

/-- Slice of a `UV`-multiple: `UV` shifts residues down by one, wrapping
through a factor of `z` or `q`. -/
lemma cubeSlice_XX_mul (ψ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (MvPowerSeries.X 0 * MvPowerSeries.X 1 * ψ) r =
      monomial (wrapExponent r) 1 * cubeSlice ψ (predResidue r) := by
  ext d
  rw [XX_eq, coeff_monomial_mul]
  change coeff _ (monomial _ 1 * ψ) = _
  rw [coeff_monomial_mul, one_mul, one_mul]
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have hle : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ residueExponent r + 3 • d) ↔
      wrapExponent r ≤ d := by
    simp only [Finsupp.le_def, Fin.forall_fin_two, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, residueExponent, wrapExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
      Finsupp.single_apply]
    simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide,
      show ((0 : Fin 2) = 1) = False from by decide, ite_false]
    constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨?_, ?_⟩ <;> split_ifs at * <;> omega
  by_cases h : wrapExponent r ≤ d
  · rw [if_pos (hle.mpr h), if_pos h]
    have hexp : residueExponent r + 3 • d - (Finsupp.single 0 1 + Finsupp.single 1 1) =
        residueExponent (predResidue r) + 3 • (d - wrapExponent r) := by
      ext i
      have hi := (Finsupp.le_def.mp h) i
      have hsi : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) i = 1 := by
        fin_cases i <;> simp
      have hri := (r i).isLt
      rw [Finsupp.tsub_apply, hsi]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
        residueExponent, wrapExponent, predResidue,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hi ⊢
      split_ifs at hi ⊢ with hc
      · rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]; omega
      · simp only [Fin.val_mk]; omega
    rw [hexp]
    rfl
  · rw [if_neg (fun h' => h (hle.mp h')), if_neg h]

lemma cubeSlice_expand (φ : BivariateSeries R) :
    cubeSlice (expand 3 (by decide) φ) 0 = φ := by
  ext d
  change coeff (residueExponent 0 + 3 • d) (expand 3 (by decide) φ) = coeff d φ
  have : residueExponent (0 : CubeResidue) = 0 := by
    ext i; simp [residueExponent]
  rw [this, zero_add, coeff_expand_smul]

lemma cubeSlice_node_mul (s : R) (ψ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (seriesNodeEquation s * ψ) r =
      monomial (wrapExponent r) 1 * cubeSlice ψ (predResidue r) - C s * cubeSlice ψ r := by
  rw [seriesNodeEquation, sub_mul, cubeSlice_sub, cubeSlice_C_mul, cubeSlice_XX_mul]

/-- The residue-slice identity: a cube-expanded series in the node ideal comes
from the node ideal one level down, with explicit cofactor `ψ₂₂`. -/
theorem expand_node_factor (s : R) (φ ψ : BivariateSeries R)
    (h : expand 3 (by decide) φ = seriesNodeEquation s * ψ) :
    φ = seriesNodeEquation (s^3) * cubeSlice ψ ![2,2] := by
  have e0 := congrArg (fun t => cubeSlice t 0) h
  have e1 := congrArg (fun t => cubeSlice t ![1,1]) h
  have e2 := congrArg (fun t => cubeSlice t ![2,2]) h
  simp only [cubeSlice_node_mul] at e0 e1 e2
  rw [cubeSlice_expand] at e0
  have hw0 : wrapExponent (0 : CubeResidue) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [wrapExponent]
  have hw1 : wrapExponent (![1,1] : CubeResidue) = 0 := by
    ext i; fin_cases i <;> simp [wrapExponent]
  have hw2 : wrapExponent (![2,2] : CubeResidue) = 0 := by
    ext i; fin_cases i <;> simp [wrapExponent]
  have hp0 : predResidue (0 : CubeResidue) = ![2,2] := by
    funext i; fin_cases i <;> rfl
  have hp1 : predResidue (![1,1] : CubeResidue) = 0 := by
    funext i; fin_cases i <;> rfl
  have hp2 : predResidue (![2,2] : CubeResidue) = ![1,1] := by
    funext i; fin_cases i <;> rfl
  have hslice2 : cubeSlice (expand 3 (by decide) φ) ![1,1] = 0 ∧
      cubeSlice (expand 3 (by decide) φ) ![2,2] = 0 := by
    constructor
    · ext d
      rw [map_zero]
      change coeff _ (expand 3 (by decide) φ) = 0
      exact coeff_expand_of_not_dvd 3 (by decide) φ (i := 0) (by simp [residueExponent]; omega)
    · ext d
      rw [map_zero]
      change coeff _ (expand 3 (by decide) φ) = 0
      exact coeff_expand_of_not_dvd 3 (by decide) φ (i := 0) (by simp [residueExponent]; omega)
  rw [hslice2.1] at e1
  rw [hslice2.2] at e2
  rw [hw0, hp0, ← XX_eq] at e0
  rw [hw1, hp1, monomial_zero_one, one_mul] at e1
  rw [hw2, hp2, monomial_zero_one, one_mul] at e2
  rw [seriesNodeEquation, map_pow]
  linear_combination e0 + C s * e1 + C s ^ 2 * e2

/-- The completed base map `z ↦ U³, q ↦ V³` is injective, over any ring. -/
theorem completedBaseMap_injective (s : R) : Function.Injective (completedBaseMap s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [completedBaseMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  obtain ⟨ψ, hψ⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Ideal.Quotient.eq_zero_iff_mem, expand_node_factor s φ ψ (by rw [← hψ, mul_comm])]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end ArithCoh.Parshin.LooseEnds
