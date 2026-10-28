module

public import RequestProject.Jorgenson.ForwardJorgensonA0UnconditionalScalar
public import RequestProject.Jorgenson.ForwardJorgensonA0UnconditionalSpin

/-!
# Jorgenson §§5–6 unconditionally: a(0) from the actual operators on P¹

`ForwardJorgensonGenusZero` computes a(0) from the Dirichlet series `sphereZetaContinued`
(eigenvalues `n(n+1)`, multiplicity `2n+1`) and `sphereSpinorZeta` (eigenvalues `(k+1)²`,
multiplicity `2(k+1)`). Its "spectral input" is that these are the spectral zeta functions of
`Δ_O` and `Δ_S`. This module removes that input. Every quantity here is defined from the
operators' eigenspaces:

* `opLogDetO d = zetaLogDet (scalarOpZeta d)`: log det* of the Laplacian of `µ_d = e^d µ_ah`
  on functions. Its eigenspaces are the `C²` solutions of `e^{-d}(-Δ_S) f = λ f`.
* `opLogDetS d = zetaLogDet (spinOpZeta d)`: log det of the d-Laplacian of `µ_d` on
  `L²(O(-1))`. Its eigenspaces are spanned by polynomial eigen-sections.
* `opVolP1 d = ∫_ℂ ρ_d`: the area of `µ_d`.
* `opLogDetOc d`: log det* of `Δ^c = Δ/(2π)`.

`zetaLogDet` takes `-Re Z'(0)` for the unique holomorphic continuation `Z` of the spectral zeta
from `Re s > 1` to the slit half-plane `contDomain`.

The bridge theorems `opLogDetO_eq`, `opLogDetS_eq`, `opVolP1_eq` and `opLogDetOc_eq` identify
these with `logDetO`, `logDetS`, `volP1` and `logDetOc`. Then Prop 6.1, Lemma 6.2, (6.3), (6.4),
the §6 determinants, Thm 5.1, Thm 6.3 (`= jorgensonA0`) and the Additional Remark hold for the
actual operators. The metrics are µ_ah (`dAh`), µ_ca (`dCa`) and µ_Ar (`dAr`); see
`roundDensity_metrics`.
-/

@[expose] public noncomputable section

open Complex Real MeasureTheory

namespace ArithCoh.Jorgenson.ForwardSphere.A0Unconditional

open Spectrum

/-! ### Determinants and volumes of the actual operators -/

/-- log det* of the scalar Laplacian `Δ_O` of `µ_d = e^d µ_ah`, from its spectrum. -/
def opLogDetO (d : ℝ) : ℝ := zetaLogDet (scalarOpZeta d)

/-- log det of the spin Laplacian `Δ_S` (`S = O(-1)`) of `µ_d`, from its spectrum. -/
def opLogDetS (d : ℝ) : ℝ := zetaLogDet (spinOpZeta d)

/-- `vol(P¹, µ_d) = ∫_ℂ ρ_d dA`. -/
def opVolP1 (d : ℝ) : ℝ := ∫ z : ℂ, roundDensity d z

/-- `c_{Δ,µ_d}(P¹) = log(det*Δ_O / vol)`. -/
def opStructureConstP1 (d : ℝ) : ℝ := opLogDetO d - Real.log (opVolP1 d)

/-- Definition 1.3 for the actual operators: `a(0) = 4 (log det Δ_S + c_Δ/2)`. -/
def opA0 (d : ℝ) : ℝ := 4 * (opLogDetS d + opStructureConstP1 d / 2)

/-- log det* of the d^c-Laplacian `Δ^c = Δ_{µ_d}/(2π)`. Its spectrum is that of
`Δ_{µ_{d + log 2π}}` (`scalarEigenfunctions_dc`). -/
def opLogDetOc (d : ℝ) : ℝ := zetaLogDet (scalarOpZeta (d + Real.log (2 * π)))

theorem scalarEigenfunctions_dc (d l : ℝ) (f : C(S2, ℝ)) :
    f ∈ scalarEigenfunctions (d + Real.log (2 * π)) l ↔
      SphereSmooth f ∧ ∀ x, (Real.exp (-d) * -sphericalLaplacian f x) / (2 * π) = l * f x := by
  have h2π : Real.exp (-(d + Real.log (2 * π))) = Real.exp (-d) / (2 * π) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
    ring
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [h2π, div_mul_eq_mul_div]

/-! ### Bridge: the operator determinants are the ones of `ForwardJorgensonGenusZero` -/

theorem opLogDetO_eq (d : ℝ) : opLogDetO d = logDetO d :=
  zetaLogDet_eq (scalarOpZeta_continuation d)

theorem opLogDetS_eq (d : ℝ) : opLogDetS d = logDetS d :=
  zetaLogDet_eq (spinOpZeta_continuation d)

theorem opVolP1_eq (d : ℝ) : opVolP1 d = volP1 d := integral_roundDensity d

theorem opStructureConstP1_eq (d : ℝ) : opStructureConstP1 d = structureConstP1 d := by
  rw [opStructureConstP1, structureConstP1, opLogDetO_eq, opVolP1_eq]

theorem opA0_eq (d : ℝ) : opA0 d = deligneA0Jorgenson d := by
  rw [opA0, deligneA0Jorgenson, opLogDetS_eq, opStructureConstP1_eq]

theorem opLogDetOc_eq (d : ℝ) : opLogDetOc d = logDetOc d := by
  rw [opLogDetOc, ← opLogDetO, opLogDetO_eq, logDetOc, logDetO_eq, logDetO_eq]
  ring

/-- The continued operator zetas at `0`: `ζ_{Δ_O}(0) = -2/3`, `ζ_{Δ_S}(0) = -1/6`. -/
theorem opZeta_zero (d : ℝ) :
    zetaAtZero (scalarOpZeta d) = -2 / 3 ∧ zetaAtZero (spinOpZeta d) = -1 / 6 := by
  rw [zetaAtZero_eq (scalarOpZeta_continuation d), zetaAtZero_eq (spinOpZeta_continuation d),
    metricScaledZeta, metricScaledZeta, sphereZetaContinued_zero, sphereSpinorZeta_zero]
  simp

/-! ### Jorgenson §§5–6 for the actual operators -/

/-- **Proposition 6.1 (Vardi)**, unconditional: `6 log det*Δ_{O,ah} = -24ζ'(-1) + 3`. -/
theorem proposition_6_1_unconditional : 6 * opLogDetO dAh = -24 * zetaPrimeNegOne + 3 := by
  rw [opLogDetO_eq]; exact proposition_6_1

/-- **Lemma 6.2**, unconditional. -/
theorem lemma_6_2_unconditional (d₀ d : ℝ) :
    6 * opLogDetO (d₀ + d) - 6 * opLogDetO d₀ = 4 * d ∧
    Real.log (opVolP1 (d₀ + d)) - Real.log (opVolP1 d₀) = d ∧
    6 * opStructureConstP1 (d₀ + d) - 6 * opStructureConstP1 d₀ = -2 * d := by
  simp only [opLogDetO_eq, opVolP1_eq, opStructureConstP1_eq]
  exact lemma_6_2 d₀ d

/-- **(6.3) at g = 0**, unconditional: `-6 ζ_{Δ_O}(0) = 4`, for every metric `µ_d`. -/
theorem zetaO_zero_genus_zero_unconditional (d : ℝ) :
    -6 * zetaAtZero (scalarOpZeta d) = 4 := by
  rw [(opZeta_zero d).1]; norm_num

/-- **(6.4)**, unconditional: the volumes of `µ_ah`, `µ_ca`, `µ_Ar`. -/
theorem volumes_6_4_unconditional :
    Real.log (opVolP1 dAh) = Real.log 2 + Real.log (2 * π) ∧
    Real.log (opVolP1 dCa) = 0 ∧
    Real.log (opVolP1 dAr) = 1 + Real.log (2 * π) - Real.log 2 := by
  simp only [opVolP1_eq]; exact volumes_6_4

/-- **The §6 determinants**, unconditional (the constant for `µ_ca` is 3). -/
theorem determinants_section_6_unconditional :
    6 * opLogDetO dAh = -24 * zetaPrimeNegOne + 3 ∧
    6 * opLogDetO dCa = -24 * zetaPrimeNegOne + 3 - 4 * Real.log 2 - 4 * Real.log (2 * π) ∧
    6 * opLogDetO dAr = -24 * zetaPrimeNegOne + 7 - 8 * Real.log 2 := by
  simp only [opLogDetO_eq]; exact determinants_section_6

/-- **The §6 structure constants**, unconditional. -/
theorem structureConstants_section_6_unconditional :
    6 * opStructureConstP1 dAh =
      -24 * zetaPrimeNegOne + 3 - 6 * Real.log 2 - 6 * Real.log (2 * π) ∧
    6 * opStructureConstP1 dCa =
      -24 * zetaPrimeNegOne + 3 - 4 * Real.log 2 - 4 * Real.log (2 * π) ∧
    6 * opStructureConstP1 dAr =
      -24 * zetaPrimeNegOne + 1 - 2 * Real.log 2 - 6 * Real.log (2 * π) := by
  simp only [opStructureConstP1_eq]; exact structureConstants_section_6

/-- **Theorem 5.1**, unconditional: `log det Δ_{S,Ar} = c_{Δ,Ar}(P¹) + log 2π`. -/
theorem theorem_5_1_unconditional :
    opLogDetS dAr = opStructureConstP1 dAr + Real.log (2 * π) := by
  rw [opLogDetS_eq, opStructureConstP1_eq]; exact theorem_5_1

/-- Definition 1.3 is independent of the metric, for the actual operators. -/
theorem opA0_metric_independent (d d' : ℝ) : opA0 d = opA0 d' := by
  rw [opA0_eq, opA0_eq]; exact deligneA0Jorgenson_metric_independent d d'

open ArithCoh.Archimedean.Wentworth in
/-- **Theorem 6.3**, unconditional. -/
theorem theorem_6_3_unconditional (d : ℝ) :
    opA0 d = 6 * opStructureConstP1 dAr + 4 * Real.log (2 * π) ∧
    opA0 d = -24 * zetaPrimeNegOne + 1 - 2 * Real.log 2 - 2 * Real.log (2 * π) ∧
    opA0 d = jorgensonA0 zetaPrimeNegOne := by
  rw [opA0_eq, opStructureConstP1_eq]; exact theorem_6_3 d

open ArithCoh.Archimedean.Wentworth in
/-- **a(0) = `jorgensonA0`**, computed from the actual spectra of `Δ_O` and `Δ_S` on `P¹`,
for any metric `µ_d = e^d µ_ah`. -/
theorem jorgensonA0_unconditional (d : ℝ) : opA0 d = jorgensonA0 zetaPrimeNegOne :=
  (theorem_6_3_unconditional d).2.2

/-- **Additional Remark**, unconditional: `a(0) = 6 c_{Δ^c,Ar}(P¹)`. -/
theorem a0_eq_six_cDeltaC_Ar_unconditional (d : ℝ) :
    opA0 d = 6 * (opLogDetOc dAr - Real.log (opVolP1 dAr)) := by
  rw [opA0_eq, opLogDetOc_eq, opVolP1_eq]; exact a0_eq_six_cDeltaC_Ar d

/-! ### Summary of the spectral identifications used -/

/-- The spectral data entering a(0), all proved:
* the eigenspaces of `Δ_{µ_d}` are `H_n|_{S²}` (eigenvalue `e^{-d} n(n+1)`, dim `2n+1`), there are
  no others, and they form a Hilbert sum of `L²(S²)`;
* the eigenspaces of `Δ_{S,µ_d}` are `Esp k` (eigenvalue `e^{-d}(k+1)²`, dim `2(k+1)`), there are
  no others, and they form a Hilbert sum of `L²(S)`;
* the operator zeta functions are the rescaled Dirichlet series used by `ForwardJorgensonGenusZero`,
  continued by `metricScaledZeta d sphereZetaContinued` / `metricScaledZeta d sphereSpinorZeta`. -/
theorem spectral_inputs_discharged (d : ℝ) :
    (∀ n : ℕ, scalarEigenspace d (Real.exp (-d) * ((n : ℝ) * (n + 1))) = sphericalHarmonics n ∧
      Module.finrank ℝ (sphericalHarmonics n) = 2 * n + 1) ∧
    (∀ l : ℝ, (∀ n : ℕ, Real.exp d * l ≠ (n : ℝ) * (n + 1)) → scalarEigenspace d l = ⊥) ∧
    IsHilbertSum ℝ (fun n => harmonicL2 n) (fun n => (harmonicL2 n).subtypeₗᵢ) ∧
    (∀ k : ℕ, spinEigenspace d (spinEig d k) = SpinL2.Esp k ∧
      Module.finrank ℂ (SpinL2.Esp k) = 2 * (k + 1)) ∧
    (∀ l : ℝ, (∀ k : ℕ, l ≠ spinEig d k) → spinEigenspace d l = ⊥) ∧
    IsHilbertSum ℂ (fun k => spinEigenspace d (spinEig d k))
      (fun k => (spinEigenspace d (spinEig d k)).subtypeₗᵢ) ∧
    IsZetaContinuation (scalarOpZeta d) (metricScaledZeta d sphereZetaContinued) ∧
    IsZetaContinuation (spinOpZeta d) (metricScaledZeta d sphereSpinorZeta) :=
  ⟨fun n => ⟨scalarEigenspace_eigenvalue d n, finrank_sphericalHarmonics n⟩,
    scalarEigenspace_eq_bot d, isHilbertSum_harmonicL2,
    fun k => ⟨spinEigenspace_spinEig d k, SpinL2.finrank_Esp k⟩,
    spinEigenspace_eq_bot_of_pos d, isHilbertSum_spinEigenspace d,
    scalarOpZeta_continuation d, spinOpZeta_continuation d⟩

end ArithCoh.Jorgenson.ForwardSphere.A0Unconditional
