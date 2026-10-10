module

public import RequestProject.Parshin.PetriChiLedger
public import RequestProject.Parshin.ParshinAdapter
public import RequestProject.Archimedean.M5DeltaDefect
public import RequestProject.Mumford.WeierstrassDiscriminant
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# One end-to-end arithmetic curve (roadmap milestone M6, "medium")

We run ONE concrete stable arithmetic curve through the whole Parshin
pipeline, closing it end to end:

* **The curve.** `e2eCurve`: genus 3, non-hyperelliptic, two nodes of
  thicknesses 2 and 3 with residue degrees 1 and 2 (so `Dthick = 8`,
  `Rcontracted = 3` — kept separate per the ground rule), one real embedding.
* **The inputs.** Every `ExternalInputs` field is discharged:
  - `chi_finite` via M4's `chi_finite_discharge` (`chiDiv = 2·Ind + 2·Dthick`,
    from the Petri matrix data);
  - `chi_arch` via M4's `chi_arch_discharge` (archimedean χ-norm sum);
  - `chi_degree` via M4's `chi_degree_discharge` (product formula, named);
  - `Ind` via M4's `petriInd` (Petri cokernel valuation sum);
  - `S` via M4's `archChiSum` built by `archimedeanChiDataOfScalars` from the
    χ-scalars and the M5 metrized-Deligne-pairing generator norms;
  - `deltaF` via M5's `m5DeltaF` (decision A: archimedean norm defect of the
    integral Mumford isomorphism — a DEFINITION, not an input);
  - the Mumford degree split, Deligne-pairing degree, and discriminant degree
    as named hypotheses (M3's powered Mumford comparison and
    `discriminant_order_m1_nodes` cited; the discriminant order formula is
    additionally PROVED on the concrete node data below).
* **The theorems.** `(N)` via `arithmetic_noether`, `(M)` via
  `petri_modular_ledger`, and the three adapter discharges
  (`discharge_noether`, `discharge_modular`, `same_metric_ledger`) feeding the
  ~84 consumer files.

The named hypotheses are exactly the genuinely open geometric inputs,
packaged in `EndToEndData`: the Petri matrix (`PetriData`), the product
formula (`ChiProductFormula`), the Mumford degree identities (M3's B1 input),
and the M5 archimedean metric scalars. Decisions A (δF frozen), B1
(numerical), C (L ∈ {𝒪, ω, ω²}) respected. `Dthick` separate from
`Rcontracted`. De Jong Prop 9.6 never cited.
-/

@[expose] public section

noncomputable section

open NumberField
open ArithCoh.Parshin
open ArithCoh.Parshin.PetriChi
open ArithCoh.Archimedean
open ArithCoh.Mumford
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder
open scoped BigOperators

namespace ArithCoh.Parshin.EndToEnd

variable {K : Type*} [Field K] [NumberField K]

/-! ## The concrete curve -/

/-- Node thicknesses: 2 and 3. -/
def e2eThick : Fin 2 → ℕ := ![2, 3]

/-- Node residue degrees: 1 and 2. -/
def e2eRes : Fin 2 → ℕ := ![1, 2]

/-- The two nodes of the concrete curve. -/
def e2eNode : Fin 2 → CurveNode := fun i =>
  { thickness := e2eThick i
    residueDeg := e2eRes i
    thickness_pos := by
      fin_cases i <;> norm_num [e2eThick, Matrix.cons_val_zero, Matrix.cons_val_one]
    residueDeg_pos := by
      fin_cases i <;> norm_num [e2eRes, Matrix.cons_val_zero, Matrix.cons_val_one] }

/-- **The concrete end-to-end curve.** Genus 3, non-hyperelliptic, two nodes
(thicknesses 2, 3; residue degrees 1, 2), one real embedding. -/
def e2eCurve : StableArithmeticCurve where
  genus := 3
  genus_pos := by norm_num
  numNodes := 2
  nodes := e2eNode
  numRealEmbed := 1
  numComplexEmbed := 0
  nonhyperelliptic := True

/-- `Dthick = 2·1 + 3·2 = 8` on the concrete curve. -/
theorem e2e_dthick : Dthick e2eCurve = 8 := by
  simp only [Dthick, Fin.sum_univ_two, e2eCurve, e2eNode, e2eThick, e2eRes,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `Rcontracted = 1 + 2 = 3` on the concrete curve (kept separate from `Dthick`). -/
theorem e2e_rcontracted : Rcontracted e2eCurve = 3 := by
  simp only [Rcontracted, Fin.sum_univ_two, e2eCurve, e2eNode, e2eRes,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The thickness bridge on the concrete curve: `D − R = 5 = (2−1)·1 + (3−1)·2`. -/
theorem e2e_thickness_bridge : Dthick e2eCurve - Rcontracted e2eCurve = 5 := by
  rw [e2e_dthick, e2e_rcontracted]
  norm_num

/-! ## The named geometric inputs, packaged -/

/-- **End-to-end data.** The named geometric inputs for the concrete curve:
the Petri matrix, the M5 metrized lines and Mumford scalar (decision A), the
Mumford degree data (M3's B1 input), the M5 archimedean χ-metric data, and
the product formula. Everything else is proved. -/
structure EndToEndData (K : Type*) [Field K] [NumberField K] where
  /-- The Petri matrix (geometric input): the actual Petri map on the stable
  model, with nonzero determinant. Cited, not proved (it is the map itself). -/
  petri : PetriData K
  /-- M5 metrized lines: `λ^12` with the L² metric, `⟨ω,ω⟩ ⊗ 𝒪(Δ)` with the
  Arakelov metric. -/
  lam12 : M5MetrizedLine
  target : M5MetrizedLine
  /-- The scalar of the Mumford isomorphism (MUM-glob, proved elsewhere). -/
  muScalar : ℂ
  hmu : muScalar ≠ 0
  /-- The Faltings height and the Mumford degree data (M3's B1 powered
  comparison, cited as the numerical input). -/
  hF : ℝ
  W : ℝ
  DPdeg : ℝ
  DDdeg : ℝ
  hMumSplit : 12 * hF = DPdeg + DDdeg
  hDPdeg : DPdeg = W - 4 * (e2eCurve.genus : ℝ) * Real.log (2 * Real.pi)
  hDDdeg : DDdeg = Dthick e2eCurve + m5DeltaF lam12 target muScalar
  /-- M5 archimedean metric data for the χ-section: its scalar coordinates
  (nonzero) and the metrized-Deligne-pairing generator norms (positive). -/
  chiScalar : Fin (e2eCurve.numRealEmbed + e2eCurve.numComplexEmbed) → ℂ
  hne : ∀ i, chiScalar i ≠ 0
  genNorm : Fin (e2eCurve.numRealEmbed + e2eCurve.numComplexEmbed) → ℝ
  hgen : ∀ i, 0 < genNorm i
  /-- The product formula for the χ-section (named hypothesis). -/
  PF : ChiProductFormula e2eCurve petri
    (archimedeanChiDataOfScalars e2eCurve chiScalar hne genNorm hgen)
  /-- The product formula's height is the Faltings height. -/
  hPFh : PF.hF = hF

/-- The archimedean χ-data, from the M5 norm formula. -/
noncomputable def e2eArchData (D : EndToEndData K) : ArchimedeanChiData e2eCurve :=
  archimedeanChiDataOfScalars e2eCurve D.chiScalar D.hne D.genNorm D.hgen

/-! ## The discharged input record -/

/-- **The full discharged record.** Every `ExternalInputs` field for the
concrete curve: χ-side from M4, δF from M5's definition, Mumford degrees
from the named M3 inputs. -/
noncomputable def e2eInputs (D : EndToEndData K) : ExternalInputs e2eCurve where
  hF := D.hF
  W := D.W
  deltaF := m5DeltaF D.lam12 D.target D.muScalar
  Ind := (petriInd D.petri : ℝ)
  S := archChiSum e2eCurve (e2eArchData D)
  DPdeg := D.DPdeg
  DDdeg := D.DDdeg
  chiDiv := (chiSectionOfPetri e2eCurve D.petri).chiDiv
  chiArch := archChiSum e2eCurve (e2eArchData D)
  mumford_deg_split := D.hMumSplit
  deligne_pairing_deg := D.hDPdeg
  discriminant_deg := D.hDDdeg
  chi_finite := chi_finite_discharge e2eCurve D.petri
  chi_arch := chi_arch_discharge e2eCurve (e2eArchData D) rfl rfl
  chi_degree := by
    have h := chi_degree_discharge e2eCurve D.petri (e2eArchData D) D.PF
    rwa [D.hPFh] at h

/-! ## (N) and (M) end to end -/

/-- **(N) end-to-end.** For the concrete curve:
`12·hF = W + Dthick + δF − 4g·log(2π)`, with `δF` from M5's definition. -/
theorem e2e_noether (D : EndToEndData K) :
    12 * D.hF = D.W + Dthick e2eCurve + m5DeltaF D.lam12 D.target D.muScalar
      - 4 * (e2eCurve.genus : ℝ) * Real.log (2 * Real.pi) :=
  arithmetic_noether e2eCurve (e2eInputs D)

/-- **(M) end-to-end.** For the concrete curve:
`18·hF = 2·Ind + 2·Dthick − S`, with `Ind` from M4's Petri cokernel and `S`
from M4's archimedean χ-norm sum. -/
theorem e2e_modular (D : EndToEndData K) :
    18 * D.hF = 2 * (petriInd D.petri : ℝ) + 2 * Dthick e2eCurve
      - archChiSum e2eCurve (e2eArchData D) :=
  petri_modular_ledger e2eCurve (e2eInputs D) rfl trivial

/-! ## Adapter discharges for the consumers -/

/-- Adapter discharge of `noether` (the Multipoint consumer shape) on the
concrete curve. -/
theorem e2e_discharge_noether (D : EndToEndData K) :
    noether (e2eCurve.genus : ℝ) D.hF D.W (Dthick e2eCurve)
      (m5DeltaF D.lam12 D.target D.muScalar) :=
  discharge_noether e2eCurve (e2eInputs D)

/-- Adapter discharge of `hmodular` (the IterationEighteen consumer shape) on
the concrete curve. -/
theorem e2e_discharge_modular (D : EndToEndData K) :
    18 * D.hF = 2 * (petriInd D.petri : ℝ) + 2 * Dthick e2eCurve
      - archChiSum e2eCurve (e2eArchData D) :=
  discharge_modular e2eCurve (e2eInputs D) rfl trivial

/-- The shared metric ledger on the concrete curve: one archimedean
correction `d`, determined by the same `δF` as in (N). -/
theorem e2e_same_metric_ledger (D : EndToEndData K) :
    ∃ d : ℝ, d = m5DeltaF D.lam12 D.target D.muScalar
          - 4 * (e2eCurve.genus : ℝ) * Real.log (2 * Real.pi)
        ∧ 12 * D.hF = D.W + Dthick e2eCurve + d :=
  same_metric_ledger e2eCurve (e2eInputs D)

/-! ## Discriminant and Weierstrass threading -/

/-- **M3's discriminant order on the concrete node data (proved).** The
discriminant divisor built from the two nodes has order `Σ e_z·f_z` at the
bad place: the finite input behind `discriminant_deg`. -/
theorem e2e_discriminant_order
    (v w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [Decidable (w = v)] :
    FractionalIdeal.count K w
        (divisorIdeal K (discriminantDivisor v
          (fun i : Fin e2eCurve.numNodes => (e2eCurve.nodes i).thickness)
          (fun i : Fin e2eCurve.numNodes => (e2eCurve.nodes i).residueDeg)))
      = if w = v then
          ∑ i : Fin e2eCurve.numNodes,
            (((e2eCurve.nodes i).thickness * (e2eCurve.nodes i).residueDeg : ℕ) : ℤ)
        else 0 :=
  discriminant_order_m1_nodes e2eCurve v w

/-- **The Weierstrass discriminant scales with weight 12 (fixture).** The
source of the `12` in the Mumford/Noether ledgers, wired into the
end-to-end file. -/
theorem e2e_weierstrass_weight12 {R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ a₆ u : R) :
    weierstrassDelta (u * a₁) (u ^ 2 * a₂) (u ^ 3 * a₃) (u ^ 4 * a₄) (u ^ 6 * a₆)
      = u ^ 12 * weierstrassDelta a₁ a₂ a₃ a₄ a₆ :=
  weierstrassDelta_weight12 a₁ a₂ a₃ a₄ a₆ u

end ArithCoh.Parshin.EndToEnd
