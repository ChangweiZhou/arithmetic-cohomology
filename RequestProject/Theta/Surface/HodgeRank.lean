module

public import RequestProject.Theta.Surface.Bilinear
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Genus equals the rank of the marking (milestone T5, abstract atlas)

T4 gives `genus S ≤ card κ` for any symplectic marking. The reverse inequality is Hodge-level:
it is the existence of holomorphic forms. We isolate exactly that input as one named Prop,

  `HarmonicPeriodsExist S m`: for all real vectors `u, v : κ → ℝ` there is a holomorphic form `ω`
  with `Re ∫_{aᵢ} ω = uᵢ` and `Re ∫_{bᵢ} ω = vᵢ`

(the Hodge–Weyl theorem: every real cohomology class, prescribed by its periods on the symplectic
basis `aᵢ, bᵢ`, is represented by the harmonic form `Re ω`), and prove

* `card_le_genus_of_harmonicPeriodsExist`: `card κ ≤ genus S` (an `ℝ`-linear surjection
  `holForms S → ℝ^{κ ⊕ κ}`, and `dim_ℝ holForms = 2 genus`);
* `genusEqMarkingCard_of_harmonicPeriodsExist`, `riemannBilinear_of_harmonicPeriodsExist`;
* `harmonicPeriodsExist_of_genusEqMarkingCard` (the converse, solving `Re(Ω c) = v` with
  `Im Ω` invertible), so `genusEqMarkingCard_iff_harmonicPeriodsExist`: the isolated Prop is
  *equivalent* to `GenusEqMarkingCard`, and is the whole remaining content of T5.

The X_σ route (`GenusEqMarkingCard` from ThetaFamily's period lattice of rank `2·dim`) needs the
unbuilt `ThetaFamily/Abel*` closure and the bridge `holForms (ofComplexFibre …) ≃ₗ
ComplexFibreUnitCorrectedHolomorphicOneForms`; it is not attempted here.
-/

@[expose] public noncomputable section

open Set Complex Matrix Module

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

variable (S) in
/-- **Hodge–Weyl input of T5**: holomorphic forms with arbitrary prescribed real periods on the
marking loops exist. -/
def HarmonicPeriodsExist (m : SymplecticMarking S κ) : Prop :=
  ∀ u v : κ → ℝ, ∃ f : holForms S, ∀ i, (m.A i f).re = u i ∧ (m.B i f).re = v i

/-- The real-period map `ω ↦ (Re Aᵢ ω, Re Bᵢ ω)`. -/
def realPeriods (m : SymplecticMarking S κ) : holForms S →ₗ[ℝ] (κ ⊕ κ → ℝ) :=
  LinearMap.pi (Sum.elim (fun i => Complex.reLm ∘ₗ (m.A i).restrictScalars ℝ)
    (fun i => Complex.reLm ∘ₗ (m.B i).restrictScalars ℝ))

theorem realPeriods_surjective {m : SymplecticMarking S κ} (h : HarmonicPeriodsExist S m) :
    Function.Surjective (realPeriods m) := by
  intro w
  obtain ⟨f, hf⟩ := h (w ∘ Sum.inl) (w ∘ Sum.inr)
  refine ⟨f, funext fun x => ?_⟩
  rcases x with i | i
  · exact (hf i).1
  · exact (hf i).2

/-- **`card κ ≤ genus S`** from the Hodge–Weyl input. -/
theorem card_le_genus_of_harmonicPeriodsExist [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : HarmonicPeriodsExist S m) : Fintype.card κ ≤ genus S := by
  haveI := m.holForms_finiteDimensional
  haveI : FiniteDimensional ℝ (holForms S) := Module.Finite.trans ℂ (holForms S)
  have hle := LinearMap.finrank_range_le (realPeriods m)
  rw [LinearMap.range_eq_top.2 (realPeriods_surjective h), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, finrank_real_of_complex] at hle
  rw [genus]
  omega

theorem genusEqMarkingCard_of_harmonicPeriodsExist [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : HarmonicPeriodsExist S m) : GenusEqMarkingCard S m :=
  le_antisymm m.genus_le_card (card_le_genus_of_harmonicPeriodsExist h)

/-- **Riemann's bilinear relations** from the Hodge–Weyl input. -/
theorem riemannBilinear_of_harmonicPeriodsExist [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : HarmonicPeriodsExist S m) : RiemannBilinear S m :=
  riemannBilinear_of_card m (genusEqMarkingCard_of_harmonicPeriodsExist h)

/-- Conversely, `genus S = card κ` gives forms with arbitrary real periods. -/
theorem harmonicPeriodsExist_of_genusEqMarkingCard [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : GenusEqMarkingCard S m) : HarmonicPeriodsExist S m := by
  obtain ⟨Ω, f, hA, hB⟩ := normalizedBasisExists_of_card m h
  have hN : IsNormalizedPeriodMatrix S m Ω := ⟨f, hA, hB⟩
  have hdet : IsUnit (Ω.map Complex.im).det := hN.im_posDef.det_pos.ne'.isUnit
  set Y := Ω.map Complex.im
  set X := Ω.map Complex.re
  intro u v
  set t : κ → ℝ := Y⁻¹ *ᵥ (X *ᵥ u - v)
  have hYt : Y *ᵥ t = X *ᵥ u - v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set c : κ → ℂ := fun j => (u j : ℂ) + (t j : ℂ) * I
  refine ⟨∑ j, c j • f j, fun i => ⟨?_, ?_⟩⟩
  · simp [map_sum, hA, c]
  · have hBi : m.B i (∑ j, c j • f j) = ∑ j, Ω i j * c j := by
      simp [map_sum, hB, mul_comm]
    rw [hBi, Complex.re_sum]
    have := congrFun hYt i
    simp only [mulVec, dotProduct, Pi.sub_apply] at this
    have hre : ∀ j, (Ω i j * c j).re = X i j * u j - Y i j * t j := by
      intro j
      simp [c, Complex.mul_re, X, Y]
    simp only [hre, Finset.sum_sub_distrib]
    linarith

/-- **T5 reduced to one Prop**: `genus S = card κ` iff the Hodge–Weyl input holds. -/
theorem genusEqMarkingCard_iff_harmonicPeriodsExist [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) : GenusEqMarkingCard S m ↔ HarmonicPeriodsExist S m :=
  ⟨harmonicPeriodsExist_of_genusEqMarkingCard, genusEqMarkingCard_of_harmonicPeriodsExist⟩

/-- The real-period map is injective: a form whose A- and B-periods are all purely imaginary is
zero (by (β), `⟨ω, ω⟩ = Σ (Re Aᵢ Im Bᵢ − Im Aᵢ Re Bᵢ)`). -/
theorem realPeriods_injective [CompactSpace M] [T2Space M] (m : SymplecticMarking S κ) :
    Function.Injective (realPeriods m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hA : ∀ i, m.A i f = (((m.A i f).im : ℝ) : ℂ) * I := fun i => by
    have h0 : (m.A i f).re = 0 := congrFun hf (Sum.inl i)
    apply Complex.ext <;> simp [h0]
  have hB : ∀ i, m.B i f = (((m.B i f).im : ℝ) : ℂ) * I := fun i => by
    have h0 : (m.B i f).re = 0 := congrFun hf (Sum.inr i)
    apply Complex.ext <;> simp [h0]
  obtain ⟨P⟩ := exists_chartPartition S
  refine eq_zero_of_formInner_self_eq_zero S P ?_
  rw [m.inner_eq_AB P f f]
  have hterm : ∀ i, m.A i f * (starRingEnd ℂ) (m.B i f) -
      m.B i f * (starRingEnd ℂ) (m.A i f) = 0 := fun i => by
    rw [hA i, hB i]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp [hterm]

/-- The Hodge–Weyl input is exactly the inequality `card κ ≤ genus S`. -/
theorem harmonicPeriodsExist_iff_card_le_genus [CompactSpace M] [T2Space M]
    (m : SymplecticMarking S κ) : HarmonicPeriodsExist S m ↔ Fintype.card κ ≤ genus S :=
  ⟨card_le_genus_of_harmonicPeriodsExist, fun h =>
    harmonicPeriodsExist_of_genusEqMarkingCard (le_antisymm m.genus_le_card h)⟩

end ArithCoh.Theta
