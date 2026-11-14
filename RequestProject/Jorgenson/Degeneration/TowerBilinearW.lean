module

public import RequestProject.Theta.Surface.LoopAreaAnalytic

/-!
# The smooth bilinear relation (W) for a symplectic marking

Piece (3) of route D §5 (`TOWER_INTERSECTION_DESIGN.md`): for a symplectic marking `m` of a
compact surface with the (`C^∞`) Hodge input, and closed `C^∞` real 1-forms `σ, τ`,

  `∫_M σ ∧ τ = Σᵢ (Aᵢσ · Bᵢτ − Bᵢσ · Aᵢτ)`

(`formWedge_eq_marking_periods`), where `Aᵢσ = σ.chainPeriod (m.a i).chain` etc.

Proof: Hodge-decompose `σ = Re (f dz) + dφ`, `τ = Re (g dz) + dψ`. The exact parts change neither
the wedge integral (Stokes, `formWedge_add_exact`) nor the loop periods
(`sum_period_sub_re_chainIntegral_eq_zero`). For the harmonic parts,
`∫ Re f ∧ Re g = Im ⟨f, g⟩` (`formWedge_realPartForm`), which is computed from the marking's (β)
(`inner_eq`), and the real part of (α) (`holo_alt`) converts the `Im·Im` terms into `Re·Re`.
-/

@[expose] public noncomputable section

open Set Complex
open scoped ContDiff ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerBilinearW

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **Harmonic representative.** Under the Hodge input, a closed `C^∞` form `σ` is
`Re (f dz) + dφ` with `φ` chart-smooth. -/
theorem exists_realPart_add_dForm (hH : HodgeDecompositionExistsSmooth S) (σ : SmoothRealForm S)
    (hσ : σ.IsClosedForm) :
    ∃ (f : holForms S) (φ : M → ℝ) (_ : ChartSmooth S φ),
      (∀ i, ∀ z ∈ (S.chart i).target,
        σ.coeff i z = (realPartForm f).toSmooth.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z) ∧
      ∀ γ : ChartLoop S, σ.chainPeriod γ.chain = (chainIntegral S γ f).re := by
  obtain ⟨f, φ, hφ⟩ := hH σ hσ
  have hsm : ChartSmooth S φ := fun i => by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen (S.chart i).open_target]
    refine ⟨fun z hz => (hφ i z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact ((σ.smooth i).sub ((realPartForm f).toSmooth.smooth i)).congr fun z hz =>
      (hφ i z hz).fderiv
  refine ⟨f, φ, hsm, fun i z hz => ?_, fun γ => ?_⟩
  · rw [(hφ i z hz).fderiv]
    change σ.coeff i z = reMulCLM (f.1 i z) + (σ.coeff i z - reMulCLM (f.1 i z))
    abel
  · exact sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero σ.coeff
      (fun i => (σ.smooth i).continuousOn) f φ hφ γ)

/-- **Riemann's bilinear relation for real parts.** For a symplectic marking,
`Im ⟨f, g⟩ = Σᵢ (Re Aᵢf · Re Bᵢg − Re Bᵢf · Re Aᵢg)`. -/
theorem im_formInner_eq_marking {κ : Type w} [Fintype κ] (m : SymplecticMarking S κ)
    (P : ChartPartition S) (f g : holForms S) :
    (formInner S P f g).im =
      ∑ i, ((chainIntegral S (m.a i).toChartLoop f).re *
          (chainIntegral S (m.b i).toChartLoop g).re -
        (chainIntegral S (m.b i).toChartLoop f).re *
          (chainIntegral S (m.a i).toChartLoop g).re) := by
  have hβ := m.inner_eq P f g
  have hα := congrArg Complex.re (m.holo_alt f g)
  rw [hβ]
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.zero_re] at hα
  simp only [Complex.mul_im, Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im,
    Complex.re_sum, Complex.im_sum, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  norm_num
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hα ⊢
  linarith

/-- **The smooth bilinear relation (W).** For a symplectic marking `m` of a compact surface with the
`C^∞` Hodge input, and closed `C^∞` real 1-forms `σ, τ`:
`∫_M σ ∧ τ = Σᵢ (Aᵢσ · Bᵢτ − Bᵢσ · Aᵢτ)`. -/
theorem formWedge_eq_marking_periods [CompactSpace M] (hH : HodgeDecompositionExistsSmooth S)
    {κ : Type w} [Fintype κ] (m : SymplecticMarking S κ) (P : SmoothChartPartition S)
    (σ τ : SmoothRealForm S) (hσ : σ.IsClosedForm) (hτ : τ.IsClosedForm) :
    formWedge S P.toChartPartition σ τ =
      ∑ i, (σ.chainPeriod (m.a i).chain * τ.chainPeriod (m.b i).chain -
        σ.chainPeriod (m.b i).chain * τ.chainPeriod (m.a i).chain) := by
  obtain ⟨f, φ, hφ, hσe, hσp⟩ := exists_realPart_add_dForm hH σ hσ
  obtain ⟨g, ψ, hψ, hτe, hτp⟩ := exists_realPart_add_dForm hH τ hτ
  have hf := RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)
  have h1 : formWedge S P.toChartPartition σ τ =
      formWedge S P.toChartPartition (realPartForm f).toSmooth τ :=
    formWedge_add_exact P _ σ τ hτ hφ hσe
  have h2 : formWedge S P.toChartPartition τ (realPartForm f).toSmooth =
      formWedge S P.toChartPartition (realPartForm g).toSmooth (realPartForm f).toSmooth :=
    formWedge_add_exact P _ τ _ hf hψ hτe
  have h3 := formWedge_antisymm P.toChartPartition (realPartForm g).toSmooth
    (realPartForm f).toSmooth
  rw [h1, formWedge_antisymm, h2, h3, neg_neg, formWedge_realPartForm,
    im_formInner_eq_marking m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hσp (m.a i).toChartLoop, hσp (m.b i).toChartLoop, hτp (m.a i).toChartLoop,
    hτp (m.b i).toChartLoop]

/-- The real-part form of a holomorphic form has the real parts of the holomorphic periods. -/
theorem chainPeriod_realPartForm_loop (f : holForms S) (γ : ChartLoop S) :
    (realPartForm f).toSmooth.chainPeriod γ.chain = (chainIntegral S γ f).re :=
  chainPeriod_realPartForm f γ.chain

/-- **(W) against a holomorphic form, for an A-normalized closed form.** If the closed form `σ` has
zero A-periods, then `∫ σ ∧ Re (f dz) = −Σᵢ Bᵢσ · Re Aᵢf`. -/
theorem formWedge_realPartForm_of_aPeriods_zero [CompactSpace M]
    (hH : HodgeDecompositionExistsSmooth S) {κ : Type w} [Fintype κ] (m : SymplecticMarking S κ)
    (P : SmoothChartPartition S) (σ : SmoothRealForm S) (hσ : σ.IsClosedForm)
    (hA : ∀ i, σ.chainPeriod (m.a i).chain = 0) (f : holForms S) :
    formWedge S P.toChartPartition σ (realPartForm f).toSmooth =
      -∑ i, σ.chainPeriod (m.b i).chain * (m.A i f).re := by
  rw [formWedge_eq_marking_periods hH m P σ _ hσ
    (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i, SymplecticMarking.A_apply, ← chainPeriod_realPartForm_loop]
  ring

/-- **Normalized-form specialization.** If `σ` has zero A-periods and `f` is A-normalized
(`Aᵢ f = δᵢⱼ`), then `∫ σ ∧ Re (f dz) = −Bⱼσ` and `∫ σ ∧ Re (i f dz) = 0`. -/
theorem formWedge_normalized [CompactSpace M] (hH : HodgeDecompositionExistsSmooth S)
    {κ : Type w} [Fintype κ] [DecidableEq κ] (m : SymplecticMarking S κ)
    (P : SmoothChartPartition S) (σ : SmoothRealForm S) (hσ : σ.IsClosedForm)
    (hA : ∀ i, σ.chainPeriod (m.a i).chain = 0) (f : holForms S) (j : κ)
    (hf : ∀ i, m.A i f = if i = j then 1 else 0) :
    formWedge S P.toChartPartition σ (realPartForm f).toSmooth = -σ.chainPeriod (m.b j).chain ∧
      formWedge S P.toChartPartition σ (realPartForm (I • f)).toSmooth = 0 := by
  refine ⟨?_, ?_⟩
  · rw [formWedge_realPartForm_of_aPeriods_zero hH m P σ hσ hA, Finset.sum_eq_single j]
    · simp [hf]
    · intro i _ hij
      simp [hf, hij]
    · simp
  · rw [formWedge_realPartForm_of_aPeriods_zero hH m P σ hσ hA, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hf]
    split_ifs <;> simp

end ArithCoh.Jorgenson.Degeneration.TowerBilinearW
