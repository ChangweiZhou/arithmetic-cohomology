module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperator

/-!
# The annulus Dirichlet principle for all trace data, by density (gluing route, B4b/B6)

`annulusModeQuad_isLeast` (`CollarDtNFourierAttain`) needs weighted-`ℓ¹` mode values
`Σ (1+|n|)(|xₙ| + |yₙ|) < ∞`. Here:

* `annulusModeQuad_le_of_admissible`: the **lower-bound half holds for every** `φ`
  (no summability; it is `annulusModeQuad_le_cylEnergy`, which never used it);
* `twoTrunc s φ`: the Fourier truncation of `φ` to the modes `n ∈ s` (a `Finset ℤ`);
  `tendsto_twoTrunc`: `twoTrunc s φ → φ` in `TwoCircleTraceSpace` as `s → ∞`;
* `annulusModeQuad_twoTrunc_isLeast`: truncations are weighted-summable, hence their
  `annulusModeQuad` is the **least** admissible energy (attained);
* `tendsto_annulusModeQuad_twoTrunc`: by continuity (`continuous_annulusModeQuad`, from
  `annulusDtNOp`), `annulusModeQuad φ = lim_s annulusModeQuad (twoTrunc s φ)`, i.e. the explicit
  form at an arbitrary `φ` is the limit of the minimal energies of its truncations.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-- **Lower half of the annulus Dirichlet principle, for every trace datum** `φ`. -/
theorem annulusModeQuad_le_of_admissible {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (φ : TwoCircleTraceSpace) {E : ℝ}
    (hE : E ∈ admissibleEnergies τ μ L (modeValue τ (Realify.down φ.fst))
      (modeValue τ (Realify.down φ.snd))) :
    annulusModeQuad τ μ L φ ≤ E := by
  obtain ⟨a, b, G, Gs, Gθ, ha, hb, hG, h0, h1, rfl⟩ := hE
  exact annulusModeQuad_le_cylEnergy hG hL ha hb hμ φ (fun n => (h0 n).symm) (fun n => (h1 n).symm)

theorem annulusModeQuad_mem_lowerBounds {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (φ : TwoCircleTraceSpace) :
    annulusModeQuad τ μ L φ ∈ lowerBounds (admissibleEnergies τ μ L
      (modeValue τ (Realify.down φ.fst)) (modeValue τ (Realify.down φ.snd))) :=
  fun _ hE => annulusModeQuad_le_of_admissible hL hμ φ hE

/-! ### Fourier truncation -/

/-- Truncation of `f ∈ ℓ²(ℤ)` to the modes in `s`. -/
def lpTrunc (s : Finset ℤ) (f : L2Z) : L2Z := ∑ n ∈ s, lp.single 2 n (f n)

theorem lpTrunc_apply_of_notMem {s : Finset ℤ} (f : L2Z) {n : ℤ} (hn : n ∉ s) :
    lpTrunc s f n = 0 := by
  rw [lpTrunc, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hnm : n ≠ m := fun h => hn (h ▸ hm)
  simp [lp.single_apply, hnm]

theorem tendsto_lpTrunc (f : L2Z) : Tendsto (fun s => lpTrunc s f) atTop (𝓝 f) :=
  lp.hasSum_single (by norm_num) f

/-- Fourier truncation of a two-circle trace datum. -/
def twoTrunc (s : Finset ℤ) (φ : TwoCircleTraceSpace) : TwoCircleTraceSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm
    (Realify.up (lpTrunc s (Realify.down φ.fst)), Realify.up (lpTrunc s (Realify.down φ.snd)))

theorem twoTrunc_fst (s : Finset ℤ) (φ : TwoCircleTraceSpace) :
    Realify.down (twoTrunc s φ).fst = lpTrunc s (Realify.down φ.fst) := rfl

theorem twoTrunc_snd (s : Finset ℤ) (φ : TwoCircleTraceSpace) :
    Realify.down (twoTrunc s φ).snd = lpTrunc s (Realify.down φ.snd) := rfl

theorem tendsto_twoTrunc (φ : TwoCircleTraceSpace) :
    Tendsto (fun s => twoTrunc s φ) atTop (𝓝 φ) := by
  have h : Tendsto (fun s => ((Realify.up (lpTrunc s (Realify.down φ.fst)) : CircleTraceSpace),
      (Realify.up (lpTrunc s (Realify.down φ.snd)) : CircleTraceSpace))) atTop
      (𝓝 (φ.fst, φ.snd)) :=
    (tendsto_lpTrunc (Realify.down φ.fst)).prodMk_nhds (tendsto_lpTrunc (Realify.down φ.snd))
  have hc := ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm
    : CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).continuous.tendsto
    (φ.fst, φ.snd)
  exact hc.comp h

theorem summable_bdryWeight_twoTrunc (τ : ℝ) (s : Finset ℤ) (φ : TwoCircleTraceSpace) :
    Summable (bdryWeight (modeValue τ (Realify.down (twoTrunc s φ).fst))
      (modeValue τ (Realify.down (twoTrunc s φ).snd))) := by
  refine summable_of_ne_finset_zero (s := s) fun n hn => ?_
  rw [bdryWeight, modeValue, modeValue, twoTrunc_fst, twoTrunc_snd,
    lpTrunc_apply_of_notMem _ hn, lpTrunc_apply_of_notMem _ hn]
  simp

/-- **Truncations satisfy the full Dirichlet principle** (`annulusModeQuad_isLeast`). -/
theorem annulusModeQuad_twoTrunc_isLeast {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ) (s : Finset ℤ)
    (φ : TwoCircleTraceSpace) :
    IsLeast (admissibleEnergies τ μ L (modeValue τ (Realify.down (twoTrunc s φ).fst))
      (modeValue τ (Realify.down (twoTrunc s φ).snd))) (annulusModeQuad τ μ L (twoTrunc s φ)) :=
  annulusModeQuad_isLeast hL hμ _ (summable_bdryWeight_twoTrunc τ s φ)

/-- **Density**: `annulusModeQuad φ` is the limit of the (attained) minimal annulus energies of
the Fourier truncations of `φ`. -/
theorem tendsto_annulusModeQuad_twoTrunc (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (φ : TwoCircleTraceSpace) :
    Tendsto (fun s => annulusModeQuad τ μ L (twoTrunc s φ)) atTop
      (𝓝 (annulusModeQuad τ μ L φ)) :=
  ((continuous_annulusModeQuad τ hμ hL).tendsto φ).comp (tendsto_twoTrunc φ)

end ArithCoh.Jorgenson.Gluing.CollarDtN
