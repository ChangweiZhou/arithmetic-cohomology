module

public import RequestProject.Jorgenson.ForwardJorgensonM0v2
public import RequestProject.Jorgenson.ThetaRiemannBridge

/-!
# Milestone M0v3: Theorem 3.13 with the theta input C5 reduced by Riemann's theorem

`ForwardJorgensonM0v2.jorgenson_theorem_3_13_M0v2` assumes the theta package C5 as
`CitedThetaEv S F`. Its Riemann-vanishing fields `hV₁, hV₀, hVF₁, hVF₀` are
`ArithCoh.Theta.SpinThetaVanishing` (`h⁰(L) = 0 ↔ θ[ε](0, Ω) ≠ 0` at the spin characteristic `ε`).

M0v2 only consumes one direction of each:
* on the bases, `h⁰ = 0 ⇒ θ[ε](0) ≠ 0` (with `BaseSpinNoHarmonic`), feeding the eventual
  non-vanishing of the fibre theta constants (`eventually_fibreHalfCharTheta_ne_zero`);
* on the fibres, `θ[ε](0) ≠ 0 ⇒ h⁰ = 0` (`fay_fibre_eventually`).

With Riemann's theorem (`Θ = W_{g−1} + κ₀`, now proved for all non-degenerate chain markings,
`NondegChainMarking.riemann_theorem_const`; a symplectic marking with `GenusEqMarkingCard` is one,
`SymplecticMarking.toNondegChainMarking`) these become theta-free statements about the *spin point*
`[Ω·ε/2 + ε'/2] ∈ Jac` (`ThetaRiemannBridge`):

* `hR₁ / hR₀ : BaseSpinPointOffW` — on the bases, in positive genus, the spin point is not on
  `W_{g−1} + κ₀` (genus 0 is free: `θ[ε](0) = 1`);
* `hRF₁ / hRF₀ : SpinPicNoSection` — on the fibres (eventually, every fibre marking input): if the
  spin point is not on `W_{g−1} + κ₀`, then `h⁰ = 0`.

The fibre fields are **only needed where `θ[ε](0) ≠ 0` is already proved** (eventually, from the
base data and the degeneration of the period matrices), and `SpinThetaVanishing` on the fibres is
re-derived (`fibreSpinThetaVanishing_eventually`).

`CitedThetaEvV3` is `CitedThetaEv` with `hV₁, hV₀, hVF₁, hVF₀` replaced by `hR₁, hR₀, hRF₁, hRF₀`;
`CitedThetaEvV3.toCitedThetaEv` rebuilds C5, `CitedThetaEvV3.ofCitedThetaEv` shows the new input
is implied by the old one (so it is a genuine weakening). The other fields (`hm₁, hm₀, hmF₁,
hmF₀ : GenusEqMarkingCard`, `hS₁, hS₀ : BaseSpinNoHarmonic`, `mP1`, `hmP1`, `p1_h0`) are kept
unchanged: Riemann's theorem says nothing about them (`GenusEqMarkingCard` is the hypothesis that
makes the marking non-degenerate, not a consequence).

**Residual** (classical, theta-free): the identification of the spin bundle `L` (`L² = K`) with the
point `[Ω·ε/2 + ε'/2] − κ` of `Pic_{g−1} ≅ Jac` (Riemann's theta characteristic, with Johnson's
quadratic form as the characteristic), together with Abel's theorem for line cocycles
(`h⁰(L) ≥ 1 ↔ L ≅ O(D)` with `D ≥ 0` of degree `g − 1`) — base direction for `hR`, converse
direction for `hRF`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v3

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ThetaRiemannBridge
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1 (p1Atlas p1Spin)

/-! ### Fibre Riemann vanishing from the fibre residual -/

section Member

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X] [PreconnectedSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S) (e₁ e₂ : S.ι)
  (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **Fibre `SpinThetaVanishing`, eventually, for every fibre marking input**, from the base data
(genus, period matrix, base Riemann vanishing, spin characteristic, `h⁰ = 0`), the fibre genus and
the theta-free fibre residual `SpinPicNoSection`. The theta constant `θ[char I](0, Ω_n)` is
eventually non-zero (degeneration), Riemann's theorem turns it into "the spin point is off
`W_{g−1} + κ₀`", and the residual gives `h⁰ = 0`. -/
theorem fibreSpinThetaVanishing_eventually
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (hmF : ∀ᶠ n in atTop, ∀ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.GenusEqMarkingCard _ I.marking)
    (hRF : ∀ᶠ n in atTop, ∀ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
      SpinPicNoSection I.marking hmI
        (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
        (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))) :
    ∀ᶠ n in atTop, ∀ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.SpinThetaVanishing _ I.marking
        (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
        (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)) := by
  filter_upwards [hmF, hRF,
    ThetaCharDegenerationFibre.eventually_fibreHalfCharTheta_ne_zero B S hcharts A Q e₁ e₂ he₁ he₂
      N D m hm hΩ hV ε₀ hε hbase] with n hmFn hRFn hθ
  intro I
  have hg : 0 < ArithCoh.Theta.genus
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁)
        (he₂ ▸ hcharts e₂)) := by
    have h := hmFn I
    unfold ArithCoh.Theta.GenusEqMarkingCard at h
    rw [h, Fintype.card_sum]
    simp
  refine spinThetaVanishing_of_noSection I.marking (hmFn I) hg _ _ (fun ε hε' => ?_)
    (hRFn I (hmFn I))
  have hεI : ε = I.char Q := hε'.trans (I.isSpinCharacteristic_char Q).symm
  subst hεI
  rw [← I.bPeriodMatrix_eq]
  exact hθ (I.char Q) (I.char_node Q) (I.restrictChar_char Q ε₀ hε)

end Member

/-! ### The reduced C5 -/

/-- **`CitedThetaEvV3`** (C5 reduced by Riemann's theorem): `CitedThetaEv` with the four
Riemann-vanishing fields replaced by the theta-free residuals
* `hR₁, hR₀ : BaseSpinPointOffW` on the bases (spin point off `W_{g−1} + κ₀`, positive genus),
* `hRF₁, hRF₀ : SpinPicNoSection` on the fibres, eventually, for every fibre marking input
  (spin point off `W_{g−1} + κ₀` ⇒ `h⁰ = 0`).
All other fields are those of `CitedThetaEv`. -/
structure CitedThetaEvV3 (S : SupplyOfPairs) (F : FayBaseDataEv S) where
  hm₁ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₁ (F.fay n).mB₁
  hm₀ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₀ (F.fay n).mB₀
  hR₁ : ∀ n, BaseSpinPointOffW (F.fay n).mB₁ (hm₁ n)
    (spinCocycle (S.geom n).pair.Q₁) (spinData_spinCocycle (S.geom n).pair.Q₁)
  hR₀ : ∀ n, BaseSpinPointOffW (F.fay n).mB₀ (hm₀ n)
    (spinCocycle (S.geom n).pair.Q₀) (spinData_spinCocycle (S.geom n).pair.Q₀)
  hS₁ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁
    (S.geom n).pair.A₁ (S.geom n).pair.Q₁
  hS₀ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀
    (S.geom n).pair.A₀ (S.geom n).pair.Q₀
  hmF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).mB₁ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking
  hmF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).mB₀ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking
  hRF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).mB₁ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
  hRF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).mB₀ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
  mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0)
  hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1
  p1_h0 : (spinCocycle p1Spin).h0 = 0

namespace CitedThetaEvV3

variable {S : SupplyOfPairs} {F : FayBaseDataEv S}

/-- Base Riemann vanishing (genus `n + 2` base), from `hR₁` and `h⁰ = 0`. -/
theorem hV₁ (T : CitedThetaEvV3 S F) (n : ℕ) : ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₁ (F.fay n).mB₁
    (spinCocycle (S.geom n).pair.Q₁) (spinData_spinCocycle (S.geom n).pair.Q₁) :=
  spinThetaVanishing_of_offW _ (T.hm₁ n) _ _
    ((baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₁ n)) (T.hR₁ n)

/-- Base Riemann vanishing (genus `n + 1` base), from `hR₀` and `h⁰ = 0`. -/
theorem hV₀ (T : CitedThetaEvV3 S F) (n : ℕ) : ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₀ (F.fay n).mB₀
    (spinCocycle (S.geom n).pair.Q₀) (spinData_spinCocycle (S.geom n).pair.Q₀) :=
  spinThetaVanishing_of_offW _ (T.hm₀ n) _ _
    ((baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₀ n)) (T.hR₀ n)

/-- **The full C5 `CitedThetaEv`** from the reduced input. -/
def toCitedThetaEv (T : CitedThetaEvV3 S F) : CitedThetaEv S F where
  hm₁ := T.hm₁
  hm₀ := T.hm₀
  hV₁ := T.hV₁
  hV₀ := T.hV₀
  hS₁ := T.hS₁
  hS₀ := T.hS₀
  hmF₁ := T.hmF₁
  hmF₀ := T.hmF₀
  hVF₁ n := fibreSpinThetaVanishing_eventually (S.geom n).pair.B₁ (S.geom n).pair.S₁
    (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁
    (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁
    (F.fay n).mB₁ (T.hm₁ n) (F.fay n).hΩ₁ (T.hV₁ n) (F.fay n).ε₁ (F.fay n).hε₁ (T.hS₁ n)
    (T.hmF₁ n) (T.hRF₁ n)
  hVF₀ n := fibreSpinThetaVanishing_eventually (S.geom n).pair.B₀ (S.geom n).pair.S₀
    (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
    (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀
    (F.fay n).mB₀ (T.hm₀ n) (F.fay n).hΩ₀ (T.hV₀ n) (F.fay n).ε₀ (F.fay n).hε₀ (T.hS₀ n)
    (T.hmF₀ n) (T.hRF₀ n)
  mP1 := T.mP1
  hmP1 := T.hmP1
  p1_h0 := T.p1_h0

/-- **The reduced input is implied by the old C5** (so `CitedThetaEvV3` is a weakening). -/
def ofCitedThetaEv (T : CitedThetaEv S F) : CitedThetaEvV3 S F where
  hm₁ := T.hm₁
  hm₀ := T.hm₀
  hR₁ n := baseSpinPointOffW_of_spinThetaVanishing _ (T.hm₁ n) _ _
    ((baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₁ n)) (T.hV₁ n)
  hR₀ n := baseSpinPointOffW_of_spinThetaVanishing _ (T.hm₀ n) _ _
    ((baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₀ n)) (T.hV₀ n)
  hS₁ := T.hS₁
  hS₀ := T.hS₀
  hmF₁ := T.hmF₁
  hmF₀ := T.hmF₀
  hRF₁ n := (T.hVF₁ n).mono fun _ hV I hmI =>
    spinPicNoSection_of_spinThetaVanishing I.marking hmI
      (by unfold ArithCoh.Theta.GenusEqMarkingCard at hmI; rw [hmI, Fintype.card_sum]; simp)
      _ _ (hV I)
  hRF₀ n := (T.hVF₀ n).mono fun _ hV I hmI =>
    spinPicNoSection_of_spinThetaVanishing I.marking hmI
      (by unfold ArithCoh.Theta.GenusEqMarkingCard at hmI; rw [hmI, Fintype.card_sum]; simp)
      _ _ (hV I)
  mP1 := T.mP1
  hmP1 := T.hmP1
  p1_h0 := T.p1_h0

end CitedThetaEvV3

/-! ## Milestone M0v3 -/

/-- **Milestone M0v3: Theorem 3.13 for Jorgenson's J on the concrete surfaces, with C5 reduced by
Riemann's theorem.**

For every `GeometricSurface` `X` in `M0ClassV2`,

  `X.J = (1 − thetaGenus X) · a(0)`,

with the inputs of `jorgenson_theorem_3_13_M0v2`, except that C5 is `CitedThetaEvV3`: the
Riemann-vanishing fields are replaced by the theta-free spin-point residuals
`BaseSpinPointOffW` (bases) and `SpinPicNoSection` (fibres, eventually). -/
theorem jorgenson_theorem_3_13_M0v3 (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEvV3 S F) (hC4 : GluingC4 S) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v2 S F L hD Jo T.toCitedThetaEv hC4 X hX

/-- **Milestone M0v3′**: M0v3 with C4 replaced by the gate's double-difference input. -/
theorem jorgenson_theorem_3_13_M0v3' (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEvV3 S F) (hG : GluingGate S) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v2' S F L hD Jo T.toCitedThetaEv hG X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v3
