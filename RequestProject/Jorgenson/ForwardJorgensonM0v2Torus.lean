module

public import RequestProject.Jorgenson.ForwardJorgensonM0P1
public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrum
public import RequestProject.Jorgenson.Degeneration.PairZeroTorus

/-!
# M0v2: genus-one vanishing on the marked flat torus

The genus-1 base of the concrete (2,1) pair `PairZero.pairZero` is the marked rectangular flat
torus (`FlatTorus`, six-chart atlas `torusBaseAtlas b hb`, spin atlas `torusMarkedSpin b hb ε δ`).
It is not a Tate fibre (its carrier is not `Fiber tateBase τ`), so M0v2 also accepts flat torus
models in genus 1. This file proves J = 0 for them.

* `torusSurfaceWith b hb ε δ M Ω α β`: the marked flat torus with an *arbitrary* metric `M` and
  period/characteristic data.
* `FlatTorusModel X`: `X` is such a surface with the spin character `(ε, δ)` of an *even* kind
  `c` (`spinCoverEpsilon c = ε`, `spinCoverDelta c = δ`; the three kinds are the even spin
  structures), and the θ-norm of `(Ω, α, β)` is that of `((τ = i b), genusOneSpinCharacteristic c)`.
* `FlatTorusModel.J_eq_zero`: J = 0, given `h⁰(S) = 0` (part of `Admissible`):
  - metric independence: `M = e^Φ · flat` on targets (`logRatioWeight`), `surfacePaperJ_congr`,
    `surfacePaperJ_metric_independent''`;
  - atlas independence: the four flat charts `inl k` of `torusBaseAtlas` are *definitionally* the
    charts of `torusAtlas 0 b hb`, the restricted spin line is `spinLineAtlas (torusSpin 0 b hb ε δ)`
    (`torus_spin_restrict_eq`, factor `chartRootT (inl k) = 1`), the flat metric has weight `1`
    there (`torus_atlas_J`);
  - the flat-torus value `flatTorusPaperJ_eq_uncond` (Theorem 8.2): J = 0;
  - reindexing the θ-norm along `Unit ≃ Fin 1` (`thetaCharNormSq_reindex`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v2

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.ForwardElliptic (originalEllipticTau)

/-! ### Reindexing the θ-norm -/

theorem thetaCharNormSq_reindex {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (e : κ ≃ κ') (Ω : Matrix κ' κ' ℂ) (α β : κ' → ℝ) :
    thetaCharNormSq (Ω.submatrix e e) (α ∘ e) (β ∘ e) = thetaCharNormSq Ω α β := by
  unfold thetaCharNormSq
  have himd : (ArithCoh.Jorgenson.Theta.imMat (Ω.submatrix e e)).det =
      (ArithCoh.Jorgenson.Theta.imMat Ω).det :=
    Matrix.det_submatrix_equiv_self e (ArithCoh.Jorgenson.Theta.imMat Ω)
  have hth : riemannThetaChar (Ω.submatrix e e) (α ∘ e) (β ∘ e) = riemannThetaChar Ω α β := by
    unfold riemannThetaChar
    let E : (κ' → ℤ) ≃ (κ → ℤ) := e.arrowCongr (Equiv.refl ℤ) |>.symm
    rw [← E.tsum_eq]
    congr 1
    funext n
    unfold thetaCharTerm
    congr 1
    have hE : ∀ i, (E n) i = n (e i) := fun i => rfl
    simp only [hE, Matrix.submatrix_apply, Function.comp_apply]
    congr 1
    · congr 1
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp]
    · congr 1
      rw [← e.sum_comp]
  rw [himd, hth]

/-! ### The marked flat torus as a `GeometricSurface` -/

variable (b : ℝ) (hb : 0 < b)

/-- The marked flat torus with spin character `(ε, δ)`, an arbitrary metric and period data. -/
def torusSurfaceWith (ε δ : Bool) (M : AtlasMetric (torusBaseAtlas b hb).chart) {κ : Type}
    [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) : GeometricSurface where
  carrier := FlatTorus
  atlas := torusBaseAtlas b hb
  spin := torusMarkedSpin b hb ε δ
  metric := M
  ι := κ
  period := Ω
  charα := α
  charβ := β

theorem torus_scalar_restrict_eq :
    restrictAtlas (surfaceScalarAtlas (torusBaseAtlas b hb)) Sum.inl (torusAtlas 0 b hb).cover =
      surfaceScalarAtlas (torusAtlas 0 b hb) := rfl

theorem torus_spin_restrict_eq (ε δ : Bool) :
    restrictAtlas (spinLineAtlas (torusMarkedSpin b hb ε δ)) Sum.inl (torusAtlas 0 b hb).cover =
      spinLineAtlas (torusSpin 0 b hb ε δ) := by
  refine lineAtlas_eq_of rfl HEq.rfl (heq_of_eq ?_)
  funext k l z
  change spinLineCoeff (torusMarkedSpin b hb ε δ) (.inl k) (.inl l) z =
    spinLineCoeff (torusSpin 0 b hb ε δ) k l z
  by_cases hz : z ∈ (transition (torusAtlas 0 b hb).chart k l).source
  · rw [spinLineCoeff_of_mem (torusMarkedSpin b hb ε δ) (.inl k) (.inl l) hz,
      spinLineCoeff_of_mem (torusSpin 0 b hb ε δ) k l hz, torusMarkedSpin_change]
    simp only [chartRootT, flatIdx, div_one, one_mul]
    rfl
  · exact ((spinLineAtlas (torusMarkedSpin b hb ε δ)).coeff_zero (.inl k) (.inl l) z hz).trans
      ((spinLineAtlas (torusSpin 0 b hb ε δ)).coeff_zero k l z hz).symm

theorem torusMarkedFlat_inl (k : Bool × Bool) (z : ℂ) :
    (torusMarkedFlat b hb).weight (.inl k) z = (torusFlatMetric 0 b hb).weight k z := by
  change Complex.normSq (1 : ℂ) = 1
  exact Complex.normSq_one

theorem torus_scalar_invariants :
    paperStructureConst (surfaceScalarAtlas (torusBaseAtlas b hb))
        (surfaceScalarPartition (torusBaseAtlas b hb))
        (surfaceScalarArea (torusBaseAtlas b hb) (torusMarkedFlat b hb))
        (surfaceScalarMetric (torusBaseAtlas b hb)) =
      paperStructureConst (surfaceScalarAtlas (torusAtlas 0 b hb))
        (surfaceScalarPartition (torusAtlas 0 b hb))
        (surfaceScalarArea (torusAtlas 0 b hb) (torusFlatMetric 0 b hb))
        (surfaceScalarMetric (torusAtlas 0 b hb)) := by
  have σ := (restrictEnergySectionEquiv (surfaceScalarAtlas (torusBaseAtlas b hb)) Sum.inl
    (torusAtlas 0 b hb).cover
    (surfaceScalarPartition (torusBaseAtlas b hb)) (surfaceScalarPartition (torusAtlas 0 b hb))
    (surfaceScalarArea (torusBaseAtlas b hb) (torusMarkedFlat b hb))
    (surfaceScalarMetric (torusBaseAtlas b hb))).trans
    (partitionEnergySectionEquiv (𝔛 := surfaceScalarAtlas (torusAtlas 0 b hb))
      (surfaceScalarPartition (torusAtlas 0 b hb)) (surfaceScalarPartition (torusAtlas 0 b hb))
      (A' := surfaceScalarArea (torusAtlas 0 b hb) (torusFlatMetric 0 b hb))
      (H' := surfaceScalarMetric (torusAtlas 0 b hb))
      (fun k z _ => torusMarkedFlat_inl b hb k z) (fun _ _ _ => rfl))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.2

theorem torus_spin_invariants (ε δ : Bool) :
    paperLogDet (spinLineAtlas (torusMarkedSpin b hb ε δ))
        (spinAnalyticPartition (torusMarkedSpin b hb ε δ))
        (spinAnalyticArea (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb))
        (spinAnalyticMetric (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb)) =
      paperLogDet (spinLineAtlas (torusSpin 0 b hb ε δ))
        (spinAnalyticPartition (torusSpin 0 b hb ε δ))
        (spinAnalyticArea (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
        (spinAnalyticMetric (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb)) := by
  have σ := (restrictEnergySectionEquiv (spinLineAtlas (torusMarkedSpin b hb ε δ)) Sum.inl
    (torusAtlas 0 b hb).cover
    (spinAnalyticPartition (torusMarkedSpin b hb ε δ))
    (anyPartition (restrictAtlas (spinLineAtlas (torusMarkedSpin b hb ε δ)) Sum.inl
      (torusAtlas 0 b hb).cover))
    (spinAnalyticArea (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb))
    (spinAnalyticMetric (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb))).trans
    (energyEquivOfEq (torus_spin_restrict_eq b hb ε δ) _ _ _
      (spinAnalyticPartition (torusSpin 0 b hb ε δ))
      (spinAnalyticArea (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
      (spinAnalyticMetric (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
      (fun k z _ => by
        rw [cast_eq]
        exact torusMarkedFlat_inl b hb k z)
      (fun k z _ => by
        rw [cast_eq]
        change 1 / Real.sqrt ((torusMarkedFlat b hb).weight (.inl k) z) =
          1 / Real.sqrt ((torusFlatMetric 0 b hb).weight k z)
        rw [torusMarkedFlat_inl]))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.1

/-- **Atlas independence on the marked flat torus**: J on the six-chart atlas with the flat
metric is J on the four-chart atlas `torusAtlas 0 b hb` with the flat metric. -/
theorem torus_atlas_J (ε δ : Bool) {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (α β : κ → ℝ) :
    surfacePaperJ (torusBaseAtlas b hb) (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb) Ω α β =
      surfacePaperJ (torusAtlas 0 b hb) (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb) Ω α β := by
  rw [surfacePaperJ_eq, surfacePaperJ_eq]
  unfold surfaceSpinPaperLogDet surfaceStructureConst
  rw [torus_spin_invariants, torus_scalar_invariants]

/-- **Flat torus model (genus 1).** `X` is the marked flat torus `torusSurfaceWith b hb ε δ M Ω α β`
for an even spin kind `c` with character `(ε, δ)`, an arbitrary metric `M`, and period /
characteristic data with the θ-norm of `((i b), genusOneSpinCharacteristic c)`. -/
def FlatTorusModel (X : GeometricSurface) : Prop :=
  ∃ (b : ℝ) (hb : 0 < b) (c : ArithCoh.Jorgenson.ForwardFlatTorus.SpinDoubleCoverKind) (ε δ : Bool)
    (M : AtlasMetric (torusBaseAtlas b hb).chart) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (Ω : Matrix κ κ ℂ) (α β : κ → ℝ),
    ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverEpsilon c = ε ∧ ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverDelta c = δ ∧
    X = torusSurfaceWith b hb ε δ M Ω α β ∧
    thetaCharNormSq Ω α β = thetaCharNormSq (fun _ _ : Unit => originalEllipticTau 0 b)
      (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2)

/-- Metric + atlas independence on the marked flat torus: J with any metric `M` is J on the
four-chart flat torus, given `h⁰(S) = 0`. -/
theorem torus_J_eq_flat (ε δ : Bool) (M : AtlasMetric (torusBaseAtlas b hb).chart)
    (h0 : (spinCocycle (torusMarkedSpin b hb ε δ)).h0 = 0) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) :
    surfacePaperJ (torusBaseAtlas b hb) (torusMarkedSpin b hb ε δ) M Ω α β =
      surfacePaperJ (torusAtlas 0 b hb) (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb) Ω α β := by
  have hW : ∀ i z, z ∈ ((torusBaseAtlas b hb).chart i).target → M.weight i z =
      (conformalAtlasMetric (torusBaseAtlas b hb) (torusMarkedFlat b hb)
        (logRatioWeight (torusBaseAtlas b hb) M (torusMarkedFlat b hb))).weight i z :=
    fun i _ hz => (conformal_logRatio_weight (torusBaseAtlas b hb) M (torusMarkedFlat b hb) i hz).symm
  have h0' := (zeroModeCard_eq_h0 (spinLineAtlas (torusMarkedSpin b hb ε δ))
    (spinAnalyticPartition (torusMarkedSpin b hb ε δ))
    (spinAnalyticArea (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb))
    (spinAnalyticMetric (torusMarkedSpin b hb ε δ) (torusMarkedFlat b hb))).trans h0
  rw [surfacePaperJ_congr (torusBaseAtlas b hb) (torusMarkedSpin b hb ε δ) hW,
    surfacePaperJ_metric_independent'' (torusBaseAtlas b hb) (torusMarkedSpin b hb ε δ)
      (torusMarkedFlat b hb) _ inferInstance h0' Ω α β]
  exact torus_atlas_J b hb ε δ Ω α β

/-- The flat four-chart torus value, with the period written on `Unit`. -/
theorem flatTorus_J_unit (c : ArithCoh.Jorgenson.ForwardFlatTorus.SpinDoubleCoverKind) :
    surfacePaperJ (torusAtlas 0 b hb)
      (torusSpin 0 b hb (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverEpsilon c)
        (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverDelta c)) (torusFlatMetric 0 b hb)
      (fun _ _ : Unit => originalEllipticTau 0 b)
      (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2) = 0 := by
  have this := thetaCharNormSq_reindex (Equiv.ofUnique Unit (Fin 1))
    !![originalEllipticTau 0 b] (fun _ => (genusOneSpinCharacteristic c).1)
    (fun _ => (genusOneSpinCharacteristic c).2)
  have h' : thetaCharNormSq (fun _ _ : Unit => originalEllipticTau 0 b)
      (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2) =
      thetaCharNormSq !![originalEllipticTau 0 b] (fun _ => (genusOneSpinCharacteristic c).1)
        (fun _ => (genusOneSpinCharacteristic c).2) := by
    refine Eq.trans ?_ this
    congr 1
  exact (surfacePaperJ_theta_congr (torusAtlas 0 b hb) _ (torusFlatMetric 0 b hb) h').trans
    (flatTorusPaperJ_eq_uncond 0 b hb c).2.1

/-- **J = 0 on flat torus models**, given `h⁰(S) = 0` (which `Admissible` provides). -/
theorem FlatTorusModel.J_eq_zero {X : GeometricSurface} (hX : FlatTorusModel X)
    (h0 : (spinCocycle X.spin).h0 = 0) : X.J = 0 := by
  obtain ⟨b, hb, c, ε, δ, M, κ, _, _, Ω, α, β, hε, hδ, rfl, hθ⟩ := hX
  subst hε hδ
  have h0' : (spinCocycle (torusMarkedSpin b hb (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverEpsilon c)
      (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverDelta c))).h0 = 0 := h0
  exact (torus_J_eq_flat b hb _ _ M h0' Ω α β).trans
    ((surfacePaperJ_theta_congr (torusAtlas 0 b hb) _ (torusFlatMetric 0 b hb) hθ).trans
      (flatTorus_J_unit b hb c))

end ArithCoh.Jorgenson.ForwardJorgensonM0v2
