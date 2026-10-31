module

public import RequestProject.Jorgenson.Degeneration.KernelSewingLocal

/-!
# Sewing a local seed across the neck

Let `D : FixedKernelData B S e₁ e₂` be fixed kernel data for the plumbed pair `B` (only its
Cauchy kernels, regular parts and kernel columns are used, not its own seed). A **local seed** is
a local covector family `c` on a set `U ⊆ X` containing the `B`-charts (for instance a kernel
with poles in a reserved disk, `U` the complement of the reserved disks), with a Laurent
expansion `r / z + f₀ i z` in the two `B`-charts, `f₀ i` holomorphic on the closed unit disk.

The sewn seed is `c + correction`, where `correction` is Codex's exterior correction (the two
`B`-kernels integrated against the angular weights of the solved coefficients
`sewnCoeffs D f₀ τ` of `f₀`). It is holomorphic wherever `c` is, matches the Laurent neck
coefficient on both branches (`sewn_first`, `sewn_second`), and hence, together with that neck
coefficient, is a local covector family for the plumbing atlas on any open part `W` of the fibre
containing the neck and lying over `U` (`sewn_localCov`).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.KernelSewing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Fay

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

/-- The solved sewing coefficients of a seed with regular parts `f₀` at the `B`-charts. -/
def sewnCoeffs (D : FixedKernelData B S e₁ e₂) (f₀ : Fin 2 → ℂ → ℂ)
    (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1)) (τ : ℂ) : CoeffSpace :=
  D.columns.solvedCoefficients (fixedSeedCoefficients f₀ hf₀) τ

/-- Codex's exterior correction for coefficients `a`, as a coefficient family. -/
def correction (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace) (τ : ℂ) (hτ : ‖τ‖ < D.radius)
    (k : S.ι) (z : ℂ) : ℂ :=
  weightedIntegralCLM (angularWeight a 0 τ D.radius_pos hτ) (coefficient (D.kernel 0) k z) +
    weightedIntegralCLM (angularWeight a 1 τ D.radius_pos hτ) (coefficient (D.kernel 1) k z)

theorem correction_localCov (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) (V : Set B.exterior) :
    LocalCov (openAtlas S B.exterior B.exterior_nonempty) V
      (correction (B := B) (S := S) D a τ hτ) :=
  ((LocalCov.of_differential (D.kernel 0) V).map
    (weightedIntegralCLM (angularWeight a 0 τ D.radius_pos hτ))).add
    ((LocalCov.of_differential (D.kernel 1) V).map
      (weightedIntegralCLM (angularWeight a 1 τ D.radius_pos hτ)))

theorem correction_holomorphic (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) (k : S.ι) (hk : (S.chart k).source ⊆ (B.exterior : Set X)) :
    DifferentiableOn ℂ (correction D a τ hτ k) (S.chart k).target := by
  have ht : ((openAtlas S B.exterior B.exterior_nonempty).chart k).target = (S.chart k).target := by
    rw [openAtlas_target]
    apply Set.Subset.antisymm inter_subset_left
    intro z hz
    exact ⟨hz, hk ((S.chart k).map_target hz)⟩
  have h := (correction_localCov D a τ hτ univ).1 k
  simp only [preimage_univ, inter_univ] at h
  rwa [ht] at h

/-- The sewn seed: the seed plus the exterior correction. -/
def sewnFamily (D : FixedKernelData B S e₁ e₂) (c : S.ι → ℂ → ℂ) (a : CoeffSpace) (τ : ℂ)
    (hτ : ‖τ‖ < D.radius) (k : S.ι) (z : ℂ) : ℂ :=
  c k z + correction D a τ hτ k z

theorem sewn_first (D : FixedKernelData B S e₁ e₂) (c : S.ι → ℂ → ℂ) (r : ℂ)
    (f₀ : Fin 2 → ℂ → ℂ) (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hseed : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
      c e₁ (B.first x) = r / B.first x + f₀ 0 (B.first x))
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (x : B.exterior) (hx : x ∈ (firstBranch B τ).source) :
    sewnFamily D c (sewnCoeffs D f₀ hf₀ τ.value) τ.value hτ e₁ (B.first x) =
      sewnDifferential τ r (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 0)
        (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 1) (B.first x) := by
  have hp := firstBranch_source B τ x hx
  set a := sewnCoeffs D f₀ hf₀ τ.value with ha_def
  have hz : D.radius < ‖B.first x‖ := D.radius_lt_quarter.trans (B.exterior_norm_first x hp.1)
  have hpr := integrated_regularizedPrincipal (coefficient (D.kernel 1) e₁ (B.first x))
    (D.regular 0 1 (B.first x)) a 1 τ.value (B.first x) D.radius D.radius_pos hτ hz
    (D.kernel_first_principal x hp.1 hp.2)
  have hregular : regularKernelTail f₀ D.regular a τ.value D.radius D.radius_pos hτ 0
      (B.first x) = coefficientFunction a 0 (B.first x) :=
    solved_regularKernelTail D.scalarRegular D.regular f₀ D.columns
      (fixedSeedCoefficients f₀ hf₀) τ.value D.radius D.radius_pos hτ ha (fun _ _ _ => rfl)
      D.scalar_realization D.regular_holomorphic hf₀ (fun _ _ => rfl) 0 hp.2
  change c e₁ (B.first x) +
    (weightedIntegralCLM (angularWeight a 0 τ.value D.radius_pos hτ)
        (coefficient (D.kernel 0) e₁ (B.first x)) +
      weightedIntegralCLM (angularWeight a 1 τ.value D.radius_pos hτ)
        (coefficient (D.kernel 1) e₁ (B.first x))) = _
  rw [hseed x hp.1 hp.2, D.kernel_first_regular x hp.1 hp.2, hpr]
  unfold sewnDifferential neckSwap
  unfold regularKernelTail at hregular
  linear_combination hregular

theorem sewn_second (D : FixedKernelData B S e₁ e₂) (c : S.ι → ℂ → ℂ) (r : ℂ)
    (f₀ : Fin 2 → ℂ → ℂ) (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hseed : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
      c e₂ (B.second x) = -r / B.second x + f₀ 1 (B.second x))
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (x : B.exterior) (hx : x ∈ (secondBranch B τ).source) :
    sewnFamily D c (sewnCoeffs D f₀ hf₀ τ.value) τ.value hτ e₂ (B.second x) =
      sewnDifferential τ (-r) (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 1)
        (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 0) (B.second x) := by
  have hp := secondBranch_source B τ x hx
  set a := sewnCoeffs D f₀ hf₀ τ.value with ha_def
  have hz : D.radius < ‖B.second x‖ := D.radius_lt_quarter.trans (B.exterior_norm_second x hp.1)
  have hpr := integrated_regularizedPrincipal (coefficient (D.kernel 0) e₂ (B.second x))
    (D.regular 1 0 (B.second x)) a 0 τ.value (B.second x) D.radius D.radius_pos hτ hz
    (D.kernel_second_principal x hp.1 hp.2)
  have hregular : regularKernelTail f₀ D.regular a τ.value D.radius D.radius_pos hτ 1
      (B.second x) = coefficientFunction a 1 (B.second x) :=
    solved_regularKernelTail D.scalarRegular D.regular f₀ D.columns
      (fixedSeedCoefficients f₀ hf₀) τ.value D.radius D.radius_pos hτ ha (fun _ _ _ => rfl)
      D.scalar_realization D.regular_holomorphic hf₀ (fun _ _ => rfl) 1 hp.2
  change c e₂ (B.second x) +
    (weightedIntegralCLM (angularWeight a 0 τ.value D.radius_pos hτ)
        (coefficient (D.kernel 0) e₂ (B.second x)) +
      weightedIntegralCLM (angularWeight a 1 τ.value D.radius_pos hτ)
        (coefficient (D.kernel 1) e₂ (B.second x))) = _
  rw [hseed x hp.1 hp.2, D.kernel_second_regular x hp.1 hp.2, hpr]
  unfold sewnDifferential neckSwap
  unfold regularKernelTail at hregular
  linear_combination hregular

variable [ChartedSpace ℂ X]

/-- **The sewn local seed on the fibre.** -/
theorem sewn_localCov (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (U : Set X) (c : S.ι → ℂ → ℂ) (hc : LocalCov S U c) (r : ℂ)
    (f₀ : Fin 2 → ℂ → ℂ) (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hseed₁ : ∀ x : B.exterior, (x : X) ∈ B.first.source → ‖B.first x‖ < 1 →
      c e₁ (B.first x) = r / B.first x + f₀ 0 (B.first x))
    (hseed₂ : ∀ x : B.exterior, (x : X) ∈ B.second.source → ‖B.second x‖ < 1 →
      c e₂ (B.second x) = -r / B.second x + f₀ 1 (B.second x))
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (W : Opens (Fiber B τ)) (hneck : Set.range (neckInclusion B τ) ⊆ W)
    (hWU : ∀ x : B.exterior, exteriorInclusion B τ x ∈ W → (x : X) ∈ U) :
    LocalCov (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) W
      (Sum.elim (sewnFamily (B := B) (S := S) D c (sewnCoeffs D f₀ hf₀ τ.value) τ.value hτ)
        (fun _ => sewnDifferential τ r (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 0)
          (coefficientFunction (sewnCoeffs D f₀ hf₀ τ.value) 1))) := by
  apply localCov_plumbing B τ S hcharts hfirst hsecond e₁ e₂ he₁ he₂ W hneck
  · exact (hc.openAtlas_mono B.exterior B.exterior_nonempty _ (fun x hx => hWU x hx)).add
      (correction_localCov D _ τ.value hτ _)
  · exact coefficientFunction_holomorphic _ 0
  · exact coefficientFunction_holomorphic _ 1
  · exact sewn_first D c r f₀ hf₀ hseed₁ τ hτ ha
  · exact sewn_second D c r f₀ hf₀ hseed₂ τ hτ ha

end ArithCoh.Jorgenson.Degeneration.KernelSewing
