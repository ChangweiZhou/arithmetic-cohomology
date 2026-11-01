module

public import RequestProject.Jorgenson.Degeneration.TowerFaySeedLift

/-!
# Correcting fixed scalar kernel data by global first-kind forms

Generic (any surface `X`, finite holomorphic atlas `S`, marked charts `B`): subtracting from a
`FixedScalarKernelData` finitely many **global** differentials `ω a` (with constant coefficients
`c a` from the seed and continuous pole-dependent coefficients `κ j a w` from the kernels) gives
again `FixedScalarKernelData`. The new regular parts are the old ones minus the coefficients of
the `ω a` in the marked charts, which are holomorphic on the whole marked chart targets (open,
containing the closed unit disk).

* `FixedScalarKernelData.correct D ω c κ hκ`;
* `correct_seed`, `correct_residue`, `correct_scalarKernelAt`;
* `scalarKernel_chain_continuous`: chain periods of the scalar kernels are continuous in the pole.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.LiftCompletion

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable {ι : Type} [Fintype ι]

/-- Evaluation of a coefficient as a linear map. -/
def coeffLM {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M) (i : S.ι) (z : ℂ) :
    Differential S ℂ →ₗ[ℂ] ℂ where
  toFun ω := coefficient ω i z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_sub_sum {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
    (η : Differential S ℂ) (c : ι → ℂ) (ω : ι → Differential S ℂ) (i : S.ι) (z : ℂ) :
    coefficient (η - ∑ a, c a • ω a) i z = coefficient η i z - ∑ a, c a * coefficient (ω a) i z := by
  change coeffLM S i z (η - ∑ a, c a • ω a) = _
  rw [map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem differential_ext {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
    {ω η : Differential S ℂ} (h : ∀ i z, coefficient ω i z = coefficient η i z) : ω = η :=
  Subtype.ext (funext fun i => funext fun z => h i z)

theorem chain_integral_sub_sum {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M} {n : ℕ}
    (C : ChartChain S n) (η : Differential S ℂ) (c : ι → ℂ) (ω : ι → Differential S ℂ) :
    C.integral (η - ∑ a, c a • ω a) = C.integral η - ∑ a, c a * C.integral (ω a) := by
  change C.integralLinearMap (η - ∑ a, c a • ω a) = _
  rw [map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- The marked chart indices. -/
def mk2 (e₁ e₂ : S.ι) : Fin 2 → S.ι := ![e₁, e₂]

@[simp] theorem mk2_zero : mk2 e₁ e₂ 0 = e₁ := rfl

@[simp] theorem mk2_one : mk2 e₁ e₂ 1 = e₂ := rfl

/-- The target of an atlas chart as an open set. -/
def targetOpens (S : FiniteHolAtlas X) (i : S.ι) : TopologicalSpace.Opens ℂ :=
  ⟨(S.chart i).target, (S.chart i).open_target⟩

theorem closedBall_subset_mk2 (D : FixedScalarKernelData B S e₁ e₂) (i : Fin 2) :
    Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart (mk2 e₁ e₂ i)).target := by
  fin_cases i
  · change _ ⊆ (S.chart e₁).target
    rw [D.first_chart]; exact B.first_disk
  · change _ ⊆ (S.chart e₂).target
    rw [D.second_chart]; exact B.second_disk

theorem openAtlas_target_subset (U : TopologicalSpace.Opens X) (hU : Nonempty U) (i : S.ι) :
    ((openAtlas S U hU).chart i).target ⊆ (S.chart i).target :=
  (S.chart i).subtypeRestr_target_subset hU

variable [ChartedSpace ℂ X]

theorem continuousOn_coeff_sum (ω : ι → Differential S ℂ) (κ : ι → ℂ → ℂ) (i : S.ι)
    (U : Set ℂ) (hU : U ⊆ (S.chart i).target) (ρ : ℝ)
    (hκ : ∀ a, ContinuousOn (κ a) (Metric.sphere 0 ρ)) :
    ContinuousOn (Function.uncurry fun z w => ∑ a, κ a w * coefficient (ω a) i z)
      (U ×ˢ Metric.sphere 0 ρ) := by
  have : (Function.uncurry fun z w => ∑ a, κ a w * coefficient (ω a) i z) =
      fun p : ℂ × ℂ => ∑ a, κ a p.2 * coefficient (ω a) i p.1 := by
    funext p; rfl
  rw [this]
  apply continuousOn_finset_sum
  intro a _
  apply ContinuousOn.mul
  · exact (hκ a).comp continuousOn_snd (fun p hp => hp.2)
  · exact ((coefficient_holomorphic (ω a) i).continuousOn.mono hU).comp continuousOn_fst
      (fun p hp => hp.1)

/-- **The corrected kernel data**: seed `D.seed - ∑ c a • ω a`, scalar kernels
`K j i z w - ∑ κ j a w * ω a (i, z)`, regular parts corrected by the marked-chart coefficients. -/
def _root_.ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.correct (D : FixedScalarKernelData B S e₁ e₂)
    (ω : ι → Differential S ℂ) (c : ι → ℂ) (κ : Fin 2 → ι → ℂ → ℂ)
    (hκ : ∀ j a, ContinuousOn (κ j a) (Metric.sphere 0 D.radius)) :
    FixedScalarKernelData B S e₁ e₂ where
  first_chart := D.first_chart
  second_chart := D.second_chart
  radius := D.radius
  radius_pos := D.radius_pos
  radius_lt_quarter := D.radius_lt_quarter
  regularOpen i j := D.regularOpen i j ⊓ targetOpens S (mk2 e₁ e₂ i)
  closedDisk i j := Set.subset_inter (D.closedDisk i j) (closedBall_subset_mk2 D i)
  regularScalar i j z w :=
    D.regularScalar i j z w - ∑ a, κ j a w * coefficient (ω a) (mk2 e₁ e₂ i) z
  regular_joint i j := by
    apply ContinuousOn.sub
    · exact (D.regular_joint i j).mono (Set.prod_mono Set.inter_subset_left subset_rfl)
    · exact continuousOn_coeff_sum ω (κ j) _ _ (fun z hz => hz.2) _ (hκ j)
  regular_scalar_holomorphic i j w hw := by
    apply DifferentiableOn.sub
    · exact (D.regular_scalar_holomorphic i j w hw).mono Set.inter_subset_left
    · apply DifferentiableOn.fun_sum
      intro a _
      exact ((coefficient_holomorphic (ω a) _).mono (fun z hz => hz.2)).const_mul _
  kernelScalar j i z w := D.kernelScalar j i z w - ∑ a, κ j a w * coefficient (ω a) i z
  kernel_joint j i := by
    apply ContinuousOn.sub (D.kernel_joint j i)
    exact continuousOn_coeff_sum ω (κ j) i _
      (openAtlas_target_subset B.exterior B.exterior_nonempty i) _ (hκ j)
  kernel_scalar_holomorphic j i w hw := by
    apply DifferentiableOn.sub (D.kernel_scalar_holomorphic j i w hw)
    apply DifferentiableOn.fun_sum
    intro a _
    exact (coefficient_holomorphic (restrict (ω a) B.exterior B.exterior_nonempty) i).const_mul _
  kernel_covector j i i' z hz w hw := by
    have hK := D.kernel_covector j i i' z hz w hw
    have hω : ∀ a, coefficient (ω a) i z =
        deriv (transition (openAtlas S B.exterior B.exterior_nonempty).chart i i') z *
          coefficient (ω a) i'
            (transition (openAtlas S B.exterior B.exterior_nonempty).chart i i' z) :=
      fun a => coefficient_transform (restrict (ω a) B.exterior B.exterior_nonempty) i i' hz
    simp only [hK, hω, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  seedRegular i z := D.seedRegular i z - ∑ a, c a * coefficient (ω a) (mk2 e₁ e₂ i) z
  seedRegular_holomorphic i := by
    apply DifferentiableOn.sub (D.seedRegular_holomorphic i)
    apply DifferentiableOn.fun_sum
    intro a _
    exact ((coefficient_holomorphic (ω a) _).mono (closedBall_subset_mk2 D i)).const_mul _
  seed := D.seed - ∑ a, c a • restrict (ω a) B.exterior B.exterior_nonempty
  residue := D.residue
  seed_first x hx h := by
    rw [coefficient_sub_sum, D.seed_first x hx h]
    simp only [coefficient_restrict, mk2_zero]
    ring
  seed_second x hx h := by
    rw [coefficient_sub_sum, D.seed_second x hx h]
    simp only [coefficient_restrict, mk2_one]
    ring
  kernel_first_regular x hx h w hw := by
    change _ - _ = _ - ∑ a, κ 0 a w * coefficient (ω a) e₁ _
    rw [D.kernel_first_regular x hx h w hw]
  kernel_second_regular x hx h w hw := by
    change _ - _ = _ - ∑ a, κ 1 a w * coefficient (ω a) e₂ _
    rw [D.kernel_second_regular x hx h w hw]
  kernel_first_principal x hx h w hw := by
    change _ = (_ - ∑ a, κ 1 a w * coefficient (ω a) e₁ _) - (_ - _)
    rw [D.kernel_first_principal x hx h w hw]
    ring
  kernel_second_principal x hx h w hw := by
    change _ = (_ - ∑ a, κ 0 a w * coefficient (ω a) e₂ _) - (_ - _)
    rw [D.kernel_second_principal x hx h w hw]
    ring

section CorrectLemmas

variable (D : FixedScalarKernelData B S e₁ e₂)
    (ω : ι → Differential S ℂ) (c : ι → ℂ) (κ : Fin 2 → ι → ℂ → ℂ)
    (hκ : ∀ j a, ContinuousOn (κ j a) (Metric.sphere 0 D.radius))

theorem _root_.ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.correct_seed : (D.correct ω c κ hκ).seed =
    D.seed - ∑ a, c a • restrict (ω a) B.exterior B.exterior_nonempty := rfl

theorem _root_.ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.correct_residue : (D.correct ω c κ hκ).residue = D.residue := rfl

theorem _root_.ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.correct_radius : (D.correct ω c κ hκ).radius = D.radius := rfl

theorem _root_.ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.correct_scalarKernelAt (j : Fin 2) (w : PoleCircle D.radius) :
    (D.correct ω c κ hκ).scalarKernelAt j w =
      D.scalarKernelAt j w - ∑ a, κ j a w • restrict (ω a) B.exterior B.exterior_nonempty := by
  apply differential_ext
  intro i z
  rw [coefficient_sub_sum]
  rfl

end CorrectLemmas

/-- **Chain periods of a scalar kernel are continuous in the pole.** -/
theorem scalarKernel_chain_continuous (D : FixedScalarKernelData B S e₁ e₂) (j : Fin 2) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    Continuous (fun w : PoleCircle D.radius => C.integral (D.scalarKernelAt j w)) := by
  unfold ChartChain.integral
  apply continuous_finset_sum
  intro k _
  let p : ℝ → ℝ := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpI : ∀ t, p t ∈ uIcc (0 : ℝ) 1 := fun t => by
    rw [uIcc_of_le zero_le_one]; exact (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1, p t = t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simp only [p, Set.projIcc_of_mem zero_le_one ht]
  let f : PoleCircle D.radius → ℝ → ℂ := fun w t =>
    deriv (C.curve k) (p t) * D.kernelScalar j (C.index k) (C.curve k (p t)) w
  have hf : Continuous f.uncurry := by
    apply Continuous.mul
    · exact ((C.smooth k).continuous_deriv le_rfl).comp (hp.comp continuous_snd)
    · have hc : Continuous fun q : PoleCircle D.radius × ℝ => (C.curve k (p q.2), (q.1 : ℂ)) :=
        ((C.smooth k).continuous.comp (hp.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp continuous_fst)
      refine (D.kernel_joint j (C.index k)).comp_continuous hc (fun q => ⟨C.mem k (hpI q.2), q.1.2⟩)
  have heq : (fun w : PoleCircle D.radius => period (D.scalarKernelAt j w) (C.index k) (C.curve k)) =
      fun w => ∫ t in (0 : ℝ)..1, f w t := by
    funext w
    unfold period
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [f, hpt t ht, smul_eq_mul]
    rfl
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

end ArithCoh.Jorgenson.Degeneration.LiftCompletion
