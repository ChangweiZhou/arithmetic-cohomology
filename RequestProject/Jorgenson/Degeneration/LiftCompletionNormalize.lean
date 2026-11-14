module

public import RequestProject.Jorgenson.Degeneration.LiftCompletionCorrect

/-!
# A-normalization of an unnormalized kernel family and the fixed first-kind basis

Generic (surface `X`, atlas `S`, marked charts `B`). Input: a family
`data : ι ⊕ Unit → FixedScalarKernelData B S e₁ e₂` with the residues of a seed collection whose
first-kind seeds are restrictions of **global** differentials `ω a`, and closed exterior chains
`A a` on which the `ω` are normalized.

* `normalizeFamily … : NormalizedSeedCollection B S e₁ e₂`: every datum corrected by the `ω a`
  with its A-periods (seeds: `∫_{A a} seed - δ`; kernels: the pole-dependent A-periods);
* `normalizeFamily_seed_inl`: the first-kind seeds are unchanged (`= restrict (ω a)`);
* `firstKindOfExpansion`: the fixed normalized first-kind basis `ω`, from the extension of
  regular exterior differentials (`ExtendsRegular`) and the expansion of global differentials by
  their A-periods on the `A a`.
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
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The pole-dependent A-period of a scalar kernel (extended by `0` off the pole circle). -/
def kernelPeriod (D : FixedScalarKernelData B S e₁ e₂) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) (k : Fin 2) (w : ℂ) : ℂ :=
  if hw : w ∈ Metric.sphere (0 : ℂ) D.radius then C.integral (D.scalarKernelAt k ⟨w, hw⟩) else 0

theorem kernelPeriod_continuousOn (D : FixedScalarKernelData B S e₁ e₂) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) (k : Fin 2) :
    ContinuousOn (kernelPeriod D C k) (Metric.sphere 0 D.radius) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (Metric.sphere (0 : ℂ) D.radius).restrict (kernelPeriod D C k) =
      fun w : PoleCircle D.radius => C.integral (D.scalarKernelAt k w) := by
    funext w
    rw [Set.restrict_apply, kernelPeriod, dif_pos w.2]
  rw [this]
  exact scalarKernel_chain_continuous D k C

theorem kernelPeriod_apply (D : FixedScalarKernelData B S e₁ e₂) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) (k : Fin 2)
    (w : PoleCircle D.radius) : kernelPeriod D C k w = C.integral (D.scalarKernelAt k w) := by
  rw [kernelPeriod, dif_pos w.2]

section Family

variable (data : ι ⊕ Unit → FixedScalarKernelData B S e₁ e₂) (ω : ι → Differential S ℂ)
  (m : ι → ℕ) (A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a))

/-- The seed corrections `∫_{A a} seed_j - δ`. -/
def seedCorr (j : ι ⊕ Unit) (a : ι) : ℂ :=
  (A a).integral (data j).seed - if (Sum.inl a : ι ⊕ Unit) = j then 1 else 0

/-- The corrected datum of index `j`. -/
def correctedDatum (j : ι ⊕ Unit) : FixedScalarKernelData B S e₁ e₂ :=
  (data j).correct ω (seedCorr data m A j) (fun k a => kernelPeriod (data j) (A a) k)
    (fun k a => kernelPeriod_continuousOn (data j) (A a) k)

variable (hA : ∀ a b, (A a).integral (restrict (ω b) B.exterior B.exterior_nonempty) =
  if a = b then 1 else 0)
include hA

theorem correctedDatum_seedAPeriods (a : ι) (j : ι ⊕ Unit) :
    (A a).integral (correctedDatum data ω m A j).seed =
      if (Sum.inl a : ι ⊕ Unit) = j then 1 else 0 := by
  rw [correctedDatum, FixedScalarKernelData.correct_seed, chain_integral_sub_sum]
  simp only [hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    seedCorr]
  ring

theorem correctedDatum_kernelAPeriods (a : ι) (j : ι ⊕ Unit) (k : Fin 2)
    (w : PoleCircle (correctedDatum data ω m A j).radius) :
    (A a).integral ((correctedDatum data ω m A j).scalarKernelAt k w) = 0 := by
  change (A a).integral (((data j).correct ω (seedCorr data m A j)
    (fun k a => kernelPeriod (data j) (A a) k)
    (fun k a => kernelPeriod_continuousOn (data j) (A a) k)).scalarKernelAt k w) = 0
  rw [FixedScalarKernelData.correct_scalarKernelAt, chain_integral_sub_sum]
  simp only [hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [kernelPeriod_apply (data j) (A a) k w]
  exact sub_self _

variable (hseed : ∀ a, (data (Sum.inl a)).seed = restrict (ω a) B.exterior B.exterior_nonempty)
include hseed

theorem correctedDatum_seed_inl (a : ι) :
    (correctedDatum data ω m A (Sum.inl a)).seed =
      restrict (ω a) B.exterior B.exterior_nonempty := by
  rw [correctedDatum, FixedScalarKernelData.correct_seed]
  have h0 : ∀ b, seedCorr data m A (Sum.inl a) b = 0 := by
    intro b
    simp only [seedCorr, hseed, hA, Sum.inl.injEq]
    exact sub_self _
  simp only [h0, zero_smul, Finset.sum_const_zero, sub_zero, hseed]

omit hseed in
/-- **The A-normalized seed collection** of an unnormalized family. -/
def normalizeFamily (hclosed : ∀ a, (A a).finish = (A a).start)
    (hres : ∀ j, (data j).residue =
      if j = Sum.inr () then 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I) else 0) :
    NormalizedSeedCollection (ι := ι) B S e₁ e₂ where
  data := correctedDatum data ω m A
  oldSegments := m
  oldA := A
  oldA_closed := hclosed
  seedAPeriods a j := correctedDatum_seedAPeriods data ω m A hA a j
  seedResidues j := (hres j)
  kernelAPeriods a j k w := correctedDatum_kernelAPeriods data ω m A hA a j k w

theorem normalizeFamily_seed_inl (hclosed : ∀ a, (A a).finish = (A a).start)
    (hres : ∀ j, (data j).residue =
      if j = Sum.inr () then 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I) else 0) (a : ι) :
    ((normalizeFamily data ω m A hA hclosed hres).data (Sum.inl a)).seed =
      restrict (ω a) B.exterior B.exterior_nonempty :=
  correctedDatum_seed_inl data ω m A hA hseed a

end Family

/-! ### The fixed normalized first-kind basis -/

/-- Regular exterior differentials extend to global differentials (coefficients agree on the
exterior chart targets). -/
def ExtendsRegular (B : BaseCharts X) (S : FiniteHolAtlas X) (e₁ e₂ : S.ι) : Prop :=
  ∀ η : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ,
    RegularFixedExterior B S e₁ e₂ η →
      ∃ η' : Differential S ℂ, ∀ i z, z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target →
        coefficient η i z = coefficient η' i z

/-- Chain integrals only see coefficients on the chart targets. -/
theorem chain_integral_congr_target {M : Type u} [TopologicalSpace M] {S' : FiniteHolAtlas M}
    {n : ℕ} (C : ChartChain S' n) {η η' : Differential S' ℂ}
    (h : ∀ i z, z ∈ (S'.chart i).target → coefficient η i z = coefficient η' i z) :
    C.integral η = C.integral η' := by
  rw [← ChartChain.classIntegral_classOf, ← ChartChain.classIntegral_classOf,
    (classOf_eq_iff η η').mpr h]

/-- **The fixed normalized first-kind basis** from the extension of regular exterior
differentials and the expansion of every global differential by its A-periods. -/
def firstKindOfExpansion (ω : ι → Differential S ℂ) (m : ι → ℕ)
    (A : ∀ a, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m a))
    (hA : ∀ a b, (A a).integral (restrict (ω b) B.exterior B.exterior_nonempty) =
      if a = b then 1 else 0)
    (hext : ExtendsRegular B S e₁ e₂)
    (hexp : ∀ η : Differential S ℂ, ∀ i z, z ∈ (S.chart i).target →
      coefficient η i z =
        ∑ a, (A a).integral (restrict η B.exterior B.exterior_nonempty) * coefficient (ω a) i z) :
    FixedNormalizedFirstKindBasis B S e₁ e₂ m A where
  form := ω
  normalized := hA
  complete η hη i z hz := by
    obtain ⟨η', hη'⟩ := hext η hη
    rw [hη' i z hz, hexp η' i z (openAtlas_target_subset B.exterior B.exterior_nonempty i hz)]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    exact (chain_integral_congr_target (A a) (fun i z hz => hη' i z hz)).symm

end ArithCoh.Jorgenson.Degeneration.LiftCompletion
