module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusLoops
public import RequestProject.Theta.Surface.Bilinear
public import RequestProject.Theta.Surface.PartitionIndependence

/-!
# The symplectic marking of the marked flat torus (modulo the area identity)

* `formInner_smul_smul`: the area pairing is sesquilinear;
* `TorusAreaIdentity b hb`: the single analytic input `⟨dW, dW⟩_P = b` (the flat area of
  `ℂ / (ℤ + ibℤ)`) for every chart partition `P`;
* `torusMarking b hb hA : SymplecticMarking (torusBaseAtlas b hb) Unit` with `a = torusALoop`,
  `b = torusBLoop`: `holo_alt` and `generates` are proved outright (every holomorphic form is
  `c • dW`, the periods of `dW` along `a`, `b` are `1`, `ib`, and along any closed chain a lattice
  vector), `inner_eq` from `hA`;
* `torusMarking_periodMatrix`: its period matrix is `Ωt b = (ib)`;
* the member-1 fields `pairZero_mB₁ hA`, `pairZero_hΩ₁ hA`, `pairZero_ε₁ hA`, `pairZero_hε₁ hA`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open scoped ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-- The area pairing is sesquilinear. -/
theorem formInner_smul_smul {M : Type} [TopologicalSpace M] (S : FiniteHolAtlas M)
    (P : ArithCoh.Theta.ChartPartition S) (c d : ℂ) (f g : ArithCoh.Theta.holForms S) :
    ArithCoh.Theta.formInner S P (c • f) (d • g) =
      c * conj d * ArithCoh.Theta.formInner S P f g := by
  letI := S.fintype
  rw [ArithCoh.Theta.formInner_eq_sum_chartIntegral, ArithCoh.Theta.formInner_eq_sum_chartIntegral,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ArithCoh.Theta.chartIntegral
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change _ * (c * f.1 i z) * conj (d * g.1 i z) = _
  rw [map_mul]
  ring

variable (b : ℝ) (hb : 0 < b)

/-- **The area identity** `⟨dW, dW⟩ = b` (the only input of `torusMarking` not proved here). -/
def TorusAreaIdentity : Prop :=
  ∀ P : ArithCoh.Theta.ChartPartition (torusBaseAtlas b hb),
    ArithCoh.Theta.formInner _ P (torusDW b hb) (torusDW b hb) = (b : ℂ)

theorem torus_exists_smul (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) :
    ∃ c : ℂ, f = c • torusDW b hb :=
  ⟨_, torus_holForm_eq_smul b hb f⟩

/-- **The symplectic marking of the marked flat torus**, given the area identity. -/
def torusMarking (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.SymplecticMarking (torusBaseAtlas b hb) Unit where
  a _ := torusALoop b hb
  b _ := torusBLoop b hb
  holo_alt f g := by
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    obtain ⟨d, rfl⟩ := torus_exists_smul b hb g
    simp only [map_smul, torusALoop_dW, torusBLoop_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    ring
  inner_eq P f g := by
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    obtain ⟨d, rfl⟩ := torus_exists_smul b hb g
    rw [formInner_smul_smul, hA P]
    simp only [map_smul, torusALoop_dW, torusBLoop_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  generates γ := by
    obtain ⟨m, n, hmn⟩ := (mem_lat_iff b hb).mp (torusDW_loop_mem_lat b hb γ)
    refine ⟨fun _ => m, fun _ => n, fun f => ?_⟩
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    simp only [map_smul, torusALoop_dW, torusBLoop_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul, hmn]
    ring

theorem torusMarking_isNormalized (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.IsNormalizedPeriodMatrix _ (torusMarking b hb hA) (Ωt b) := by
  refine ⟨fun _ => torusDW b hb, fun i j => ?_, fun i j => ?_⟩
  · simp only [ArithCoh.Theta.SymplecticMarking.A_apply]
    exact (torusALoop_dW b hb).trans (if_pos trivial).symm
  · simp only [ArithCoh.Theta.SymplecticMarking.B_apply]
    exact (torusBLoop_dW b hb).symm

/-- **The period matrix of the torus marking is `(ib)`.** -/
theorem torusMarking_periodMatrix (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.periodMatrix _ (torusMarking b hb hA) = Ωt b :=
  ArithCoh.Theta.periodMatrix_eq_of_isNormalized _ _ (torusMarking_isNormalized b hb hA)

/-- The genus of the marked torus is `1`. -/
theorem torus_genus : ArithCoh.Theta.genus (torusBaseAtlas b hb) = 1 := by
  rw [ArithCoh.Theta.genus_eq_finrank, finrank_eq_one_iff']
  refine ⟨torusDW b hb, torusDW_ne_zero b hb, fun f => ⟨torusFormConst b hb f, ?_⟩⟩
  exact (torus_holForm_eq_smul b hb f).symm

/-! ### The member-1 fields of `pairZero` -/

/-- `mB₁`. -/
def pairZero_mB₁ (hA : TorusAreaIdentity 1 one_pos) :
    ArithCoh.Theta.SymplecticMarking pairZero.pair.S₁ pairZero.ι₁ :=
  torusMarking 1 one_pos hA

/-- `hΩ₁`: the Fay old period matrix is the period matrix of `mB₁`. -/
theorem pairZero_hΩ₁ (hA : TorusAreaIdentity 1 one_pos) :
    pairZero_P₁.oldPeriodMatrix =
      ArithCoh.Theta.periodMatrix pairZero.pair.S₁ (pairZero_mB₁ hA) :=
  pairZero_thm24₁.1.trans (torusMarking_periodMatrix 1 one_pos hA).symm

open ArithCoh.Jorgenson.ThetaBridge in
/-- `ε₁`: the spin characteristic of `torusMarkedSpin 1 true true` w.r.t. `mB₁`. -/
def pairZero_ε₁ (hA : TorusAreaIdentity 1 one_pos) : ArithCoh.Theta.HalfChar pairZero.ι₁ :=
  (fun i => ArithCoh.Theta.spinQuadratic pairZero.pair.S₁ (spinCocycle pairZero.pair.Q₁)
      (spinData_spinCocycle pairZero.pair.Q₁) ((pairZero_mB₁ hA).a i).toImmersedLoop,
    fun i => ArithCoh.Theta.spinQuadratic pairZero.pair.S₁ (spinCocycle pairZero.pair.Q₁)
      (spinData_spinCocycle pairZero.pair.Q₁) ((pairZero_mB₁ hA).b i).toImmersedLoop)

open ArithCoh.Jorgenson.ThetaBridge in
/-- `hε₁`. -/
theorem pairZero_hε₁ (hA : TorusAreaIdentity 1 one_pos) :
    ArithCoh.Theta.IsSpinCharacteristic pairZero.pair.S₁ (pairZero_mB₁ hA)
      (spinCocycle pairZero.pair.Q₁) (spinData_spinCocycle pairZero.pair.Q₁) (pairZero_ε₁ hA) :=
  rfl

/-- `hm₁`-type fact: `genus S₁ = card ι₁ = 1`. -/
theorem pairZero_genus₁ : ArithCoh.Theta.genus pairZero.pair.S₁ = Fintype.card pairZero.ι₁ := by
  change ArithCoh.Theta.genus (torusBaseAtlas 1 one_pos) = Fintype.card Unit
  rw [torus_genus, Fintype.card_unit]

end ArithCoh.Jorgenson.Degeneration.PairZero
