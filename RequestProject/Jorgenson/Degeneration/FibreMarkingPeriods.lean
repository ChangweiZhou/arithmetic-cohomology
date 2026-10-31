module

public import RequestProject.Jorgenson.Degeneration.FayActualOneNodePeriods
public import RequestProject.Theta.Core.Statements

/-!
# The fibre period matrix is Fay's `bPeriodMatrix`

* `periodMatrix_eq_of_isNormalizedPeriodMatrix`: the normalised period matrix of a symplectic
  marking is **unique** — it only uses the Riemann relation (α) `holo_alt` of the marking: two
  A-normalised families differ by forms with vanishing A-periods, and (α) against an
  A-normalised form kills their B-periods.
* `periodMatrix_eq_bPeriodMatrix`: if the marking loops of the fibre have the same periods as
  Codex's chains `N.aCycles n`, `N.bCycles n` on Codex's normalized forms `N.form n j`, then
  `periodMatrix _ mF = N.bPeriodMatrix P … n` (with `N.a_periods` giving the A-normalisation).
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.FibreMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Fay

universe u v w

section General

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- **Uniqueness of the normalised period matrix** (from the relation (α) alone). -/
theorem periodMatrix_eq_of_isNormalizedPeriodMatrix (m : ArithCoh.Theta.SymplecticMarking S κ)
    {Ω : Matrix κ κ ℂ} (hΩ : ArithCoh.Theta.IsNormalizedPeriodMatrix S m Ω) :
    ArithCoh.Theta.periodMatrix S m = Ω := by
  have hspec := ArithCoh.Theta.periodMatrix_spec S m ⟨Ω, hΩ⟩
  obtain ⟨f', hA', hB'⟩ := hspec
  obtain ⟨f, hA, hB⟩ := hΩ
  ext i j
  rw [hB', hB]
  set ω := f j - f' j
  have hAω : ∀ k, m.A k ω = 0 := by
    intro k
    simp only [ω, map_sub, hA, hA', sub_self]
  have h := m.holo_alt' ω (f' i)
  simp only [hAω, zero_mul, zero_sub, hA', mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_neg_distrib, Finset.sum_ite_eq' Finset.univ i] at h
  simp only [Finset.mem_univ, if_true, neg_eq_zero] at h
  have : m.B i ω = m.B i (f j) - m.B i (f' j) := by simp only [ω, map_sub]
  rw [h] at this
  exact (sub_eq_zero.mp this.symm).symm

/-- A family of forms normalised against the A-loops gives the period matrix. -/
theorem periodMatrix_eq_of_periods (m : ArithCoh.Theta.SymplecticMarking S κ)
    (f : κ → ArithCoh.Theta.holForms S) (Ω : Matrix κ κ ℂ)
    (hA : ∀ i j, m.A i (f j) = if i = j then 1 else 0) (hB : ∀ i j, m.B i (f j) = Ω i j) :
    ArithCoh.Theta.periodMatrix S m = Ω :=
  periodMatrix_eq_of_isNormalizedPeriodMatrix S m ⟨f, hA, fun i j => (hB i j).symm⟩

end General

/-! ### Codex's actual Fay periods -/

section Fay

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
variable (P : FixedBPeriodData N r hr hr1)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- The marking loops of the fibre have Codex's A-periods on Codex's forms. -/
def HasFayAPeriods (n : ℕ) (mF : ArithCoh.Theta.SymplecticMarking
    (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) (ι ⊕ Unit)) : Prop :=
  ∀ a j, (mF.a a).chain.integral (N.form hcharts hfirst hsecond n j) =
    (N.aCycles hcharts hfirst hsecond n a).integral (N.form hcharts hfirst hsecond n j)

/-- The marking loops of the fibre have Codex's B-periods on Codex's forms. -/
def HasFayBPeriods (n : ℕ) (mF : ArithCoh.Theta.SymplecticMarking
    (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) (ι ⊕ Unit)) : Prop :=
  ∀ i j, (mF.b i).chain.integral (N.form hcharts hfirst hsecond n j) =
    (N.bCycles P hcharts hfirst hsecond n i).integral (N.form hcharts hfirst hsecond n j)

/-- **The fibre period identification.** A fibre marking whose loops have Codex's A- and
B-periods on Codex's normalized forms has period matrix Codex's `bPeriodMatrix`. -/
theorem periodMatrix_eq_bPeriodMatrix (n : ℕ) (mF : ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) (ι ⊕ Unit))
    (hA : HasFayAPeriods N hcharts hfirst hsecond n mF)
    (hB : HasFayBPeriods N P hcharts hfirst hsecond n mF) :
    ArithCoh.Theta.periodMatrix _ mF = N.bPeriodMatrix P hcharts hfirst hsecond n := by
  refine periodMatrix_eq_of_periods _ mF
    (fun j => ArithCoh.Theta.differentialToHolForm _ (N.form hcharts hfirst hsecond n j)) _
    (fun i j => ?_) (fun i j => ?_)
  · rw [ArithCoh.Theta.SymplecticMarking.A_apply, ArithCoh.Theta.chainIntegral_differentialToHolForm,
      hA i j]
    exact N.a_periods hcharts hfirst hsecond n i j
  · rw [ArithCoh.Theta.SymplecticMarking.B_apply, ArithCoh.Theta.chainIntegral_differentialToHolForm,
      hB i j]
    rfl

/-- The `hΩF` hypothesis of `ThetaCharDegenerationFibre`, from eventual period agreement. -/
theorem eventually_bPeriodMatrix_eq_periodMatrix (mF : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts hfirst hsecond) (ι ⊕ Unit))
    (hA : ∀ᶠ n in Filter.atTop, HasFayAPeriods N hcharts hfirst hsecond n (mF n))
    (hB : ∀ᶠ n in Filter.atTop, HasFayBPeriods N P hcharts hfirst hsecond n (mF n)) :
    ∀ᶠ n in Filter.atTop, N.bPeriodMatrix P hcharts hfirst hsecond n =
      ArithCoh.Theta.periodMatrix _ (mF n) := by
  filter_upwards [hA, hB] with n hAn hBn
  exact (periodMatrix_eq_bPeriodMatrix N P hcharts hfirst hsecond n (mF n) hAn hBn).symm

end Fay

end ArithCoh.Jorgenson.Degeneration.FibreMarking
