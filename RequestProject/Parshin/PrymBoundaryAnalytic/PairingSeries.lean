module
public import RequestProject.Parshin.PrymBoundaryAnalytic.SeriesEnergy
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Matrix
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Weighted square summability of holomorphic mode coefficients. -/
def finiteRegularEnergy (a : ℕ → ℂ) : Prop :=
  Summable (fun n => ‖a n‖^2/(n+1))

def pairedCoefficients (a b : ℕ → ℂ) (n : ℕ) : ℂ := a n * conj (b n)

theorem pairedCoefficients_summable (a b : ℕ → ℂ)
    (ha : finiteRegularEnergy a) (hb : finiteRegularEnergy b) :
    Summable (fun n => ‖pairedCoefficients a b n‖/(n+1)) := by
  apply ((ha.add hb).div_const 2).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖pairedCoefficients a b n‖/(n+1))]
  rw [pairedCoefficients,norm_mul,Complex.norm_conj]
  have hd : 0 < (n : ℝ)+1 := by positivity
  have hab : ‖a n‖ * ‖b n‖ ≤ (‖a n‖^2 + ‖b n‖^2)/2 := by
    nlinarith [sq_nonneg (‖a n‖-‖b n‖)]
  calc
    _ ≤ ((‖a n‖^2+‖b n‖^2)/2)/(n+1) := div_le_div_of_nonneg_right hab hd.le
    _ = _ := by ring

/-- Exponential coefficient decay, as in a series extending beyond the outer
circle, proves finite regular energy by comparison with a geometric series. -/
theorem finiteRegularEnergy_of_geometric_bound (a : ℕ → ℂ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hbound : ∀ n, ‖a n‖ ≤ M*r^n) : finiteRegularEnergy a := by
  have hr₂ : r^2 < 1 := by nlinarith
  have hsum : Summable (fun n : ℕ => M^2*(r^2)^n) :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left (M^2)
  apply hsum.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖a n‖^2/(n+1))]
  have hs : ‖a n‖^2 ≤ M^2*(r^2)^n := by
    have hprod : 0 ≤ M*r^n := mul_nonneg hM (pow_nonneg hr _)
    have hle := mul_self_le_mul_self (norm_nonneg (a n)) (hbound n)
    simpa [sq,mul_pow,pow_mul,mul_assoc,mul_left_comm,mul_comm] using hle
  calc
    _ ≤ ‖a n‖^2 := div_le_self (sq_nonneg _) (by norm_cast; omega)
    _ ≤ _ := hs

/-- The coefficient pairing's limiting annular regular Gram entry. -/
theorem regular_pairing_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (a b : ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hρrange : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (ha : finiteRegularEnergy a) (hb : finiteRegularEnergy b) :
    Tendsto (fun x => regularEnergy (ρ x) (pairedCoefficients a b)) l
      (𝓝 (∑' n : ℕ, (1/(n+1) : ℝ)*pairedCoefficients a b n)) :=
  regularEnergy_tendsto ρ _ hρ hρrange (pairedCoefficients_summable a b ha hb)

/-- Regular matrix entries from both sides of the collar. The factor π
is the actual radial factor derived in the finite collar integral. -/
def collarRegularMatrix {d : ℕ} (ρ : ℝ) (a b : Fin d → ℕ → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j =>
  (Real.pi : ℂ)*(regularEnergy ρ (pairedCoefficients (a i) (a j))+
    regularEnergy ρ (pairedCoefficients (b i) (b j)))

def collarRegularLimit {d : ℕ} (a b : Fin d → ℕ → ℂ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => (Real.pi : ℂ)*
      ((∑' n : ℕ, (1/(n+1) : ℝ)*pairedCoefficients (a i) (a j) n)+
       (∑' n : ℕ, (1/(n+1) : ℝ)*pairedCoefficients (b i) (b j) n))

theorem collarRegularMatrix_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (a b : Fin d → ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hρrange : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (ha : ∀ i, finiteRegularEnergy (a i)) (hb : ∀ i, finiteRegularEnergy (b i)) :
    Tendsto (fun x => collarRegularMatrix (ρ x) a b) l (𝓝 (collarRegularLimit a b)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_const_nhds.mul
    ((regular_pairing_tendsto ρ (a i) (a j) hρ hρrange (ha i) (ha j)).add
      (regular_pairing_tendsto ρ (b i) (b j) hρ hρrange (hb i) (hb j)))

end ArithCoh.Parshin.PrymBoundaryAnalytic
