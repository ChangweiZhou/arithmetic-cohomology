module

public import RequestProject.Jorgenson.ForwardSpinCoverIndexCore

public import RequestProject.Jorgenson.ForwardSpinCoverHeatDirectSum
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTerm
public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original index-two elliptic covering heat and spectral control

The full x/y/diagonal covering heat functions were defined from
the original Fourier eigenvalues. Their exact equality with scalar
plus the corresponding half-spin heat trace has already been proved
by a FULL parity/shear index equivalence and absolute Gaussian
summability, without assuming any determinant identity.

The following now supplies:
  * genuine cover-lattice Gaussian summability (all Z² modes);
  * the precise SINGLE scalar harmonic zero mode;
  * true two-term heat expansion
      H_cover(t) = 2*b/(4*pi*t) + O(t),
    with *zero constant term* and a derived error bound;
  * SpectralControl of the genuine cover eigenvalues for Mellin zeta.

The spin heat summand has no zero mode by its actual half-shift gap.
The cover's area is twice the base area, exactly accounting for the
factor of two in the t^-1 heat coefficient.

No compilation, CI, new branch, or target-valued hypothesis.
-/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Every original x/y/diagonal covering has exactly one
harmonic zero frequency, the lattice origin. -/
theorem spinDoubleCoverEigenvalue_zero_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : b ≠ 0)
    (p : ℤ × ℤ) :
    spinDoubleCoverEigenvalue c a b p.1 p.2 = 0 ↔
      p = (0,0) := by
  rcases p with ⟨r,n⟩
  cases c with
  | x =>
    change flatTorusEigenvalue a b ((r : ℝ)/2) (n : ℝ) = 0 ↔
      (r,n) = (0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hr : (r : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast hr
      have hnz : n = 0 := by exact_mod_cast h2
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp
  | y =>
    change flatTorusEigenvalue a b (r : ℝ) ((n : ℝ)/2) = 0 ↔
      (r,n) = (0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hn : (n : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast h1
      have hnz : n = 0 := by exact_mod_cast hn
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp
  | diagonal =>
    change flatTorusEigenvalue a b ((r : ℝ)/2)
      ((n : ℝ)-(r : ℝ)/2) = 0 ↔ (r,n)=(0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hr : (r : ℝ) = 0 := by linarith
      have hn : (n : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast hr
      have hnz : n = 0 := by exact_mod_cast hn
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp

theorem spinDoubleCoverZeroIndex_card_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : b ≠ 0) :
    Nat.card (ZeroIndex (spinDoubleCoverIndexEigenvalue c a b)) = 1 := by
  letI : Unique (ZeroIndex (spinDoubleCoverIndexEigenvalue c a b)) :=
    { default := ⟨(0,0),
        (spinDoubleCoverEigenvalue_zero_iff c a b hb (0,0)).mpr rfl⟩
      uniq := fun p => Subtype.ext
        ((spinDoubleCoverEigenvalue_zero_iff c a b hb p.val).mp
          p.property) }
  exact Nat.card_unique

/-- Every covering frequency is genuinely summable at every
positive time. The proof uses the independently proved scalar
and spin Gaussian summability, assembled through the true
global covering-index equivalence. -/
theorem spinDoubleCoverHeat_summable
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-t * spinDoubleCoverIndexEigenvalue c a b p)) := by
  let E := spinDoubleCoverParityEquiv c
  let f : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-t * spinDoubleCoverIndexEigenvalue c a b p)
  have he (p : ℤ × ℤ) :
      f (E (.inl p)) =
        Real.exp (-t * spinHalfEigenvalue a b false false p.1 p.2) := by
    dsimp only [f, E, spinDoubleCoverIndexEigenvalue]
    rw [spinDoubleCoverEven_mode]
  have ho (p : ℤ × ℤ) :
      f (E (.inr p)) =
        Real.exp (-t * spinHalfEigenvalue a b
          (spinCoverEpsilon c) (spinCoverDelta c) p.1 p.2) := by
    dsimp only [f, E, spinDoubleCoverIndexEigenvalue]
    rw [spinDoubleCoverOdd_mode]
  have hEven : Summable (fun p : ℤ × ℤ => f (E (.inl p))) := by
    simpa only [he] using
      (pairedOriginalSpinHeat_summable a b t hb ht false false)
  have hOdd : Summable (fun p : ℤ × ℤ => f (E (.inr p))) := by
    simpa only [ho] using
      (pairedOriginalSpinHeat_summable a b t hb ht
        (spinCoverEpsilon c) (spinCoverDelta c))
  have hSum : Summable (fun s : Sum (ℤ × ℤ) (ℤ × ℤ) =>
      f (E s)) :=
    Summable.sum (fun s : Sum (ℤ × ℤ) (ℤ × ℤ) => f (E s))
      hEven hOdd
  have hOriginal := hSum.comp_injective E.symm.injective
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using hOriginal

/-- The actual double cover has two times the base theta heat
leading coefficient and zero local heat constant. -/
theorem spinDoubleCoverHeat_twoTerm
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) (ht1 : t ≤ 1) :
    |spinDoubleCoverHeat c a b t -
      (2*(b/(4*Real.pi)))/t| ≤
        (2*originalSpinHeatErrorConstant a b)*t := by
  let L : ℝ := b/(4*Real.pi)
  let K : ℝ := originalSpinHeatErrorConstant a b
  have hS := spinHalfFourierHeat_twoTerm
    a b t hb ht ht1 false false
  have hT := spinHalfFourierHeat_twoTerm
    a b t hb ht ht1 (spinCoverEpsilon c) (spinCoverDelta c)
  have heq : spinDoubleCoverHeat c a b t - (2*L)/t =
      (spinHalfFourierHeat a b false false t - L/t) +
      (spinHalfFourierHeat a b (spinCoverEpsilon c)
        (spinCoverDelta c) t - L/t) := by
    rw [spinDoubleCoverHeat_eq_scalar_add_spin c a b t hb.ne' ht]
    ring
  rw [heq]
  calc
    _ ≤ |spinHalfFourierHeat a b false false t - L/t| +
      |spinHalfFourierHeat a b (spinCoverEpsilon c)
        (spinCoverDelta c) t - L/t| := abs_add_le _ _
    _ ≤ K*t+K*t := by
      have hs : |spinHalfFourierHeat a b false false t - L/t| ≤ K*t := by
        simpa only [sub_zero,div_div,L,K] using hS
      have ht' :
          |spinHalfFourierHeat a b (spinCoverEpsilon c)
            (spinCoverDelta c) t - L/t| ≤ K*t := by
        simpa only [sub_zero,div_div,L,K] using hT
      linarith
    _ = _ := by ring

/-- All cover spectral-control fields are DERIVED from the literal
Fourier eigenvalues and the actual two-term heat estimate. -/
def spinDoubleCoverSpectralControl
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    SpectralControl (spinDoubleCoverIndexEigenvalue c a b) where
  eigenvalue_nonneg := fun p => by
    rcases p with ⟨r,n⟩
    cases c <;> exact flatTorusEigenvalue_nonneg a b _ _
  heat_summable := fun t ht =>
    spinDoubleCoverHeat_summable c a b t hb.ne' ht
  time := 1
  time_pos := zero_lt_one
  growth := 2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b)
  growth_nonneg := mul_nonneg zero_le_two
    (add_nonneg (div_nonneg hb.le (by positivity))
      (originalSpinHeatErrorConstant_nonneg a b hb))
  trace_le := fun t ht ht1 => by
    have h := spinDoubleCoverHeat_twoTerm c a b t hb ht ht1
    have hUpper :=
      (abs_le.mp h).2
    have hK : 0 ≤ originalSpinHeatErrorConstant a b :=
      originalSpinHeatErrorConstant_nonneg a b hb
    have ht2 : t^2 ≤ 1 := by nlinarith
    have hsum : 2*originalSpinHeatErrorConstant a b*t ≤
        2*originalSpinHeatErrorConstant a b/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left ht2 hK]
    change spinDoubleCoverHeat c a b t ≤
      (2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b))/t
    have hsplit : (2*(b/(4*Real.pi)+originalSpinHeatErrorConstant a b))/t =
        2*(b/(4*Real.pi))/t + 2*originalSpinHeatErrorConstant a b/t := by
      ring
    linarith [hUpper,hsum]


/-- The double-cover 2-term heat expansion is populated from the
ACTUAL scalar+spin heat identity and the two independently obtained
original heat remainder bounds, not an assumed base-change formula. -/
def spinDoubleCoverTwoTermExpansion
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    TwoTermExpansion (spinDoubleCoverIndexEigenvalue c a b) where
  leading := 2*(b/(4*Real.pi))
  constantTerm := 0
  exponent := 1
  exponent_pos := zero_lt_one
  time := 1
  time_pos := zero_lt_one
  errorConstant := 2*originalSpinHeatErrorConstant a b
  errorConstant_nonneg := by
    exact mul_nonneg (by norm_num)
      (originalSpinHeatErrorConstant_nonneg a b hb)
  remainder := fun t ht ht1 => by
    change |spinDoubleCoverHeat c a b t -
      (2*(b/(4*Real.pi)))/t - 0| ≤
      (2*originalSpinHeatErrorConstant a b)*t^(1 : ℝ)
    simpa only [Real.rpow_one,sub_zero] using
      spinDoubleCoverHeat_twoTerm c a b t hb ht ht1

end ArithCoh.Jorgenson.ForwardFlatTorus
