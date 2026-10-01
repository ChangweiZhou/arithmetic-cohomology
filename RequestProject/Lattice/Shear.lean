module

public import RequestProject.Lattice.Shifted

/-!
# The explicit shear obstruction (D.06)

For `t ∈ ℝ` let `E_t = ℤ²` with the norm `‖(a, b)‖_t² = (a - t b)² + b²`, with sublattice `ℤ × 0`
and quotient by the second coordinate.  Both endpoint lattices are the standard lattice `ℤ`, and
the Gram determinant of the standard basis is `1·(t² + 1) - t² = 1` for every `t`.  The Bost-type
defect `β(t) = 2 log Θ_ℤ(1) - log Θ_{E_t}(1)` vanishes exactly for `t ∈ ℤ`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

/-- The standard lattice `ℤ ⊂ ℝ`. -/
def intLattice : Submodule ℤ ℝ := span ℤ (Set.range (Basis.singleton Unit ℝ))

instance : DiscreteTopology intLattice := by unfold intLattice; infer_instance

instance : IsZLattice ℝ intLattice := by unfold intLattice; infer_instance

lemma mem_intLattice {y : ℝ} : y ∈ intLattice ↔ ∃ n : ℤ, (n : ℝ) = y := by
  have : Set.range (Basis.singleton Unit ℝ) = {1} := by
    ext v; simp [eq_comm]
  rw [intLattice, this, mem_span_singleton]
  simp

/-- The parametrization `ℤ ≃ intLattice`. -/
def intLatticeEquiv : ℤ ≃ intLattice :=
  Equiv.ofBijective (fun n => ⟨n, mem_intLattice.2 ⟨n, rfl⟩⟩)
    ⟨fun m n h => by simpa using congrArg Subtype.val h,
     fun y => by obtain ⟨n, hn⟩ := mem_intLattice.1 y.2; exact ⟨n, Subtype.ext hn⟩⟩

/-- The rank-one theta constant `Θ_ℤ(1) = ∑_{n ∈ ℤ} e^{-π n²}`. -/
def thetaInt : ℝ := ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2)

/-- The shifted rank-one theta function `ϑ_ℤ(y) = ∑_{a ∈ ℤ} e^{-π (a - y)²}`. -/
def shiftedThetaInt (y : ℝ) : ℝ := ∑' a : ℤ, Real.exp (-π * ((a : ℝ) - y) ^ 2)

lemma shiftedThetaInt_eq (y : ℝ) :
    shiftedThetaInt y = ∑' g : intLattice, Real.exp (-π * 1 * ‖-y + g‖ ^ 2) := by
  rw [shiftedThetaInt, ← intLatticeEquiv.tsum_eq]
  refine tsum_congr fun a => ?_
  simp [intLatticeEquiv, Real.norm_eq_abs, sq_abs]
  ring_nf

lemma summable_shiftedThetaInt (y : ℝ) :
    Summable fun a : ℤ => Real.exp (-π * ((a : ℝ) - y) ^ 2) := by
  have := (intLatticeEquiv.summable_iff).2 (summable_gaussian_shift intLattice one_pos (-y))
  refine this.congr fun a => ?_
  simp [intLatticeEquiv, Real.norm_eq_abs, sq_abs]
  ring_nf

lemma thetaInt_eq : thetaInt = theta intLattice 1 := by
  rw [thetaInt, theta, ← intLatticeEquiv.tsum_eq]
  refine tsum_congr fun a => ?_
  simp [intLatticeEquiv, Real.norm_eq_abs, sq_abs]

lemma shiftedThetaInt_zero : shiftedThetaInt 0 = thetaInt := by
  simp [shiftedThetaInt, thetaInt]

lemma thetaInt_pos : 0 < thetaInt := by rw [thetaInt_eq]; exact theta_pos _ one_pos

lemma summable_thetaInt : Summable fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2) := by
  simpa using summable_shiftedThetaInt 0

lemma shiftedThetaInt_le (y : ℝ) : shiftedThetaInt y ≤ thetaInt := by
  rw [shiftedThetaInt_eq, thetaInt_eq]; exact shifted_theta_le intLattice one_pos _

lemma shiftedThetaInt_lt {y : ℝ} (hy : ∀ n : ℤ, (n : ℝ) ≠ y) : shiftedThetaInt y < thetaInt := by
  rw [shiftedThetaInt_eq, thetaInt_eq]
  refine shifted_theta_lt intLattice one_pos (fun h => ?_)
  obtain ⟨n, hn⟩ := mem_intLattice.1 h
  exact hy (-n) (by push_cast; linarith)

lemma shiftedThetaInt_int (m : ℤ) : shiftedThetaInt m = thetaInt := by
  rw [shiftedThetaInt_eq, thetaInt_eq, theta]
  have := shifted_theta_add_mem intLattice (t := 1) 0 (mem_intLattice.2 ⟨-m, rfl⟩)
  simp only [zero_add] at this
  rw [show -(m : ℝ) = ((-m : ℤ) : ℝ) by push_cast; ring, this]

lemma shiftedThetaInt_pos (y : ℝ) : 0 < shiftedThetaInt y :=
  (summable_shiftedThetaInt y).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- The theta constant `Θ_{E_t}(1) = ∑_{(a,b) ∈ ℤ²} e^{-π((a - t b)² + b²)}` of the sheared lattice. -/
def shearTheta (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-π * (((p.1 : ℝ) - t * p.2) ^ 2 + (p.2 : ℝ) ^ 2))

/-- The defect `β(t) = 2 log Θ_ℤ(1) - log Θ_{E_t}(1)`. -/
def shearDefect (t : ℝ) : ℝ := 2 * Real.log thetaInt - Real.log (shearTheta t)

lemma shearTheta_eq (t : ℝ) :
    shearTheta t = ∑' b : ℤ, Real.exp (-π * (b : ℝ) ^ 2) * shiftedThetaInt (t * b) := by
  set g : ℤ × ℤ → ℝ := fun q => Real.exp (-π * (q.2 - t * q.1) ^ 2) * Real.exp (-π * (q.1 : ℝ) ^ 2)
    with hg
  have hswap : shearTheta t = ∑' q : ℤ × ℤ, g q := by
    rw [shearTheta, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hg, ← Real.exp_add]
    ring_nf
  have hfib : ∀ b : ℤ, Summable fun a : ℤ => g (b, a) := fun b => by
    simp only [hg]
    exact (summable_shiftedThetaInt (t * b)).mul_right _
  have hg0 : 0 ≤ g := fun q => by positivity
  have hsum : Summable g := by
    refine (summable_prod_of_nonneg hg0).2 ⟨hfib, ?_⟩
    refine (summable_thetaInt.mul_right thetaInt).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => hg0 _) (fun b => ?_)
    rw [hg]
    simp only
    rw [tsum_mul_right, mul_comm]
    exact mul_le_mul_of_nonneg_left (shiftedThetaInt_le _) (Real.exp_pos _).le
  rw [hswap, hsum.tsum_prod' hfib]
  refine tsum_congr fun b => ?_
  rw [hg]
  simp only
  rw [tsum_mul_right, mul_comm, shiftedThetaInt]

lemma summable_shear_fibres (t : ℝ) :
    Summable fun b : ℤ => Real.exp (-π * (b : ℝ) ^ 2) * shiftedThetaInt (t * b) :=
  (summable_thetaInt.mul_right thetaInt).of_nonneg_of_le
    (fun _ => mul_nonneg (Real.exp_pos _).le (shiftedThetaInt_pos _).le)
    (fun _ => mul_le_mul_of_nonneg_left (shiftedThetaInt_le _) (Real.exp_pos _).le)

lemma shearTheta_le (t : ℝ) : shearTheta t ≤ thetaInt ^ 2 := by
  rw [shearTheta_eq, sq, thetaInt, ← tsum_mul_right, ← thetaInt]
  exact (summable_shear_fibres t).tsum_le_tsum
    (fun b => mul_le_mul_of_nonneg_left (shiftedThetaInt_le _) (Real.exp_pos _).le)
    (summable_thetaInt.mul_right _)

lemma shearTheta_pos (t : ℝ) : 0 < shearTheta t := by
  rw [shearTheta_eq]
  exact (summable_shear_fibres t).tsum_pos
    (fun b => mul_nonneg (Real.exp_pos _).le (shiftedThetaInt_pos _).le) 0
    (mul_pos (Real.exp_pos _) (shiftedThetaInt_pos _))

lemma shearTheta_int (m : ℤ) : shearTheta m = thetaInt ^ 2 := by
  rw [shearTheta_eq, sq, thetaInt, ← tsum_mul_right, ← thetaInt]
  refine tsum_congr fun b => ?_
  rw [show (m : ℝ) * b = ((m * b : ℤ) : ℝ) by push_cast; ring, shiftedThetaInt_int]

lemma shearTheta_lt {t : ℝ} (ht : ∀ n : ℤ, (n : ℝ) ≠ t) : shearTheta t < thetaInt ^ 2 := by
  rw [shearTheta_eq, sq, thetaInt, ← tsum_mul_right, ← thetaInt]
  refine Summable.tsum_lt_tsum (i := 1)
    (fun b => mul_le_mul_of_nonneg_left (shiftedThetaInt_le _) (Real.exp_pos _).le) ?_
    (summable_shear_fibres t) (summable_thetaInt.mul_right _)
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  simpa using shiftedThetaInt_lt ht

lemma two_log_thetaInt : 2 * Real.log thetaInt = Real.log (thetaInt ^ 2) := by
  rw [Real.log_pow]; norm_num

/-- **D.06 (explicit shear obstruction).** The defect `β(t) = 2 log Θ_ℤ(1) - log Θ_{E_t}(1)`
is nonnegative, vanishes exactly when `t ∈ ℤ`, and is strictly positive otherwise. -/
theorem shear_descent (t : ℝ) :
    0 ≤ shearDefect t ∧ (shearDefect t = 0 ↔ ∃ m : ℤ, (m : ℝ) = t) ∧
      ((∀ m : ℤ, (m : ℝ) ≠ t) → 0 < shearDefect t) := by
  have hpos : 0 < thetaInt ^ 2 := by have := thetaInt_pos; positivity
  have hlt : (∀ m : ℤ, (m : ℝ) ≠ t) → 0 < shearDefect t := fun ht => by
    rw [shearDefect, two_log_thetaInt, sub_pos]
    exact Real.log_lt_log (shearTheta_pos t) (shearTheta_lt ht)
  refine ⟨?_, ⟨fun h => ?_, ?_⟩, hlt⟩
  · rw [shearDefect, two_log_thetaInt, sub_nonneg]
    exact Real.log_le_log (shearTheta_pos t) (shearTheta_le t)
  · by_contra h'
    push_neg at h'
    exact (hlt h').ne' h
  · rintro ⟨m, rfl⟩
    rw [shearDefect, two_log_thetaInt, shearTheta_int, sub_self]

end ArithCoh
