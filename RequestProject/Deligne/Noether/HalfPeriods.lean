import RequestProject.Deligne.Noether.ThetaRefinementF2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-! # Faltings 1984, §6 (N07, ppav side): half periods of `ℂ^g/Λ_Ω` and `F2Char g`

For `Ω` with `Im Ω` positive definite, `Λ_Ω = ℤ^g + Ωℤ^g` has rank `2g`
(`realC_add_mulVec_eq_zero`), and the half periods modulo `Λ_Ω` are in bijection with the
characteristics: each `z` with `2z ∈ Λ_Ω` is congruent to `½(b + Ωa)` for exactly one
`[a;b] ∈ F2Char g` (`halfPeriod_existsUnique`), additively (`halfPeriod_add`). So
`J[2] ≅ 𝔽₂^{2g}` and the half-period translates `Θ + ½(b + Ωa)` (the zero divisors of `θ[a;b]`)
are `2^{2g}` in number: the fibre of `Q → A_g` once "symmetric ⇔ half-period translate" is known.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace ArithCoh.Deligne.Noether

variable {g : ℕ}

/-- Real vectors as complex vectors. -/
def realC (r : Fin g → ℝ) : Fin g → ℂ := fun i => (r i : ℂ)

/-- `z ∈ Λ_Ω = ℤ^g + Ωℤ^g`. -/
def InPeriodLattice (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Prop :=
  ∃ m n : Fin g → ℤ, z = realC (fun i => (m i : ℝ)) + Ω *ᵥ realC (fun i => (n i : ℝ))

/-- The half period `½(b + Ωa)` of the characteristic `[a;b]` (lifts `0, 1`). -/
noncomputable def halfPeriod (Ω : Matrix (Fin g) (Fin g) ℂ) (c : F2Char g) : Fin g → ℂ :=
  (1 / 2 : ℂ) • (realC (fun i => ((c.2 i).val : ℝ)) + Ω *ᵥ realC (fun i => ((c.1 i).val : ℝ)))

theorem im_realC_add_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (r s : Fin g → ℝ) (i : Fin g) :
    ((realC r + Ω *ᵥ realC s) i).im = ((Ω.map Complex.im) *ᵥ s) i := by
  simp [realC, mulVec, dotProduct, Complex.im_sum, Matrix.map_apply]

theorem re_realC_add_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (r s : Fin g → ℝ) (i : Fin g) :
    ((realC r + Ω *ᵥ realC s) i).re = r i + ((Ω.map Complex.re) *ᵥ s) i := by
  simp [realC, mulVec, dotProduct, Complex.re_sum, Matrix.map_apply]

/-- **The period lattice has rank `2g`.** For `Im Ω` positive definite,
`r + Ω s = 0` with `r, s` real forces `r = s = 0`. -/
theorem realC_add_mulVec_eq_zero {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {r s : Fin g → ℝ} (h : realC r + Ω *ᵥ realC s = 0) : r = 0 ∧ s = 0 := by
  classical
  have hs : s = 0 := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hΩ.isUnit
    apply hinj
    funext i
    have := congrArg (fun z => (z i).im) h
    simp only [im_realC_add_mulVec, Pi.zero_apply, Complex.zero_im] at this
    simpa using this
  refine ⟨?_, hs⟩
  funext i
  have := congrArg (fun z => (z i).re) h
  simp only [re_realC_add_mulVec, hs, mulVec_zero, Pi.zero_apply, Complex.zero_re, add_zero] at this
  simpa using this

theorem realC_add (r s : Fin g → ℝ) : realC (r + s) = realC r + realC s := by
  funext i; simp [realC]

theorem realC_sub (r s : Fin g → ℝ) : realC (r - s) = realC r - realC s := by
  funext i; simp [realC]

theorem realC_two_smul (r : Fin g → ℝ) : realC ((2 : ℝ) • r) = (2 : ℂ) • realC r := by
  funext i; simp [realC]

/-- `½(b + Ωa)` is a half period: `2·½(b + Ωa) ∈ Λ_Ω`. -/
theorem halfPeriod_two_smul (Ω : Matrix (Fin g) (Fin g) ℂ) (c : F2Char g) :
    InPeriodLattice Ω ((2 : ℂ) • halfPeriod Ω c) :=
  ⟨fun i => ((c.2 i).val : ℤ), fun i => ((c.1 i).val : ℤ), by
    simp only [halfPeriod, smul_smul]; norm_num⟩

theorem val_eq_of_sub_eq_two_mul {s t : ZMod 2} {m : ℤ}
    (h : ((s.val : ℕ) : ℝ) - ((t.val : ℕ) : ℝ) = 2 * (m : ℝ)) : s = t := by
  have h' : ((s.val : ℤ) - (t.val : ℤ)) = 2 * m := by exact_mod_cast h
  have hs := ZMod.val_lt s
  have ht := ZMod.val_lt t
  have : s.val = t.val := by omega
  exact ZMod.val_injective 2 this

/-- **Distinct characteristics give distinct half-period classes.** -/
theorem halfPeriod_injective {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {c c' : F2Char g} (h : InPeriodLattice Ω (halfPeriod Ω c - halfPeriod Ω c')) : c = c' := by
  obtain ⟨m, n, hmn⟩ := h
  set B : Fin g → ℝ := fun i => ((c.2 i).val : ℝ)
  set B' : Fin g → ℝ := fun i => ((c'.2 i).val : ℝ)
  set A : Fin g → ℝ := fun i => ((c.1 i).val : ℝ)
  set A' : Fin g → ℝ := fun i => ((c'.1 i).val : ℝ)
  set M : Fin g → ℝ := fun i => (m i : ℝ)
  set N : Fin g → ℝ := fun i => (n i : ℝ)
  have key : realC (B - B' - (2 : ℝ) • M) + Ω *ᵥ realC (A - A' - (2 : ℝ) • N) = 0 := by
    have e : (2 : ℂ) • (halfPeriod Ω c - halfPeriod Ω c') = (2 : ℂ) • (realC M + Ω *ᵥ realC N) := by
      rw [hmn]
    simp only [halfPeriod, smul_sub, smul_smul] at e
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at e
    rw [realC_sub, realC_sub, realC_sub, realC_sub, realC_two_smul, realC_two_smul, mulVec_sub,
      mulVec_sub, mulVec_smul]
    have e2 := sub_eq_zero.mpr e
    rw [← e2]
    module
  obtain ⟨h1, h2⟩ := realC_add_mulVec_eq_zero hΩ key
  ext i
  · have := congrFun h2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A, A', N] at this
    exact val_eq_of_sub_eq_two_mul (m := n i) (by linarith)
  · have := congrFun h1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B, B', M] at this
    exact val_eq_of_sub_eq_two_mul (m := m i) (by linarith)

theorem int_eq_two_mul_div_add_val (m : ℤ) :
    (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + (((m : ZMod 2).val : ℕ) : ℝ) := by
  have h1 : ((m : ZMod 2).val : ℤ) = m % 2 := ZMod.val_intCast m
  have h2 : 2 * (m / 2) + m % 2 = m := Int.mul_ediv_add_emod m 2
  have : m = 2 * (m / 2) + (((m : ZMod 2).val : ℕ) : ℤ) := by rw [h1]; exact h2.symm
  exact_mod_cast this

/-- **Every half period is congruent to some `½(b + Ωa)`.** -/
theorem halfPeriod_exists (Ω : Matrix (Fin g) (Fin g) ℂ) {z : Fin g → ℂ}
    (h : InPeriodLattice Ω ((2 : ℂ) • z)) : ∃ c : F2Char g, InPeriodLattice Ω (z - halfPeriod Ω c) := by
  obtain ⟨m, n, hmn⟩ := h
  refine ⟨(fun i => (n i : ZMod 2), fun i => (m i : ZMod 2)), fun i => m i / 2, fun i => n i / 2, ?_⟩
  have hM : (fun i => (m i : ℝ)) = (2 : ℝ) • (fun i => ((m i / 2 : ℤ) : ℝ)) +
      (fun i => (((m i : ZMod 2).val : ℕ) : ℝ)) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact int_eq_two_mul_div_add_val _
  have hN : (fun i => (n i : ℝ)) = (2 : ℝ) • (fun i => ((n i / 2 : ℤ) : ℝ)) +
      (fun i => (((n i : ZMod 2).val : ℕ) : ℝ)) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact int_eq_two_mul_div_add_val _
  have hz : z = (1 / 2 : ℂ) • ((2 : ℂ) • z) := by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  rw [hz, hmn, hM, hN, realC_add, realC_add, realC_two_smul, realC_two_smul, mulVec_add,
    mulVec_smul, halfPeriod]
  module

/-- **N07-pt (ppav side, half periods).** For `Ω` in the Siegel half space, every half period
`z` (`2z ∈ Λ_Ω`) is congruent mod `Λ_Ω` to `½(b + Ωa)` for exactly one `[a;b] ∈ F2Char g`:
`J[2] = ½Λ_Ω/Λ_Ω ≅ 𝔽₂^{2g}`, the translations `Θ ↦ Θ + ½(b + Ωa)` giving `2^{2g}` classes. -/
theorem halfPeriod_existsUnique {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {z : Fin g → ℂ} (h : InPeriodLattice Ω ((2 : ℂ) • z)) :
    ∃! c : F2Char g, InPeriodLattice Ω (z - halfPeriod Ω c) := by
  obtain ⟨c, hc⟩ := halfPeriod_exists Ω h
  refine ⟨c, hc, fun c' hc' => ?_⟩
  obtain ⟨m, n, hmn⟩ := hc
  obtain ⟨m', n', hmn'⟩ := hc'
  refine halfPeriod_injective hΩ ⟨m - m', n - n', ?_⟩
  have : halfPeriod Ω c' - halfPeriod Ω c = (z - halfPeriod Ω c) - (z - halfPeriod Ω c') := by abel
  rw [this, hmn, hmn']
  have e1 : (fun i => ((m - m') i : ℝ)) = (fun i => (m i : ℝ)) - (fun i => (m' i : ℝ)) := by
    funext i; simp
  have e2 : (fun i => ((n - n') i : ℝ)) = (fun i => (n i : ℝ)) - (fun i => (n' i : ℝ)) := by
    funext i; simp
  rw [e1, e2, realC_sub, realC_sub, mulVec_sub]
  abel

theorem val_add_eq (s t : ZMod 2) :
    (((s + t).val : ℕ) : ℝ) = ((s.val : ℕ) : ℝ) + ((t.val : ℕ) : ℝ) -
      2 * ((((s.val + t.val) / 2 : ℕ) : ℤ) : ℝ) := by
  have h1 : (s + t).val = (s.val + t.val) % 2 := ZMod.val_add s t
  have h2 := Nat.div_add_mod (s.val + t.val) 2
  have : ((s + t).val : ℤ) = (s.val : ℤ) + (t.val : ℤ) - 2 * (((s.val + t.val) / 2 : ℕ) : ℤ) := by
    rw [h1]; omega
  exact_mod_cast this

/-- **The group law.** `½Λ/Λ ≅ F2Char g` is additive: the classes of
`halfPeriod c + halfPeriod c'` and `halfPeriod (c + c')` agree. -/
theorem halfPeriod_add (Ω : Matrix (Fin g) (Fin g) ℂ) (c c' : F2Char g) :
    InPeriodLattice Ω (halfPeriod Ω c + halfPeriod Ω c' - halfPeriod Ω (c + c')) := by
  refine ⟨fun i => (((c.2 i).val + (c'.2 i).val) / 2 : ℕ),
    fun i => (((c.1 i).val + (c'.1 i).val) / 2 : ℕ), ?_⟩
  have hB : (fun i => (((c + c').2 i).val : ℝ)) = (fun i => ((c.2 i).val : ℝ)) +
      (fun i => ((c'.2 i).val : ℝ)) - (2 : ℝ) • (fun i => (((((c.2 i).val + (c'.2 i).val) / 2 : ℕ) : ℤ) : ℝ)) := by
    funext i; simp only [Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact val_add_eq _ _
  have hA : (fun i => (((c + c').1 i).val : ℝ)) = (fun i => ((c.1 i).val : ℝ)) +
      (fun i => ((c'.1 i).val : ℝ)) - (2 : ℝ) • (fun i => (((((c.1 i).val + (c'.1 i).val) / 2 : ℕ) : ℤ) : ℝ)) := by
    funext i; simp only [Prod.fst_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact val_add_eq _ _
  simp only [halfPeriod]
  rw [hA, hB, realC_sub, realC_sub, realC_add, realC_add, realC_two_smul, realC_two_smul,
    mulVec_sub, mulVec_add, mulVec_smul]
  module

end ArithCoh.Deligne.Noether
