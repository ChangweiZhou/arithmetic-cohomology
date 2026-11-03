import RequestProject.Siegel.SiegelPeriodic
import RequestProject.Siegel.KoecherTwoVar

/-! # Koecher's principle along the base curve (`g ≥ 2`)

`koecherHyp_of_multInv`: the genus-2 slice `(z, w) ↦ f(koecherZ i j z w)` of a holomorphic,
`Γ_g(N)`-multiplier-invariant `f` satisfies `KoecherHyp` with period `2N³`.
`koecher_base`: hence `τ ↦ f(base τ)` is holomorphic, periodic, and bounded on `Im τ ≥ 1`
(the analytic content of "the boundary has codimension `g ≥ 2`", row N05).
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- `koecherZ` in the coordinates `Fin g → Fin g → ℂ`. -/
def koecherZP (i j : Fin g) (z w : ℂ) : Fin g → Fin g → ℂ := koecherZ i j z w

theorem koecherZ_differentiable_z (i j : Fin g) (w : ℂ) (z : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => koecherZP i j z w) z := by
  rw [differentiableAt_pi]; intro a
  rw [differentiableAt_pi]; intro b
  simp only [koecherZP, koecherZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem koecherZ_differentiable_w (i j : Fin g) (z : ℂ) (w : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => koecherZP i j z w) w := by
  rw [differentiableAt_pi]; intro a
  rw [differentiableAt_pi]; intro b
  simp only [koecherZP, koecherZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem koecherZ_continuous (i j : Fin g) :
    Continuous (fun q : ℂ × ℂ => koecherZP i j q.1 q.2) := by
  apply continuous_pi; intro a
  apply continuous_pi; intro b
  simp only [koecherZP, koecherZ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- **The genus-2 slice of a multiplier-invariant holomorphic function satisfies the
Koecher hypotheses** (period `2N³`). -/
theorem koecherHyp_of_multInv {N : ℕ} (hN : 0 < N) {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : SiegelHolo f) (hm : IsSiegelMultInv N f) {i j : Fin g} (hij : i ≠ j) :
    KoecherHyp (fun z w => f (koecherZ i j z w)) (2 * N ^ 2 * N) := by
  have hmem : ∀ z w : ℂ, KoecherDom z w → koecherZ i j z w ∈ siegelSpace g :=
    fun z w h => koecherZ_mem hij h
  have hopen_z : ∀ w : ℂ, IsOpen {z : ℂ | KoecherDom z w} := fun w =>
    isOpen_lt continuous_const Complex.continuous_im
  have hopen_w : ∀ z : ℂ, IsOpen {w : ℂ | KoecherDom z w} := fun z =>
    isOpen_lt (by fun_prop) continuous_const
  have hper := hm.periodic hij
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.continuousOn.comp (koecherZ_continuous i j).continuousOn
      (fun q hq => hmem q.1 q.2 hq)
  · intro z w hzw
    have := (hf _ (hmem z w hzw)).comp z (koecherZ_differentiable_z i j w z).differentiableWithinAt
      (s := {z' | KoecherDom z' w}) (fun z' hz' => hmem z' w hz')
    exact this.differentiableAt ((hopen_z w).mem_nhds hzw)
  · intro z w hzw
    have := (hf _ (hmem z w hzw)).comp w (koecherZ_differentiable_w i j z w).differentiableWithinAt
      (s := {w' | KoecherDom z w'}) (fun w' hw' => hmem z w' hw')
    exact this.differentiableAt ((hopen_w z).mem_nhds hzw)
  · intro z w hzw
    rw [← koecherZ_add_z]; exact (hper _ (hmem z w hzw)).1
  · intro z w hzw
    rw [← koecherZ_add_w]; exact (hper _ (hmem z w hzw)).2
  · intro n
    obtain ⟨c, hc, hcf⟩ := hm _ (siegelUnipZ_mem_gamma hij (m := ((n * (2 * N ^ 2 * N) : ℕ) : ℤ))
      ⟨n * 2 * N ^ 2, by push_cast; ring⟩)
    refine ⟨c, hc, fun z w hzw => ?_⟩
    have := hcf _ (hmem z w hzw)
    rw [siegelAct_unipZ hij] at this
    convert this using 3


/-- **Koecher along the base curve**: for a holomorphic `Γ_g(N)`-multiplier-invariant `f`
(`g ≥ 2`), `τ ↦ f(base τ)` is holomorphic, `2N³`-periodic and bounded on `Im τ ≥ 1`. -/
theorem koecher_base {N : ℕ} (hN : 0 < N) {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : SiegelHolo f) (hm : IsSiegelMultInv N f) {i j : Fin g} (hij : i ≠ j) :
    DifferentiableOn ℂ (fun τ => f (siegelBase i τ)) {τ | 0 < τ.im} ∧
    (∀ τ : ℂ, 0 < τ.im → f (siegelBase i (τ + ((2 * N ^ 2 * N : ℕ) : ℂ))) = f (siegelBase i τ)) ∧
    ∃ A B : ℝ, ∀ τ : ℂ, A ≤ τ.im → ‖f (siegelBase i τ)‖ ≤ B := by
  have hK := koecherHyp_of_multInv hN hf hm hij
  have hd : ∀ τ : ℂ, 0 < τ.im → KoecherDom τ 0 := fun τ h => by simpa [KoecherDom] using h
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, ?_⟩
  · have := (hK.diff_z τ 0 (hd τ hτ)).differentiableWithinAt (s := {τ | 0 < τ.im})
    simpa only [koecherZ_zero] using this
  · have := hK.per_z τ 0 (hd τ hτ)
    simpa only [koecherZ_zero] using this
  · obtain ⟨B, hB⟩ := hK.bdd
    exact ⟨1, B, fun τ hτ => by simpa only [koecherZ_zero] using hB τ hτ⟩

end ArithCoh.Siegel
