import RequestProject.Siegel.SiegelRational

/-! # Curve constancy for real data

`siegel_curve_real`: for every real `A` with `det A ≠ 0`, real `X`, and `Im t > 0`,
`f(A base(t) Aᵀ + X + Xᵀ) = f(A (i·1) Aᵀ + X + Xᵀ)`. Rational `(A, X)` are handled by
`siegel_curve_const`; they are dense in the open set `det A ≠ 0`, and `f` is continuous.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

theorem siegel_denseRange_ratMatrix :
    DenseRange (fun M : Matrix (Fin g) (Fin g) ℚ => M.map (Rat.cast : ℚ → ℝ)) := by
  have h := DenseRange.piMap (fun _ : Fin g => DenseRange.piMap
    (fun _ : Fin g => (Rat.denseRange_cast (𝕜 := ℝ))))
  exact h

/-- The curve point `A base(t) Aᵀ + (X + Xᵀ)`. -/
def siegelCurvePt (i : Fin g) (t : ℂ) (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  siegelCast p.1 * siegelBase i t * (siegelCast p.1)ᵀ + siegelCast (p.2 + p.2ᵀ)

theorem siegelCurvePt_continuous (i : Fin g) (t : ℂ) :
    Continuous (siegelCurvePt (g := g) i t) := by
  unfold siegelCurvePt siegelCast
  have hc : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
  have h1 : Continuous (fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ =>
      p.1.map (Complex.ofReal)) := continuous_fst.matrix_map hc
  have h2 : Continuous (fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ =>
      (p.2 + p.2ᵀ).map (Complex.ofReal)) :=
    (continuous_snd.add continuous_snd.matrix_transpose).matrix_map hc
  exact ((h1.matrix_mul continuous_const).matrix_mul h1.matrix_transpose).add h2

theorem siegelCurvePt_eq {i : Fin g} {t : ℂ} (ht : 0 < t.im)
    {p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ} (hp : p.1.det ≠ 0) :
    siegelCurvePt i t p = siegelAct (siegelConjAB p.1 p.1⁻¹ (p.2 + p.2ᵀ)) (siegelBase i t) := by
  rw [siegelAct_conjAB (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp))
    (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]) (siegelBase_mem i ht)]
  rfl

theorem siegelCurvePt_mem {i : Fin g} {t : ℂ} (ht : 0 < t.im)
    {p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ} (hp : p.1.det ≠ 0) :
    siegelCurvePt i t p ∈ siegelSpace g := by
  rw [siegelCurvePt_eq ht hp]
  exact siegelAct_mem (siegelConjAB_mem (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp))
    (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])) (siegelBase_mem i ht)


/-- **Curve constancy for real data** (density of rational conjugators). -/
theorem siegel_curve_real {N : ℕ} (hN : 0 < N) {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : SiegelHolo f) (hm : IsSiegelMultInv N f) {i j : Fin g} (hij : i ≠ j)
    {t : ℂ} (ht : 0 < t.im) {p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ}
    (hp : p.1.det ≠ 0) : f (siegelCurvePt i t p) = f (siegelCurvePt i Complex.I p) := by
  set O : Set (Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) := {p | p.1.det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (continuous_fst.matrix_det) continuous_const
  set Ψ := fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ =>
    f (siegelCurvePt i t p) - f (siegelCurvePt i Complex.I p)
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have hΨc : ContinuousOn Ψ O := by
    have h1 : ContinuousOn (fun p => f (siegelCurvePt i t p)) O :=
      hf.continuousOn.comp (siegelCurvePt_continuous i t).continuousOn
        (fun p hp => siegelCurvePt_mem ht hp)
    have h2 : ContinuousOn (fun p => f (siegelCurvePt i Complex.I p)) O :=
      hf.continuousOn.comp (siegelCurvePt_continuous i Complex.I).continuousOn
        (fun p hp => siegelCurvePt_mem hI hp)
    exact h1.sub h2
  set S := Set.range (fun q : Matrix (Fin g) (Fin g) ℚ × Matrix (Fin g) (Fin g) ℚ =>
    (q.1.map (Rat.cast : ℚ → ℝ), q.2.map (Rat.cast : ℚ → ℝ)))
  have hS : Dense S := (siegel_denseRange_ratMatrix.prodMap siegel_denseRange_ratMatrix)
  have hzero : ∀ p ∈ O ∩ S, Ψ p = 0 := by
    rintro _ ⟨hpO, ⟨⟨Aq, Xq⟩, rfl⟩⟩
    have hdet : Aq.det ≠ 0 := by
      intro h0; apply hpO
      have := RingHom.map_det (Rat.castHom ℝ) Aq
      change ((Aq.det : ℚ) : ℝ) = (Aq.map (Rat.cast : ℚ → ℝ)).det at this
      simp only; rw [← this, h0, Rat.cast_zero]
    have hinv : (Aq.map (Rat.cast : ℚ → ℝ))⁻¹ = (Aq⁻¹).map (Rat.cast : ℚ → ℝ) := by
      apply Matrix.inv_eq_right_inv
      have := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.mul_nonsing_inv Aq (isUnit_iff_ne_zero.mpr hdet))
      rw [map_mul, map_one] at this; exact this
    have hB : (Xq.map (Rat.cast : ℚ → ℝ)) + (Xq.map (Rat.cast : ℚ → ℝ))ᵀ =
        (Xq + Xqᵀ).map (Rat.cast : ℚ → ℝ) := by ext; simp
    have hPrat := siegelConjAB_rat Aq (Aq⁻¹) (Xq + Xqᵀ)
    have hdet' : (Aq.map (Rat.cast : ℚ → ℝ)).det ≠ 0 := hpO
    have hPs := siegelConjAB_mem (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'))
      (B := (Xq.map (Rat.cast : ℚ → ℝ)) + (Xq.map (Rat.cast : ℚ → ℝ))ᵀ)
      (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
    rw [hinv, hB, hPrat] at hPs
    obtain ⟨D, hD⟩ := siegelDenom_of_rat hPs
    obtain ⟨c, hc⟩ := siegel_curve_const hN hf hm hij hPs hD
    simp only [Ψ]
    rw [siegelCurvePt_eq ht hpO, siegelCurvePt_eq hI hpO]
    simp only
    rw [hinv, hB, hPrat, hc t ht, hc _ hI, sub_self]
  have hcl : p ∈ closure (O ∩ S) := hS.open_subset_closure_inter hO hp
  have := ((hΨc p hp).mono Set.inter_subset_left).mem_closure_image hcl
  have hsub : Ψ '' (O ∩ S) ⊆ {0} := by
    rintro _ ⟨q, hq, rfl⟩; exact hzero q hq
  have h0 : Ψ p = 0 := by
    have := closure_mono hsub this
    rwa [closure_singleton] at this
  exact sub_eq_zero.mp h0

end ArithCoh.Siegel
