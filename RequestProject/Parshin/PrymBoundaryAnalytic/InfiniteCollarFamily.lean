import RequestProject.Parshin.PrymBoundaryAnalytic.InfiniteCollar

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal NNReal
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

theorem pairedCoefficients_family_tendsto {X : Type*} {l : Filter X}
    (f F : X → ℕ → ℂ) (f₀ F₀ : ℕ → ℂ)
    (hf : ∀ n, Tendsto (fun x => f x n) l (𝓝 (f₀ n)))
    (hF : ∀ n, Tendsto (fun x => F x n) l (𝓝 (F₀ n))) (n : ℕ) :
    Tendsto (fun x => pairedCoefficients (f x) (F x) n) l
      (𝓝 (pairedCoefficients f₀ F₀ n)) := by
  simpa only [pairedCoefficients,Complex.star_def] using (hf n).mul (hF n).star

/-- Varying analytic coefficients are allowed. A single fixed summable energy
majorant controls both collar ends. The conclusion concerns the actual nested
Gram integral; no whole-matrix remainder limit is an assumption.

The residues may vary arbitrarily because their actual computed term is
subtracted exactly at each parameter. -/
theorem infiniteCollarGram_regular_family_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (c d : X → ℂ) (f g F G : X → ℕ → ℂ)
    (f₀ g₀ F₀ G₀ : ℕ → ℂ) (bound : ℕ → ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf_sum : ∀ x, Summable (fun n => ‖f x n‖))
    (hg_sum : ∀ x, Summable (fun n => ‖g x n‖))
    (hF_sum : ∀ x, Summable (fun n => ‖F x n‖))
    (hG_sum : ∀ x, Summable (fun n => ‖G x n‖))
    (hf : ∀ n, Tendsto (fun x => f x n) l (𝓝 (f₀ n)))
    (hg : ∀ n, Tendsto (fun x => g x n) l (𝓝 (g₀ n)))
    (hF : ∀ n, Tendsto (fun x => F x n) l (𝓝 (F₀ n)))
    (hG : ∀ n, Tendsto (fun x => G x n) l (𝓝 (G₀ n)))
    (hbound : ∀ᶠ x in l, ∀ n,
      ‖pairedCoefficients (f x) (F x) n‖ + ‖pairedCoefficients (g x) (G x) n‖ ≤ bound n)
    (hsum : Summable (fun n => bound n / (n+1))) :
    Tendsto (fun x => infiniteCollarGram (c x) (d x) (f x) (g x) (F x) (G x)
      (-Real.log (ρ x)) - (2*Real.pi : ℂ) * (-Real.log (ρ x) : ℝ) * (c x * star (d x))) l
      (𝓝 ((Real.pi : ℂ) *
        ((∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients f₀ F₀ n) +
         (∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients g₀ G₀ n)))) := by
  have hclosed : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1 :=
    hrange.mono (fun x hx => ⟨hx.1.le,hx.2⟩)
  have hbpos : ∀ᶠ x in l, ∀ n, ‖pairedCoefficients (f x) (F x) n‖ ≤ bound n := by
    filter_upwards [hbound] with x hx n
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hx n)
  have hbneg : ∀ᶠ x in l, ∀ n, ‖pairedCoefficients (g x) (G x) n‖ ≤ bound n := by
    filter_upwards [hbound] with x hx n
    have hh := hx n
    linarith [norm_nonneg (pairedCoefficients (f x) (F x) n)]
  have hp := regularEnergy_family_tendsto ρ
    (fun x => pairedCoefficients (f x) (F x)) (pairedCoefficients f₀ F₀) bound
    hρ hclosed (pairedCoefficients_family_tendsto f F f₀ F₀ hf hF) hbpos hsum
  have hn := regularEnergy_family_tendsto ρ
    (fun x => pairedCoefficients (g x) (G x)) (pairedCoefficients g₀ G₀) bound
    hρ hclosed (pairedCoefficients_family_tendsto g G g₀ G₀ hg hG) hbneg hsum
  have hlim := (tendsto_const_nhds (x := (Real.pi : ℂ))).mul (hp.add hn)
  have he : (fun x => infiniteCollarGram (c x) (d x) (f x) (g x) (F x) (G x)
      (-Real.log (ρ x)) - (2*Real.pi : ℂ) * (-Real.log (ρ x) : ℝ) * (c x * star (d x))) =ᶠ[l]
      (fun x => (Real.pi : ℂ) *
        (regularEnergy (ρ x) (pairedCoefficients (f x) (F x)) +
         regularEnergy (ρ x) (pairedCoefficients (g x) (G x)))) := by
    filter_upwards [hrange] with x hx
    rw [infiniteCollarGram_exact (c x) (d x) (f x) (g x) (F x) (G x)
      (ρ x) hx.1 hx.2 (hf_sum x) (hg_sum x) (hF_sum x) (hG_sum x),add_sub_cancel_left]
  exact hlim.congr' he.symm

/-- Entrywise coefficient limits and summable paired majorants imply the
regular-remainder limit of the matrix of actual collar integrals. Residues
need not be constant or convergent for this renormalized conclusion. -/
theorem infiniteCollarRegularMatrix_family_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (c : X → Fin d → ℂ) (f g : X → Fin d → ℕ → ℂ)
    (f₀ g₀ : Fin d → ℕ → ℂ) (bound : Fin d → Fin d → ℕ → ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf_sum : ∀ x i, Summable (fun n => ‖f x i n‖))
    (hg_sum : ∀ x i, Summable (fun n => ‖g x i n‖))
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n)))
    (hbound : ∀ᶠ x in l, ∀ i j n,
      ‖pairedCoefficients (f x i) (f x j) n‖ +
        ‖pairedCoefficients (g x i) (g x j) n‖ ≤ bound i j n)
    (hsum : ∀ i j, Summable (fun n => bound i j n / (n+1))) :
    Tendsto (fun x => infiniteCollarRegularMatrix (ρ x) (c x) (f x) (g x)) l
      (𝓝 (collarRegularLimit f₀ g₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact infiniteCollarGram_regular_family_tendsto ρ (fun x => c x i) (fun x => c x j)
    (fun x => f x i) (fun x => g x i) (fun x => f x j) (fun x => g x j)
    (f₀ i) (g₀ i) (f₀ j) (g₀ j) (bound i j) hρ hrange
    (fun x => hf_sum x i) (fun x => hg_sum x i) (fun x => hf_sum x j) (fun x => hg_sum x j)
    (hf i) (hg i) (hf j) (hg j) (hbound.mono (fun x hx => hx i j)) (hsum i j)

/-- The corresponding result for the actual squared-norm integral. -/
theorem infiniteCollarEnergy_regular_family_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (c : X → ℂ) (f g : X → ℕ → ℂ) (f₀ g₀ : ℕ → ℂ) (bound : ℕ → ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf_sum : ∀ x, Summable (fun n => ‖f x n‖))
    (hg_sum : ∀ x, Summable (fun n => ‖g x n‖))
    (hf : ∀ n, Tendsto (fun x => f x n) l (𝓝 (f₀ n)))
    (hg : ∀ n, Tendsto (fun x => g x n) l (𝓝 (g₀ n)))
    (hbound : ∀ᶠ x in l, ∀ n,
      ‖pairedCoefficients (f x) (f x) n‖ + ‖pairedCoefficients (g x) (g x) n‖ ≤ bound n)
    (hsum : Summable (fun n => bound n / (n+1))) :
    Tendsto (fun x => infiniteCollarEnergy (c x) (f x) (g x) (-Real.log (ρ x)) -
      2*Real.pi*(-Real.log (ρ x))*Complex.normSq (c x)) l
      (𝓝 (Real.pi *
        ((∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients f₀ f₀ n) +
         (∑' n : ℕ, (1/(n+1) : ℝ) * pairedCoefficients g₀ g₀ n)).re)) := by
  have hgram := infiniteCollarGram_regular_family_tendsto ρ c c f g f g f₀ g₀ f₀ g₀ bound
    hρ hrange hf_sum hg_sum hf_sum hg_sum hf hg hf hg hbound hsum
  have hre := (Complex.continuous_re.tendsto _).comp hgram
  simpa only [Function.comp_def,←infiniteCollarEnergy_eq_gram,Complex.ofReal_re,
    Complex.sub_re,Complex.star_def,Complex.mul_conj,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero] using hre

end ArithCoh.Parshin.PrymBoundaryAnalytic
