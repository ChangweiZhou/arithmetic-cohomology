module

public import RequestProject.Archimedean.WentworthReversePeriodInverse424

set_option autoImplicit false

/-!
# W08 Lemma 4.9: quantitative collar uniformity from (4.10), (4.11)

For the original plumbing relation z_plus*z_minus=t, the retained annulus
has |t|^(1/2) <= |z| <= 1, hence |t| <= |z|^2.

The correct expansions are
  W_plus  = (t/z)*h + f(t,z+t/z) + (t^2/z^2)*g(t,z+t/z),
  W_minus = -(t/z)*h - (t/z^2)*f(t,z+t/z) - t*g(t,z+t/z).

The minus-side f term has norm bounded by O(1) on the shrinking
inner boundary, not O(|t|); this suffices for domination but is NOT
uniform convergence of W_minus to zero there.

Analyticity of f,g,h and their common bound on a compact polydisk is
a distinct leaf, not assumed to follow from pointwise convergence.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

/-- Elementary but essential collar bounds for the actual complex
plumbing parameter t and local coordinate z, with z != 0. -/
theorem plumbing_collar_ratio_bounds (t z : ℂ)
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ ≤ 1)
    (htz : ‖t‖ ≤ ‖z‖ ^ 2) :
    ‖t / z‖ ≤ 1 ∧ ‖t / z ^ 2‖ ≤ 1 ∧
      ‖t ^ 2 / z ^ 2‖ ≤ 1 ∧ ‖t‖ ≤ 1 := by
  have hzr2 : 0 < ‖z‖ ^ 2 := pow_pos hz 2
  have hzrSqLe : ‖z‖ ^ 2 ≤ ‖z‖ := by
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz1)]
  have htOne : ‖t‖ ≤ 1 := by
    nlinarith
  have htSq : ‖t‖ ^ 2 ≤ ‖t‖ := by
    nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr htOne)]
  refine ⟨?_, ?_, ?_, htOne⟩
  · rw [norm_div]
    rw [div_le_iff₀ hz, one_mul]
    exact htz.trans hzrSqLe
  · rw [norm_div, norm_pow]
    rw [div_le_iff₀ hzr2, one_mul]
    exact htz
  · rw [norm_div, norm_pow, norm_pow]
    rw [div_le_iff₀ hzr2, one_mul]
    exact htSq.trans htz

/-- Uniform finite-coefficient norm estimate (independent of the
plumbing parameter), with the exact three summands of Lemma 4.9. -/
theorem three_holomorphic_terms_bounded
    (a b c h f g : ℂ) (H F G : ℝ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hh : ‖h‖ ≤ H) (hf : ‖f‖ ≤ F) (hg : ‖g‖ ≤ G) :
    ‖a * h + b * f + c * g‖ ≤ H + F + G := by
  have hh' : ‖a * h‖ ≤ H := by
    calc
      ‖a * h‖ = ‖a‖ * ‖h‖ := norm_mul a h
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ ≤ H := hh
  have hf' : ‖b * f‖ ≤ F := by
    calc
      ‖b * f‖ = ‖b‖ * ‖f‖ := norm_mul b f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg f)
      _ = ‖f‖ := one_mul _
      _ ≤ F := hf
  have hg' : ‖c * g‖ ≤ G := by
    calc
      ‖c * g‖ = ‖c‖ * ‖g‖ := norm_mul c g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg g)
      _ = ‖g‖ := one_mul _
      _ ≤ G := hg
  calc
    ‖a * h + b * f + c * g‖ ≤
        (‖a * h‖ + ‖b * f‖) + ‖c * g‖ := by
      calc
        _ ≤ ‖a * h + b * f‖ + ‖c * g‖ := norm_add_le _ _
        _ ≤ (‖a * h‖ + ‖b * f‖) + ‖c * g‖ :=
          by gcongr; exact norm_add_le _ _
    _ ≤ (H + F) + G := add_le_add (add_le_add hh' hf') hg'

def wentworthCollarPlus (t z h f g : ℂ) : ℂ :=
  (t / z) * h + 1 * f + (t ^ 2 / z ^ 2) * g

def wentworthCollarMinus (t z h f g : ℂ) : ℂ :=
  (-(t / z)) * h + (-(t / z ^ 2)) * f + (-t) * g

/-- The plus-side analytic germ of equation (4.10) is O(1) right
down to |z|=sqrt|t|, uniformly in t and in the collar point. -/
theorem collar49_plus_bound (t z h f g : ℂ) (H F G : ℝ)
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ ≤ 1)
    (htz : ‖t‖ ≤ ‖z‖ ^ 2)
    (hh : ‖h‖ ≤ H) (hf : ‖f‖ ≤ F) (hg : ‖g‖ ≤ G) :
    ‖wentworthCollarPlus t z h f g‖ ≤ H + F + G := by
  obtain ⟨htz1, _, htzsq, _⟩ :=
    plumbing_collar_ratio_bounds t z hz hz1 htz
  unfold wentworthCollarPlus
  exact three_holomorphic_terms_bounded (t / z) 1 (t ^ 2 / z ^ 2)
    h f g H F G htz1 (by simp) htzsq hh hf hg

/-- The opposite-side germ of equation (4.11) is ALSO O(1).
The factor t/z^2 can be as large as 1 at the inner boundary, so
this theorem correctly asserts boundedness, not uniform o(1). -/
theorem collar49_minus_bound (t z h f g : ℂ) (H F G : ℝ)
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ ≤ 1)
    (htz : ‖t‖ ≤ ‖z‖ ^ 2)
    (hh : ‖h‖ ≤ H) (hf : ‖f‖ ≤ F) (hg : ‖g‖ ≤ G) :
    ‖wentworthCollarMinus t z h f g‖ ≤ H + F + G := by
  obtain ⟨htz1, htz2, _, htone⟩ :=
    plumbing_collar_ratio_bounds t z hz hz1 htz
  unfold wentworthCollarMinus
  exact three_holomorphic_terms_bounded (-(t / z)) (-(t / z ^ 2)) (-t)
    h f g H F G (by simpa using htz1) (by simpa using htz2)
    (by simpa using htone) hh hf hg


/-- On the retained plumbing collar, the analytic argument
z+t/z stays in a FIXED compact disk if the source coordinate z does.
This allows a uniform bound on holomorphic germs f(t,z+t/z), g(t,z+t/z)
from their analyticity on a single compact polydisk. -/
theorem collar49_analytic_argument_compact
    (t z : ℂ) (R : ℝ) (hz : 0 < ‖z‖)
    (hR : ‖z‖ ≤ R) (htz : ‖t‖ ≤ ‖z‖ ^ 2) :
    ‖t‖ ≤ R ^ 2 ∧ ‖z + t / z‖ ≤ 2 * R := by
  have hRatio : ‖t / z‖ ≤ ‖z‖ := by
    rw [norm_div]
    exact (div_le_iff₀ hz).mpr (by simpa only [pow_two] using htz)
  have hT : ‖t‖ ≤ R ^ 2 :=
    htz.trans (pow_le_pow_left₀ (norm_nonneg z) hR 2)
  refine ⟨hT, ?_⟩
  calc
    ‖z + t / z‖ ≤ ‖z‖ + ‖t / z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ‖z‖ := by gcongr
    _ ≤ 2 * R := by linarith

end ArithCoh.Archimedean.WentworthReverse
end
