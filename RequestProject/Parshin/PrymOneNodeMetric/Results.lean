module
public import RequestProject.Parshin.PrymOneNodeMetric.LeadingMinor
public import RequestProject.Parshin.PrymOneNodeMetric.TensorMetric
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymOneNodeMetric

/-- One-node metric conclusion. Inputs are normalized multiplication and Hodge
Gram limits, plus the identified six polynomial columns. Neither the determinant
exponent nor positivity of its leading coefficient is an input. Establishing
these limits for a geometric plumbing family remains an analytic task. -/
theorem one_node_metric_asymptotics {X : Type*} {l : Filter X} {m : ℕ}
    (A : X → Matrix (Fin 6) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (L : X → ℝ) (Z : Matrix (Fin 6) (Fin m) ℂ)
    (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hL : ∀ᶠ x in l, 0 < L x)
    (hA : Tendsto (fun x => nodeScale (L x) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef)
    (s : Fin 6 → Fin m) (a b₆ b₇ b₈ : ℂ)
    (ha : a ≠ 0) (h₆ : b₆ ≠ 0) (h₇ : b₇ ≠ 0) (h₈ : b₈ ≠ 0)
    (ha₆ : a ≠ b₆) (ha₇ : a ≠ b₇) (ha₈ : a ≠ b₈)
    (hcolumns : Z.submatrix id s = pureNodeColumn (mixedProductMatrix a 0 b₆ b₇ b₈) 4) :
    let c := (quotientCometric Z G₀).det.re
    0 < c ∧
    Tendsto (fun x => L x ^ 2 * (quotientCometric (A x) (G x)).det.re) l (𝓝 c) ∧
    Tendsto (fun x => determinantQuotientNorm (quotientCometric (A x) (G x)) / L x)
      l (𝓝 ((Real.sqrt c)⁻¹)) ∧
    Tendsto (fun x => Real.log (determinantQuotientNorm (quotientCometric (A x) (G x))) -
      Real.log (L x)) l (𝓝 (-(1/2)*Real.log c)) := by
  dsimp only
  have hinj := leading_packet_injective Z s a b₆ b₇ b₈ ha h₆ h₇ h₈ ha₆ ha₇ ha₈ hcolumns
  have hc : 0 < (quotientCometric Z G₀).det.re :=
    PrymIndependent.sourceCometricGram_det_re_pos Z G₀⁻¹ hpositive.inv hinj
  have hd := scaled_determinant_limit A G D L Z G₀ hD hstar hA hG hpositive.isUnit
  exact ⟨hc,hd,quotient_norm_limit _ L _ hc hL hd,
    quotient_log_correction_limit _ L _ hc hL hd⟩

end ArithCoh.Parshin.PrymOneNodeMetric
