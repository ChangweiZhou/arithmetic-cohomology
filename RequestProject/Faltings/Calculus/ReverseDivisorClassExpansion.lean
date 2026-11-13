import RequestProject.Faltings.Calculus.DivisorZetaCoerciveGaussian
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 8, p.422: exact fibre correction SIGN

The source writes a positive divisor as
  D = (D₀ + E) + F + C + div(f),
where F = sum_v λ_v F_v is the sum of full arithmetic fibres,
and C is the correction in the negative-definite vertical space.

On a semistable genus-g surface, the intersection rules give
  <D₀+E,F> = d λ,
  <ω,F> = (2g-2) λ,
  <F,F> = 0,
  <C,D₀+E> = <C,F> = <C,ω> = 0,
  <div(f),everything> = 0,
  <C,C> <= 0.

This file DERIVES:
  (D,D)+d(D,ω)
     = (D₀+E,D₀+E)+2gdλ+d(ω,D₀+E)+(C,C)
     <= (D₀+E,D₀+E)+2gdλ+d(ω,D₀+E).

The weaker inequality is required by the reverse §6 -> §8 composite.
In particular, an earlier draft incorrectly required an EQUALITY
without retaining the negative <C,C> term. The sign is fixed here.

The local intersection and projection rules are premises because their
geometric construction on the actual arithmetic surface is still open;
the combined expansion is NOT a premise. No new pairing is declared.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

/-- The exact vertical-correction expansion needed on p.422.
All terms are derived by bilinearity and symmetric pairing.
The principal and fibre orthogonality premises are explicit source
inputs, rather than an assumed expanded divisor-zeta inequality. -/
theorem divisor_class_expansion_with_vertical_square
    {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D)
    (A F C P omega : D) (d g lambda : ℝ)
    (hPrincipal : ∀ x : D, I.pair P x = 0)
    (hFibreSq : I.pair F F = 0)
    (hFibreBase : I.pair A F = d * lambda)
    (hFibreOmega : I.pair omega F = (2*g - 2)*lambda)
    (hCBase : I.pair C A = 0)
    (hCFibre : I.pair C F = 0)
    (hCOmega : I.pair C omega = 0) :
    I.pair (A+F+C+P) (A+F+C+P) +
        d * I.pair (A+F+C+P) omega =
      I.pair A A + 2*g*d*lambda +
        d*I.pair omega A + I.pair C C := by
  have hPrincipalRight (x : D) : I.pair x P = 0 := by
    rw [I.symm]
    exact hPrincipal x
  have hAC : I.pair A C = 0 := by
    rw [I.symm A C]
    exact hCBase
  have hFC : I.pair F C = 0 := by
    rw [I.symm F C]
    exact hCFibre
  have hFA : I.pair F A = I.pair A F := I.symm F A
  have hSquare :
      I.pair (A+F+C+P) (A+F+C+P) =
        I.pair A A + 2*I.pair A F + I.pair C C := by
    simp only [I.add_left, I.add_right, hPrincipal,
      hPrincipalRight, hFibreSq, hCBase, hCFibre, hAC, hFC, hFA,
      add_zero, zero_add]
    ring
  have hCanonical :
      I.pair (A+F+C+P) omega =
        I.pair omega A + I.pair omega F := by
    simp only [I.add_left, hPrincipal, hCOmega, add_zero]
    rw [I.symm A omega, I.symm F omega]
  rw [hSquare, hCanonical, hFibreBase, hFibreOmega]
  ring

/-- The source's useful ONE-SIDED comparison, including the correct
negative square of C. The effective divisor is a finite sum of
horizontal sections of total degree d, not a fictional pairing.
-/
theorem divisor_class_expansion_le_of_actual_components
    {D ι : Type*} [AddCommGroup D] [Fintype ι]
    (I : AdditiveIntersection D)
    (D₀ E F C P omega : D) (S : ι → D)
    (g lambda : ℝ)
    (hSectionPresentation :
      (∑ i : ι, S i) = D₀ + E + F + C + P)
    (hPrincipal : ∀ x : D, I.pair P x = 0)
    (hFibreSq : I.pair F F = 0)
    (hFibreBase :
      I.pair (D₀+E) F = (Fintype.card ι : ℝ) * lambda)
    (hFibreOmega :
      I.pair omega F = (2*g-2)*lambda)
    (hCBase : I.pair C (D₀+E) = 0)
    (hCFibre : I.pair C F = 0)
    (hCOmega : I.pair C omega = 0)
    (hVerticalNeg : I.pair C C ≤ 0) :
    I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
        (Fintype.card ι : ℝ) * I.pair (∑ i : ι, S i) omega ≤
      I.pair (D₀+E) (D₀+E) +
        2*g*(Fintype.card ι : ℝ)*lambda +
        (Fintype.card ι : ℝ)*I.pair omega (D₀+E) := by
  rw [hSectionPresentation]
  have hExact := divisor_class_expansion_with_vertical_square
    I (D₀+E) F C P omega (Fintype.card ι : ℝ) g lambda
    hPrincipal hFibreSq hFibreBase hFibreOmega
    hCBase hCFibre hCOmega
  calc
    I.pair (D₀+E+F+C+P) (D₀+E+F+C+P) +
        (Fintype.card ι : ℝ) * I.pair (D₀+E+F+C+P) omega =
      I.pair (D₀+E) (D₀+E) +
        2*g*(Fintype.card ι : ℝ)*lambda +
        (Fintype.card ι : ℝ)*I.pair omega (D₀+E) +
        I.pair C C := hExact
    _ ≤ _ := by linarith


/-- An independently usable p.422 Gaussian endpoint. It no longer
assumes the expanded class inequality: the complete vertical/principal
pairing calculation is supplied by the previous named theorem.
The Hodge sign for section differences is the exact input already
produced by RRToHodgeReverse under its theta-height hypotheses. -/
theorem divisor_zeta_gaussian_of_actual_vertical_components
    {D ι : Type*} [AddCommGroup D] [Fintype ι]
    (I : AdditiveIntersection D)
    (D₀ E F V P omega : D) (S : ι → D)
    (g lambda kappa B C₀ size : ℝ)
    (hg : 0 < g) (hd : (0 : ℝ) < (Fintype.card ι : ℝ))
    (hkappa : 0 < kappa)
    (hSectionPresentation :
      (∑ i : ι, S i) = D₀ + E + F + V + P)
    (hPrincipal : ∀ x : D, I.pair P x = 0)
    (hFibreSq : I.pair F F = 0)
    (hFibreBase :
      I.pair (D₀+E) F = (Fintype.card ι : ℝ) * lambda)
    (hFibreOmega :
      I.pair omega F = (2*g-2)*lambda)
    (hVBase : I.pair V (D₀+E) = 0)
    (hVFibre : I.pair V F = 0)
    (hVOmega : I.pair V omega = 0)
    (hVNegative : I.pair V V ≤ 0)
    (hAdjunction : ∀ i,
      I.pair (S i) (S i) + I.pair (S i) omega = 0)
    (hHodge : ∀ i j,
      I.pair (S i - S j) (S i - S j) ≤ 0)
    (hClassCoercive : kappa * size^2 ≤ -I.pair E E)
    (hClassLinear :
      2 * I.pair D₀ E +
        (Fintype.card ι : ℝ) * I.pair omega E ≤ B * size)
    (hClassConstant :
      I.pair D₀ D₀ +
        (Fintype.card ι : ℝ) * I.pair omega D₀ ≤ C₀) :
    ((kappa / 2) * size^2 -
      (B^2 / (2 * kappa) + C₀)) /
      (2 * g * (Fintype.card ι : ℝ)) ≤ lambda := by
  have hSections :
      0 ≤ I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
        (Fintype.card ι : ℝ) *
          I.pair (∑ i : ι, S i) omega :=
    effective_section_sum_quadratic_nonneg
      I S omega hAdjunction hHodge
  have hExpansion :=
    divisor_class_expansion_le_of_actual_components
      I D₀ E F V P omega S g lambda
      hSectionPresentation hPrincipal hFibreSq hFibreBase
      hFibreOmega hVBase hVFibre hVOmega hVNegative
  have hEffective :
      0 ≤ I.pair (D₀+E) (D₀+E) +
        2*g*(Fintype.card ι : ℝ)*lambda +
        (Fintype.card ι : ℝ)*I.pair omega (D₀+E) :=
    le_trans hSections hExpansion
  exact divisorClass_lambda_coercive
    I D₀ E omega g (Fintype.card ι : ℝ)
    lambda kappa B C₀ size hg hd hkappa
    hClassCoercive hClassLinear hClassConstant hEffective

end ArithCoh.Faltings.Calculus
