module

public import RequestProject.Archimedean.WentworthCircleAbsD

set_option autoImplicit false

/-!
# Closed, densely defined |V| with exactly the constant kernel

These results concern the full complex L² space of the actual angular circle.
The two signs of every nonzero integer frequency are retained. No geometric
Dirichlet-to-Neumann map on a punctured compact surface is asserted here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal

-- Keep the integral identification explicit while working with the spectral API.
attribute [-simp] coeff_eq_integral

/-- Linearity holds on the maximal domain; no bounded forward operator is claimed. -/
theorem absD_add (f g : absDDomain) : absD (f + g) = absD f + absD g := by
  apply coeff_ext
  intro n
  simp only [coeff_absD, Submodule.coe_add, coeff_add, mul_add]

theorem absD_smul (c : ℂ) (f : absDDomain) : absD (c • f) = c • absD f := by
  apply coeff_ext
  intro n
  simp only [coeff_absD, Submodule.coe_smul, coeff_smul, mul_left_comm]

/-- Every genuine exponential boundary mode belongs to the maximal domain. -/
theorem mode_mem_domain (m : ℤ) : mode m ∈ absDDomain := by
  change Memℓp (fun n => (frequency n : ℂ) * coeff (mode m) n) 2
  convert (lp.memℓp (lp.single (E := fun _ : ℤ => ℂ) 2 m (frequency m : ℂ))) using 1
  funext n
  by_cases h : m = n
  · subst n
    simp
  · simp [coeff_mode, lp.single_apply, h, Ne.symm h]

/-- Actual boundary Fourier modes are eigenvectors with the paper's |n| eigenvalues. -/
theorem absD_mode (m : ℤ) :
    absD ⟨mode m, mode_mem_domain m⟩ = (frequency m : ℂ) • mode m := by
  apply coeff_ext
  intro n
  simp only [coeff_absD, coeff_smul, coeff_mode]
  split_ifs with h
  · subst n
    rfl
  · simp

/-- The domain is dense in actual L², by completeness of both-sided Fourier modes. -/
theorem absDDomain_dense : absDDomain.topologicalClosure = ⊤ := by
  apply top_unique
  have hspan : Submodule.span ℂ (Set.range mode) ≤ absDDomain := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact mode_mem_domain n
  have hdense : (Submodule.span ℂ (Set.range mode)).topologicalClosure = ⊤ := by
    have hm : mode = (fourierLp 2 : ℤ → H) := by
      funext n
      exact congrFun (coe_fourierBasis (T := 2 * Real.pi)) n
    rw [hm]
    exact span_fourierLp_closure_eq_top (T := 2 * Real.pi) (p := 2) (by simp)
  rw [← hdense]
  exact Submodule.topologicalClosure_mono hspan

/-- Literal closed relation in the product of geometric boundary L² spaces. -/
def absDGraph : Set (H × H) :=
  {p | ∀ n : ℤ, coeff p.2 n = (frequency n : ℂ) * coeff p.1 n}

theorem absDGraph_closed : IsClosed absDGraph := by
  change IsClosed {p : H × H | ∀ n : ℤ, coeff p.2 n = (frequency n : ℂ) * coeff p.1 n}
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro n
  exact isClosed_eq ((continuous_coeff n).comp continuous_snd)
    (continuous_const.mul ((continuous_coeff n).comp continuous_fst))

/-- The closed relation is exactly the graph of the constructed maximal operator. -/
theorem absDGraph_iff (p : H × H) :
    p ∈ absDGraph ↔ ∃ f : absDDomain, p = (f.val, absD f) := by
  constructor
  · intro hp
    have hmem : p.1 ∈ absDDomain := by
      change Memℓp (fun n => (frequency n : ℂ) * coeff p.1 n) 2
      convert lp.memℓp (transform p.2) using 1
      funext n
      exact (hp n).symm
    refine ⟨⟨p.1, hmem⟩, ?_⟩
    apply Prod.ext
    · rfl
    · apply coeff_ext
      intro n
      exact (hp n).trans (coeff_absD ⟨p.1, hmem⟩ n).symm
  · rintro ⟨f, rfl⟩
    exact coeff_absD f

/-- The kernel consists exactly of constants, with no second zero mode. -/
theorem absD_eq_zero_iff (f : absDDomain) :
    absD f = 0 ↔ f.val = coeff f.val 0 • mode 0 := by
  constructor
  · intro hzero
    apply coeff_ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hcoeff := congrArg (fun g : H => coeff g n) hzero
      change coeff (absD f) n = coeff 0 n at hcoeff
      rw [coeff_absD, coeff_zero] at hcoeff
      have hw : (frequency n : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((frequency_eq_zero n).not.mpr hn)
      have hz : coeff f.val n = 0 := (mul_eq_zero.mp hcoeff).resolve_left hw
      simp [coeff_smul, coeff_mode, hz, Ne.symm hn]
  · intro hconstant
    apply coeff_ext
    intro n
    rw [coeff_absD, hconstant]
    by_cases hn : n = 0
    · subst n
      simp
    · simp [coeff_smul, coeff_mode, Ne.symm hn]

end ArithCoh.Archimedean.WentworthCircle

end
