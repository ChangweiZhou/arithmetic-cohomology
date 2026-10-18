import RequestProject.Faltings.Calculus.DivisorZetaHaarBallPacking
import RequestProject.Faltings.Calculus.DivisorZetaJensenLatticeSeparation

/-!
# Faltings 1984 Theorem 8, p.421–422:
# produce the shell count from actual Z-lattice separation

This connects TWO independently derived lemmas:
1. Hodge's class-height lower bound + Jensen gives the norm of
   every nonzero lattice section and hence the separation between
   distinct sections.
2. Finite-dimensional additive Haar ball packing yields the exact
   uniform dyadic shell count 5^N*2^(jN).

The old DivisorZetaGlobalPoleFromPacking carries hShellCount as an
explicit hypothesis. This file removes that assumption on the
actual mathematical object: a finite subset of a Z-submodule of the
normed real section space. No free hCount, no desired zeta estimate.

This does NOT yet identify original integral H^0 sections modulo K
units with the shell index. That geometry remains an earlier-section
obligation. The mathematical statement here is a true lattice
packing theorem, independent of Arakelov surface formalization.

The Haar measure is a genuine additive Haar measure, whose unit-ball
real volume is AUTOMATICALLY positive. It is not an extra assumption.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (L : Submodule ℤ V)

omit [BorelSpace V] in
/-- Haar positivity and local finiteness automatically yield a
nonzero real volume of the unit ball. -/
theorem genuineHaar_unitBall_real_pos :
    0 < μ.real (Metric.ball (0 : V) 1) := by
  change 0 < (μ (Metric.ball (0 : V) 1)).toReal
  exact ENNReal.toReal_pos_iff.mpr
    ⟨Metric.measure_ball_pos μ (0 : V) (by norm_num),
      MeasureTheory.measure_ball_lt_top⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- A finite shell S of genuine lattice sections satisfying the
SOURCE Hodge/Jensen inequalities has cardinality bounded by the
dimension-only dyadic packing constant, independently of the class's
lattice shape, covolume, or basis.

The dyadic radius is the SHORTEST nonzero section bound
  m_E = exp((alpha*size² - beta)/k).
The input hShellUpper only identifies the finite chosen shell with
a ball of the source norm; it is *not* an upper bound on its cardinality.
-/
theorem lattice_dyadic_shell_count_of_hodge_jensen
    (lambda : L → ℝ)
    (k alpha beta size : ℝ)
    (hk : 0 < k)
    (hMin : ∀ f : L, f ≠ 0 →
      alpha*size^2-beta ≤ lambda f)
    (hJensen : ∀ f : L, f ≠ 0 →
      lambda f ≤ k*Real.log ‖f‖)
    (shell : Finset L) (j : ℕ)
    (hShellUpper : ∀ f ∈ shell,
      ‖f‖ <
        Real.exp ((alpha*size^2-beta)/k)*(2:ℝ)^(j+1)) :
    (shell.card : ℝ) ≤
      (5:ℝ)^Module.finrank ℝ V *
      Real.exp ((j:ℝ)*(Module.finrank ℝ V:ℝ)*Real.log 2) := by
  classical
  let m : ℝ := Real.exp ((alpha*size^2-beta)/k)
  have hm : 0 < m := Real.exp_pos _
  let S : Finset V := shell.image (fun f : L => (f : V))
  have hSCard : S.card = shell.card :=
    Finset.card_image_of_injective shell Subtype.val_injective
  have hSSeparated : ∀ x ∈ S, ∀ y ∈ S,
      x ≠ y → m ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    have hfg : f ≠ g := by
      intro heq
      exact hxy (congrArg Subtype.val heq)
    have hsep := arithmetic_section_lattice_pairwise_separated
      L lambda k alpha beta size hk hMin hJensen f g hfg
    simpa only [m, dist_eq_norm, Submodule.coe_sub,
      Submodule.norm_coe] using hsep
  have hSRadius : ∀ x ∈ S,
      ‖x‖ < m*(2:ℝ)^(j+1) := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    simpa only [m, Submodule.norm_coe] using hShellUpper f hf
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  have hResult := haar_dyadic_shell_card_le Measure.addHaar S m j
    hm hSSeparated hSRadius (genuineHaar_unitBall_real_pos Measure.addHaar)
  simpa only [hSCard] using hResult

end ArithCoh.Faltings.Calculus
