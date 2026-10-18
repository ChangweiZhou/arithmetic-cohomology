module

public import RequestProject.Archimedean.WentworthReversePlumbingTransition49

set_option autoImplicit false

/-!
# A shared analytic-germ plumbing collar: exact transition AND uniform bounds

The forward/reverse proof routes used, respectively, (i) the precise
plumbing Jacobian and (ii) an abstract uniform bound for the three
coefficient terms. This source combines them for the SAME two
plumbing-coordinate representatives of an actual one-form:
  z₊ z₋ = t,  dz₊/dz₋ = -t/z₋².

The spatial coefficient families h(t), f(t,x), g(t,x) are evaluated
at the SAME analytic argument x=z+t/z, rather than independent
numbers. Bounds on one fixed polydisk supply a uniform envelope on
the shrinking physical collar |t|≤|z|², |z|≤R≤1.

Crucially, the transformed + coefficient need NOT itself be uniformly
bounded when its coordinate t/z is below sqrt(|t|). What is bounded
is its Jacobian-weighted representative, namely the − coefficient.
No false uniform smallness near the moving inner boundary is claimed.

This is genuine local plumbing transport, not the outstanding
construction of globally A-period-normalized differentials, period
cycles or an Arakelov metric. No Lean compilation was run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

/-- On the physical plumbing collar, the SAME coefficient functions
have simultaneous uniform plus/minus bounds and the exact one-form
gluing law. The only analytic assumptions are explicit pointwise
bounds on the fixed source polydisk; this theorem neither assumes a
pre-packaged transition law nor silently treats its two arguments
as independent coefficient families. -/
theorem collar49_shared_fay_germs_uniform_and_glue
    (t z : ℂ) (hz : 0 < ‖z‖) (ht : t ≠ 0)
    (R H F G : ℝ)
    (hR : ‖z‖ ≤ R) (hR1 : R ≤ 1)
    (htz : ‖t‖ ≤ ‖z‖ ^ 2)
    (h : ℂ → ℂ) (f g : ℂ × ℂ → ℂ)
    (hh : ∀ s : ℂ, ‖s‖ ≤ R ^ 2 → ‖h s‖ ≤ H)
    (hf : ∀ s x : ℂ, ‖s‖ ≤ R ^ 2 →
      ‖x‖ ≤ 2 * R → ‖f (s, x)‖ ≤ F)
    (hg : ∀ s x : ℂ, ‖s‖ ≤ R ^ 2 →
      ‖x‖ ≤ 2 * R → ‖g (s, x)‖ ≤ G) :
    let x := z + t / z
    ‖wentworthCollarPlus t z (h t) (f (t,x)) (g (t,x))‖ ≤ H + F + G ∧
    ‖wentworthCollarMinus t z (h t) (f (t,x)) (g (t,x))‖ ≤ H + F + G ∧
    wentworthCollarMinus t z (h t) (f (t,x)) (g (t,x)) =
      (-t / z ^ 2) *
        wentworthCollarPlus t (t / z) (h t)
          (f (t, t / z + t / (t / z)))
          (g (t, t / z + t / (t / z))) := by
  dsimp only
  obtain ⟨htR, hxR⟩ :=
    collar49_analytic_argument_compact t z R hz hR htz
  have hzOne : ‖z‖ ≤ 1 := hR.trans hR1
  have hz0 : z ≠ 0 := by
    intro hzero
    subst z
    simpa only [norm_zero, lt_self_iff_false] using hz
  have hh' : ‖h t‖ ≤ H := hh t htR
  have hf' : ‖f (t, z + t / z)‖ ≤ F := hf t (z + t / z) htR hxR
  have hg' : ‖g (t, z + t / z)‖ ≤ G := hg t (z + t / z) htR hxR
  refine ⟨?_, ?_, ?_⟩
  · exact collar49_plus_bound t z (h t)
      (f (t, z + t / z)) (g (t, z + t / z))
      H F G hz hzOne htz hh' hf' hg'
  · exact collar49_minus_bound t z (h t)
      (f (t, z + t / z)) (g (t, z + t / z))
      H F G hz hzOne htz hh' hf' hg'
  · exact collar49_analytic_germs_glue t z hz0 ht h f g

/-- Coordinate change of the two local coefficients has a literal
nonzero Jacobian on every noncentral overlap: the minus chart's
coefficient is exactly the pullback of the plus coefficient. -/
theorem collar49_shared_germs_pulled_back
    (t z : ℂ) (ht : t ≠ 0) (hz : z ≠ 0)
    (h : ℂ → ℂ) (f g : ℂ × ℂ → ℂ) :
    (-t / z ^ 2) *
      wentworthCollarPlus t (t / z) (h t)
        (f (t, t / z + t / (t / z)))
        (g (t, t / z + t / (t / z))) =
      wentworthCollarMinus t z (h t)
        (f (t, z + t / z))
        (g (t, z + t / z)) :=
  (collar49_analytic_germs_glue t z hz ht h f g).symm

end ArithCoh.Archimedean.WentworthReverse
end
