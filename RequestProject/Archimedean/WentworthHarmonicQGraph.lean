module

public import RequestProject.Archimedean.WentworthHarmonicQProducer
public import RequestProject.Archimedean.WentworthPerturbedGraph

set_option autoImplicit false

/-!
# A genuine infinite Fourier harmonic continuation and its constructed inverse

The forward map here is NOT an arbitrary imposed operator on ℓ²: it is
the actual modewise harmonic solution to the radial Fourier equations,
with the exterior positive-frequency normal map

    P_Q f(n) = n*f(n) + (Q f)(n)   (n>0),

for an independently specified continuous linear perturbation Q.

WentworthHarmonicQScalar and Diagonal proved the exact factorization
and its *derived* smallness bound ‖K_t‖≤‖Q‖/2. The preceding Producer
proved every Fourier mode satisfies the two harmonic ODE equations.

This module now uses the accepted Banach Neumann-series construction
to build an everywhere-defined inverse ON THE CORRECT GRAPH DOMAIN,
assuming only the explicit quantitative input ‖Q‖<2.

We do not construct Q from a real surface Dirichlet problem nor claim
that a generic surface's Q is small, symmetric or zero-mean preserving.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonicQ

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthPerturbedGraph

/-- The honest graph domain of the actual modewise harmonic continuation. -/
def HarmonicDomain (t : ℝ) (Q : H →L[ℝ] H) (f : H) : Prop :=
  SquareSummable (fun n : ℕ => harmonicPosition Q f n t)

def HarmonicGraph (t : ℝ) (Q : H →L[ℝ] H) :=
  {f : H // HarmonicDomain t Q f}

/-- Proved equivalence of the genuine harmonic trace's domain with the
already checked abstract normalized-graph domain. No domain equality
is imposed as a premise. -/
theorem harmonicDomain_iff_graph (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (f : H) :
    HarmonicDomain t Q f ↔
      ArithCoh.Archimedean.WentworthPerturbedGraph.MixedDomain
        t (harmonicK t ht Q) f := by
  unfold HarmonicDomain ArithCoh.Archimedean.WentworthPerturbedGraph.MixedDomain
  have h : (fun n : ℕ => harmonicPosition Q f n t) =
      ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward
        t (harmonicK t ht Q) f := by
    funext n
    exact harmonicPosition_eq_graphForward Q f n t ht
  rw [h]

/-- The candidate inverse is the ACTUAL Neumann-series inverse of the
derived K_t, applied to the already constructed contractive outward
Fourier multiplier. -/
def harmonicInverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2)
    (g : H) : H :=
  ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward
    t ht (harmonicK t ht Q) (harmonicK_norm_lt_one t ht Q hQ) g

/-- Every ℓ² output has an actual harmonic solution preimage: the
forward statement is the literal cosh/sinh harmonic trace, not an
invented abstract map. -/
theorem harmonicPosition_inverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) (g : H) :
    (fun n : ℕ => harmonicPosition Q
       (harmonicInverse t ht Q hQ g) n t) = fun n => g n := by
  funext n
  rw [harmonicPosition_eq_graphForward Q
    (harmonicInverse t ht Q hQ g) n t ht]
  exact congrFun
    (ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward_backward
      t ht (harmonicK t ht Q)
      (harmonicK_norm_lt_one t ht Q hQ) g) n

theorem harmonicInverse_mem_domain (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) (g : H) :
    HarmonicDomain t Q (harmonicInverse t ht Q hQ g) := by
  unfold HarmonicDomain
  rw [harmonicPosition_inverse t ht Q hQ g]
  exact hilbert_squareSummable g

/-- If an actual harmonic trace lies in ℓ², applying the constructed
inverse recovers the original boundary data. -/
theorem harmonicInverse_position (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) (f : H)
    (hf : HarmonicDomain t Q f) :
    harmonicInverse t ht Q hQ
      (⟨(fun n : ℕ => harmonicPosition Q f n t),
        (memℓp_two_iff_squareSummable _).2 hf⟩ : H) = f := by
  have hd := (harmonicDomain_iff_graph t ht Q f).mp hf
  have he : (⟨(fun n : ℕ => harmonicPosition Q f n t),
        (memℓp_two_iff_squareSummable _).2 hf⟩ : H) =
      (⟨ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward
           t (harmonicK t ht Q) f,
        (memℓp_two_iff_squareSummable _).2 hd⟩ : H) := by
    apply lp.ext
    funext n
    exact harmonicPosition_eq_graphForward Q f n t ht
  rw [he]
  exact ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward_forward
    t ht (harmonicK t ht Q)
      (harmonicK_norm_lt_one t ht Q hQ) f hd

/-- The actual harmonic-domain equivalence, derived directly from its
fourier ODE trace and the convergent Neumann inverse. -/
def harmonicGraphEquiv (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) :
    HarmonicGraph t Q ≃ H where
  toFun f :=
    ⟨fun n : ℕ => harmonicPosition Q f.val n t,
      (memℓp_two_iff_squareSummable _).2 f.property⟩
  invFun g :=
    ⟨harmonicInverse t ht Q hQ g,
      harmonicInverse_mem_domain t ht Q hQ g⟩
  left_inv f := by
    apply Subtype.ext
    exact harmonicInverse_position t ht Q hQ f.val f.property
  right_inv g := by
    apply lp.ext
    funext n
    exact congrFun (harmonicPosition_inverse t ht Q hQ g) n

/-- Quantitative inverse bound for actual harmonic continuation, with
NO inverse hypothesis among the premises. -/
theorem harmonicInverse_norm_le (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) (g : H) :
    ‖harmonicInverse t ht Q hQ g‖ ≤
      ‖g‖ / (1 - ‖harmonicK t ht Q‖) :=
  ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward_norm_le
    t ht (harmonicK t ht Q)
      (harmonicK_norm_lt_one t ht Q hQ) g

/-- Uniform bound depending only on the independently supplied exterior
perturbation norm, not on the inward radius or Fourier cutoff. -/
theorem harmonicInverse_norm_le_of_Q (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hQ : ‖Q‖ < 2) (g : H) :
    ‖harmonicInverse t ht Q hQ g‖ ≤
      ‖g‖ / (1 - (1 / 2 : ℝ) * ‖Q‖) := by
  have hK := harmonicK_norm_le t ht Q
  have hposK : 0 < 1 - ‖harmonicK t ht Q‖ :=
    sub_pos.mpr (harmonicK_norm_lt_one t ht Q hQ)
  have hposQ : 0 < 1 - (1 / 2 : ℝ) * ‖Q‖ := by linarith
  calc
    ‖harmonicInverse t ht Q hQ g‖ ≤
        ‖g‖ / (1 - ‖harmonicK t ht Q‖) :=
      harmonicInverse_norm_le t ht Q hQ g
    _ ≤ ‖g‖ / (1 - (1 / 2 : ℝ) * ‖Q‖) := by
      apply (div_le_div_iff₀ hposK hposQ).2
      nlinarith [mul_nonneg (norm_nonneg g)
        (sub_nonneg.mpr hK)]

end ArithCoh.Archimedean.WentworthHarmonicQ

end
