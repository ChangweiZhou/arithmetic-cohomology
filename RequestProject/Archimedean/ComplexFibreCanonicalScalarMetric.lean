module

public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault

/-!
# Canonical scalar unit metric on the *actual* complex-fibre point space

This is the intrinsic scalar-function model of the trivial analytic line:
the global unit section is the genuinely smooth constant 1, and its
Hermitian squared norm is one at every actual complex point.
There is no arbitrary frame weight, positive metric data, or Green hypothesis.

**Boundary:** This file does NOT identify the scheme-theoretic pullback of
O_X with the trivial scalar analytic line. That is the separate unfinished
sheaf comparison in ComplexFibreUnitLineBridge. Nor does it construct
the Arakelov residual metric on omega_X (that requires the actual Green
regular part).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance canonicalScalarPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The literal constant-one global smooth scalar section on the original
complex-fibre point space, not an arbitrary chosen local trivialization. -/
noncomputable def complexFibreCanonicalScalarUnit :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨(fun _ => (1 : ℂ)), ?_⟩
  intro p
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨continuousAt_const, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun _ : ℂ => (1 : ℂ))
    (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
  exact contDiffWithinAt_const

/-- The canonical squared Hermitian norm on the trivial analytic scalar fibre.
It is independent of the point and is not an arbitrary area-dependent weight. -/
def complexFibreCanonicalScalarNormSq
    (_p : ComplexRationalPoint C σ) (a : ℂ) : ℝ :=
  Complex.normSq a

/-- Hermitian pairing in the canonical global scalar frame. -/
def complexFibreCanonicalScalarPairing
    (_p : ComplexRationalPoint C σ) (a b : ℂ) : ℂ :=
  (starRingEnd ℂ) a * b

theorem complexFibreCanonicalScalarPairing_self
    (p : ComplexRationalPoint C σ) (a : ℂ) :
    complexFibreCanonicalScalarPairing C σ p a a =
      (complexFibreCanonicalScalarNormSq C σ p a : ℂ) := by
  exact (Complex.normSq_eq_conj_mul_self).symm

theorem complexFibreCanonicalScalarNormSq_pos
    (p : ComplexRationalPoint C σ) (a : ℂ) (ha : a ≠ 0) :
    0 < complexFibreCanonicalScalarNormSq C σ p a :=
  Complex.normSq_pos.mpr ha

theorem complexFibreCanonicalScalarUnit_apply
    (p : ComplexRationalPoint C σ) :
    (complexFibreCanonicalScalarUnit C σ hSmooth).val p = 1 := rfl

/-- The actual global unit has squared length one at every complex point. -/
theorem complexFibreCanonicalScalarUnit_normSq_one
    (p : ComplexRationalPoint C σ) :
    complexFibreCanonicalScalarNormSq C σ p
      ((complexFibreCanonicalScalarUnit C σ hSmooth).val p) = 1 := by
  simp only [complexFibreCanonicalScalarUnit_apply,
    complexFibreCanonicalScalarNormSq, map_one]

/-- The norm of the scalar fibre is multiplicative, as required for
the canonical O_X metric on meromorphic scalar products. -/
theorem complexFibreCanonicalScalarNormSq_mul
    (p : ComplexRationalPoint C σ) (a b : ℂ) :
    complexFibreCanonicalScalarNormSq C σ p (a * b) =
      complexFibreCanonicalScalarNormSq C σ p a *
        complexFibreCanonicalScalarNormSq C σ p b := by
  exact Complex.normSq_mul a b

end ArithCoh.Archimedean
