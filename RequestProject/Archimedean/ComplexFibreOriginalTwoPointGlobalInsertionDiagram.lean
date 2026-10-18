import RequestProject.Archimedean.ComplexFibreOriginalTwoPointGlobalDivisor
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Operations

/-!
# Genuine global inclusion diagrams for two ORIGINAL point insertions

Let p,q be genuine complex-rational points of the ORIGINAL
arithmetic curve's complex fibre. The new whole-curve divisor
is not given by scalar multiplicities: it is the ACTUAL
product-ideal closed subscheme

  D_{p+q} := (ker(p) * ker(q)).subscheme.

The two original point ideals satisfy
   ker(p)*ker(q) ≤ ker(p),
   ker(p)*ker(q) ≤ ker(q)
in the actual Mathlib ideal-sheaf order on the WHOLE curve.

Mathlib's independent *scheme-theoretic* inclusion functor
therefore constructs genuine maps

   D_p → D_{p+q} ← D_q

of closed subschemes. The two triangles to the actual original
curve X_ℂ commute as morphisms of schemes, not merely on
geometric point sets. This is the real global scheme predecessor
of the two point-insertion exact sequences, including at collision,
where the pair ideal is I_p².

No universal family on X×Sym² X or derived determinant comparison
is silently inferred from these global fixed-pair morphisms.
Source only, no compiler or CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p q : ComplexRationalPoint C σ)

/-- The original product ideal is a subideal of the FIRST original
point ideal on EVERY affine open. This is derived from the
actual commutative-ring ideal product. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_le_first :
    complexFibreOriginalTwoPointGlobalIdeal C σ p q ≤ p.val.ker := by
  intro U
  change (p.val.ker.ideal U) * (q.val.ker.ideal U) ≤
    p.val.ker.ideal U
  exact Ideal.mul_le_right

/-- The same real product ideal lies in the SECOND original point
ideal, with no assumption that the points are distinct. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_le_second :
    complexFibreOriginalTwoPointGlobalIdeal C σ p q ≤ q.val.ker := by
  intro U
  change (p.val.ker.ideal U) * (q.val.ker.ideal U) ≤
    q.val.ker.ideal U
  exact Ideal.mul_le_left

/-- Original reduced FIRST point subscheme embeds into the actual
global two-point subscheme by Mathlib's scheme inclusion, not a
synthetic linear or set-theoretic model. -/
noncomputable def complexFibreOriginalFirstPointIntoDouble :
    (p.val.ker).subscheme ⟶
      complexFibreOriginalTwoPointGlobalScheme C σ p q :=
  Scheme.IdealSheafData.inclusion
    (complexFibreOriginalTwoPointGlobalIdeal_le_first C σ p q)

/-- Original SECOND point closed subscheme similarly factors through
the actual doubled-point scheme (possibly equal to the first). -/
noncomputable def complexFibreOriginalSecondPointIntoDouble :
    (q.val.ker).subscheme ⟶
      complexFibreOriginalTwoPointGlobalScheme C σ p q :=
  Scheme.IdealSheafData.inclusion
    (complexFibreOriginalTwoPointGlobalIdeal_le_second C σ p q)

/-- The ORIGINAL first point's scheme map to the complex curve
is literally the composition through the global double-point
closed immersion. -/
theorem complexFibreOriginalFirstPointIntoDouble_fac :
    complexFibreOriginalFirstPointIntoDouble C σ p q ≫
      complexFibreOriginalTwoPointGlobalImmersion C σ p q =
    p.val.ker.subschemeι := by
  exact Scheme.IdealSheafData.inclusion_subschemeι
    (complexFibreOriginalTwoPointGlobalIdeal_le_first C σ p q)

/-- The entire original second-point inclusion triangle COMMUTES
with the same global double-point closed immersion. -/
theorem complexFibreOriginalSecondPointIntoDouble_fac :
    complexFibreOriginalSecondPointIntoDouble C σ p q ≫
      complexFibreOriginalTwoPointGlobalImmersion C σ p q =
    q.val.ker.subschemeι := by
  exact Scheme.IdealSheafData.inclusion_subschemeι
    (complexFibreOriginalTwoPointGlobalIdeal_le_second C σ p q)

end ArithCoh.Archimedean
