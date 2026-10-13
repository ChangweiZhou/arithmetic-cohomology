import RequestProject.Archimedean.AlgebraicFibres
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The actual UNIVERSAL ORDERED double-point subscheme of the ORIGINAL curve

For the ORIGINAL proper smooth complex fibre f:X_ℂ→Spec ℂ, form
  B := X_ℂ ×_{Spec ℂ} X_ℂ
as an ACTUAL scheme-theoretic pullback. This is the ordered
two-point parameter scheme.

On the actual base-change curve
  T := X_ℂ ×_{Spec ℂ} B → B,
the projections of B to its two copies of X_ℂ give genuine
tautological SECTIONS s1,s2:B→T. Their section laws are proved
using the actual pullback universal property. Since T→B is the
base change of the original separated curve, both are actual
CLOSED IMMERSIONS, not synthetic zero-cycle data.

Mathlib's independently constructed IdealSheafData product
then supplies the ACTUAL GLOBAL relative ordered ideal sheaf
  I_{D2} := (ker s1)*(ker s2)
ON THE TOTAL SPACE T, compatible with all original affine
restrictions by construction.

The associated genuine closed subscheme
  D2 := I_{D2}.subscheme ⊂ T
and the actual structure map D2→B are constructed, with
the exact support union and the true repeated-diagonal ideal
encoded in the product of tautological section ideals.

This closes the *existence of a globally defined ordered
length-two closed subscheme* as SOURCE. Its relative
FINITE-FLAT RANK-TWO property, local polynomial equation,
scheme-theoretic base change to the fixed p+q and gluing with
the established quadratic quotient remain unverified/not
constructed. In particular this file does NOT infer flatness
from the mere scheme product construction.

No Lean compilation / new branch / workflow. All new declarations U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- TRUE ordered two-point parameter scheme of the ORIGINAL
complex curve, defined by the actual fibre-product limit. -/
abbrev complexFibreOriginalOrderedPairBase : Scheme :=
  pullback (complexFibreMap C σ) (complexFibreMap C σ)

/-- First universal original geometric point over the ordered base. -/
def complexFibreOriginalOrderedFirst :
    complexFibreOriginalOrderedPairBase C σ ⟶ complexFibre C σ :=
  pullback.fst (complexFibreMap C σ) (complexFibreMap C σ)

/-- Second universal original geometric point over the ordered base. -/
def complexFibreOriginalOrderedSecond :
    complexFibreOriginalOrderedPairBase C σ ⟶ complexFibre C σ :=
  pullback.snd (complexFibreMap C σ) (complexFibreMap C σ)

/-- The ordered parameter scheme has the actual common structure
map to the original base Spec ℂ. -/
def complexFibreOriginalOrderedPairToBase :
    complexFibreOriginalOrderedPairBase C σ ⟶
      Spec (CommRingCat.of ℂ) :=
  complexFibreOriginalOrderedFirst C σ ≫ complexFibreMap C σ

/-- REAL equality of both universal point maps after composing
with the original complex structure morphism. -/
theorem complexFibreOriginalOrderedPair_baseCoherence :
    complexFibreOriginalOrderedSecond C σ ≫ complexFibreMap C σ =
      complexFibreOriginalOrderedPairToBase C σ := by
  exact (pullback.condition).symm

/-- The ORIGINAL curve pulled back over the ACTUAL ordered two-point
parameter scheme, where the length-two relative divisor lives. -/
abbrev complexFibreOriginalOrderedDoubleTotal : Scheme :=
  pullback (complexFibreMap C σ)
    (complexFibreOriginalOrderedPairToBase C σ)

/-- The actual projection of the pulled-back original complex curve
to its ordered two-point parameter scheme. -/
def complexFibreOriginalOrderedDoubleProjection :
    complexFibreOriginalOrderedDoubleTotal C σ ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  pullback.snd (complexFibreMap C σ)
    (complexFibreOriginalOrderedPairToBase C σ)

/-- TRUE tautological FIRST section of the original pulled-back curve.
The point and base coordinates are the actual pullback projections. -/
def complexFibreOriginalOrderedDoubleSectionFirst :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleTotal C σ :=
  pullback.lift
    (complexFibreOriginalOrderedFirst C σ)
    (𝟙 (complexFibreOriginalOrderedPairBase C σ))
    (by simp [complexFibreOriginalOrderedPairToBase])

/-- TRUE tautological SECOND section of the original pulled-back
curve. Its base compatibility is derived from pullback.condition. -/
def complexFibreOriginalOrderedDoubleSectionSecond :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleTotal C σ :=
  pullback.lift
    (complexFibreOriginalOrderedSecond C σ)
    (𝟙 (complexFibreOriginalOrderedPairBase C σ))
    (by
      rw [Category.id_comp]
      exact complexFibreOriginalOrderedPair_baseCoherence C σ)

/-- The tautological FIRST morphism is a section of the ORIGINAL
curve's actual base-changed structure morphism. -/
theorem complexFibreOriginalOrderedDoubleSectionFirst_isSection :
    complexFibreOriginalOrderedDoubleSectionFirst C σ ≫
      complexFibreOriginalOrderedDoubleProjection C σ =
        𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
  pullback.lift_snd _ _ _

/-- The tautological SECOND morphism is also a genuine section. -/
theorem complexFibreOriginalOrderedDoubleSectionSecond_isSection :
    complexFibreOriginalOrderedDoubleSectionSecond C σ ≫
      complexFibreOriginalOrderedDoubleProjection C σ =
        𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
  pullback.lift_snd _ _ _

/-- The FIRST original tautological section is an ACTUAL
closed immersion: base-changed proper/separated original curve
plus its section identity. -/
theorem complexFibreOriginalOrderedDoubleSectionFirst_isClosed :
    IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSectionFirst C σ) := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionFirst C σ
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : IsSeparated π := by
    change IsSeparated (pullback.snd (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ))
    infer_instance
  have hs : s ≫ π = 𝟙 _ :=
    complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ
  letI : IsClosedImmersion (s ≫ π) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s π

/-- The SECOND original tautological section is a genuine closed
immersion with no independently assumed Cartier ideal. -/
theorem complexFibreOriginalOrderedDoubleSectionSecond_isClosed :
    IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSectionSecond C σ) := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionSecond C σ
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : IsSeparated π := by
    change IsSeparated (pullback.snd (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ))
    infer_instance
  have hs : s ≫ π = 𝟙 _ :=
    complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ
  letI : IsClosedImmersion (s ≫ π) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s π

/-- The global original relative two-point ideal is the ACTUAL
PRODUCT of the two tautological closed-section kernel ideals
on the total space of the real base-changed original curve. -/
def complexFibreOriginalOrderedDoubleIdeal :
    (complexFibreOriginalOrderedDoubleTotal C σ).IdealSheafData :=
  (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker *
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker

/-- The true original global RELATIVE doubled-point scheme,
constructed from the ACTUAL original tautological section ideals.
Unlike an abstract quadratic algebra, it is already a
closed subscheme of the genuine original relative curve total. -/
def complexFibreOriginalOrderedDoubleScheme : Scheme :=
  (complexFibreOriginalOrderedDoubleIdeal C σ).subscheme

/-- The ACTUAL original relative doubled-point immersion. -/
def complexFibreOriginalOrderedDoubleImmersion :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalOrderedDoubleTotal C σ :=
  (complexFibreOriginalOrderedDoubleIdeal C σ).subschemeι

/-- Closedness is produced by Mathlib's actual original
ideal-sheaf subscheme construction, not hypothesized. -/
theorem complexFibreOriginalOrderedDoubleImmersion_isClosed :
    IsClosedImmersion
      (complexFibreOriginalOrderedDoubleImmersion C σ) := by
  dsimp [complexFibreOriginalOrderedDoubleImmersion]
  infer_instance

/-- ACTUAL original double-point structure morphism to the
ordered two-point parameter scheme. Its finiteness and
flatness are the next geometric proof obligations. -/
def complexFibreOriginalOrderedDoubleToParameters :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  complexFibreOriginalOrderedDoubleImmersion C σ ≫
    complexFibreOriginalOrderedDoubleProjection C σ

/-- Every original affine restriction of the relative
scheme's ideal is the product of the two actual original
tautological section ideals on that affine open. -/
theorem complexFibreOriginalOrderedDoubleIdeal_affine
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    (complexFibreOriginalOrderedDoubleIdeal C σ).ideal U =
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U) *
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U) :=
  rfl

/-- The support of the ACTUAL global ordered two-point subscheme
is exactly the union of the two tautological closed sections'
scheme-theoretic supports. -/
theorem complexFibreOriginalOrderedDoubleIdeal_support :
    (complexFibreOriginalOrderedDoubleIdeal C σ).support =
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.support ⊔
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.support :=
  Scheme.IdealSheafData.support_mul _ _

end ArithCoh.Archimedean
