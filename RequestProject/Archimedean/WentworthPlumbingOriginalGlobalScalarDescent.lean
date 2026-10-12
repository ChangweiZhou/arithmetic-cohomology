module

public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCutQuotient
public import Mathlib.Topology.ContinuousMap.Basic

set_option autoImplicit false

/-!
# Scalar fields on the ORIGINAL two-cap global cut plumbing quotient

The previous producer constructed X_t^cut as the genuine quotient
of the two ORIGINAL cut compact complex-fibre point spaces along
their ACTUAL balanced t-dependent coordinate circles.

This file proves the first GLOBAL gluing property, with NO
postulated global scalar-field extension map:

A pair of actual original-curve complex scalar functions
(f_plus,f_minus) descends to a well-defined function on the
concrete cut-and-sewn quotient IFF its two original boundary
values match at every genuine seam point
  f_plus(chart_plus^{-1}(r exp(i theta)))
    = f_minus(chart_minus^{-1}(r exp(i(arg(t)-theta)))).

Sufficiency uses Lean's PRIMITIVE Quot.lift and its exact
seam relation. The value on each original cut surface is
literally the corresponding supplied ORIGINAL curve function.
The universal uniqueness theorem gives canonicity; no arbitrary
value is assigned at the identified boundary.

A second theorem proves that if the original two component
functions are continuous in their EXISTING complex-fibre
topologies, then their unique descended function is continuous
in the genuine final quotient topology. It uses the quotient
universal property, not an assumed analytic descent rule.

This is G1C's C0 scalar-gluing producer. It is NOT the
holomorphic atlas, smooth conformal metric, harmonic PDE
descent or BFK Neumann jump of an actual global family X_t.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

/-- EXACT pointwise sewing condition on a pair of ORIGINAL
compact complex-fibre scalar functions, restricted to the
physical chart-inverse seam. The two functions are on their
ACTUAL original compact surfaces, not on auxiliary annuli. -/
def OriginalBalancedCutPlumbing.ScalarSeamCompatible
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ) : Prop :=
  ∀ theta : ℝ,
    fplus (pl.plus.seamPoint theta).val =
      fminus (pl.minus.seamPoint (pl.t.arg-theta)).val

/-- The original two scalar fields BEFORE seam quotient,
viewed on the disjoint sum of the actual two compact
complex-fibre CUT surfaces. -/
def OriginalBalancedCutPlumbing.preScalar
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ) :
    pl.Preglued → ℂ :=
  Sum.elim (fun p => fplus p.val) (fun q => fminus q.val)

/-- Genuine ORIGINAL pointwise seam matching is EXACTLY
what makes the actual two-cap scalar respect every generator
of the geometric cut-gluing quotient relation. -/
theorem OriginalBalancedCutPlumbing.preScalar_respects_seam
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus) :
    ∀ (u v : pl.Preglued),
      pl.seamRelation u v →
        pl.preScalar fplus fminus u =
        pl.preScalar fplus fminus v := by
  intro u v h
  cases u with
  | inl p =>
    cases v with
    | inl p' => exact False.elim h
    | inr q =>
      obtain ⟨theta, hp, hq⟩ := h
      subst p
      subst q
      exact hMatch theta
  | inr q =>
    cases v with
    | inl p =>
      obtain ⟨theta, hp, hq⟩ := h
      subst p
      subst q
      exact (hMatch theta).symm
    | inr q' => exact False.elim h

/-- The UNIQUE original-curve scalar descended from the
actual cut pair to the concrete globally sewn quotient.
The defining map is primitive `Quot.lift`: its existence
is PROVED from the original seam compatibility condition. -/
noncomputable def OriginalBalancedCutPlumbing.descendedScalar
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus) :
    pl.CutGlued → ℂ :=
  Quot.lift (pl.preScalar fplus fminus)
    (pl.preScalar_respects_seam fplus fminus hMatch)

/-- The descended scalar is LITERALLY the original function
on the positive ORIGINAL compact-fibre cut component. -/
@[simp] theorem OriginalBalancedCutPlumbing.descendedScalar_inclPlus
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus)
    (p : pl.plus.CutPoint) :
    pl.descendedScalar fplus fminus hMatch
      (pl.inclPlus p) = fplus p.val := rfl

/-- The negative-cap original function also survives intact:
there is NO new scalar value assigned along the actual seam. -/
@[simp] theorem OriginalBalancedCutPlumbing.descendedScalar_inclMinus
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus)
    (q : pl.minus.CutPoint) :
    pl.descendedScalar fplus fminus hMatch
      (pl.inclMinus q) = fminus q.val := rfl

/-- The boundary equality is also NECESSARY if a function
on the actually sewn quotient restricts to the two
specified ORIGINAL compact-fibre scalars. -/
theorem OriginalBalancedCutPlumbing.seamCompatible_of_global_scalar
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (F : pl.CutGlued → ℂ)
    (hPlus : ∀ p : pl.plus.CutPoint,
      F (pl.inclPlus p) = fplus p.val)
    (hMinus : ∀ q : pl.minus.CutPoint,
      F (pl.inclMinus q) = fminus q.val) :
    pl.ScalarSeamCompatible fplus fminus := by
  intro theta
  calc
    fplus (pl.plus.seamPoint theta).val =
        F (pl.inclPlus (pl.plus.seamPoint theta)) :=
      (hPlus _).symm
    _ = F (pl.inclMinus
        (pl.minus.seamPoint (pl.t.arg-theta))) := by
      rw [pl.inclPlus_seam_eq_inclMinus theta]
    _ = fminus
        (pl.minus.seamPoint (pl.t.arg-theta)).val :=
      hMinus _

/-- No noncanonical global scalar can agree with both actual
original cap scalar functions: the two canonical component
inclusions cover ALL points of the primitive quotient. -/
theorem OriginalBalancedCutPlumbing.descendedScalar_unique
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus)
    (F : pl.CutGlued → ℂ)
    (hPlus : ∀ p : pl.plus.CutPoint,
      F (pl.inclPlus p) = fplus p.val)
    (hMinus : ∀ q : pl.minus.CutPoint,
      F (pl.inclMinus q) = fminus q.val) :
    F = pl.descendedScalar fplus fminus hMatch := by
  funext y
  induction y using Quot.ind with
  | _ x =>
    cases x with
    | inl p => exact (hPlus p).trans (pl.descendedScalar_inclPlus fplus fminus hMatch p).symm
    | inr q => exact (hMinus q).trans (pl.descendedScalar_inclMinus fplus fminus hMatch q).symm

/-- If BOTH original compact-curve functions are continuous
in their ACTUAL existing complex-fibre topologies, the
uniquely descended scalar is continuous on the actual
cut-and-sewn final quotient topology. -/
theorem OriginalBalancedCutPlumbing.descendedScalar_continuous
    (fplus : ComplexRationalPoint pl.plus.C σ → ℂ)
    (fminus : ComplexRationalPoint pl.minus.C σ → ℂ)
    (hMatch : pl.ScalarSeamCompatible fplus fminus)
    (hPlus :
      letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
        complexRationalPointTopology pl.plus.C σ
      Continuous fplus)
    (hMinus :
      letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
        complexRationalPointTopology pl.minus.C σ
      Continuous fminus) :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous (pl.descendedScalar fplus fminus hMatch) := by
  letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  have hp : Continuous
      (fun p : pl.plus.CutPoint => fplus p.val) :=
    hPlus.comp continuous_subtype_val
  have hm : Continuous
      (fun q : pl.minus.CutPoint => fminus q.val) :=
    hMinus.comp continuous_subtype_val
  have hPair :
      Continuous (pl.preScalar fplus fminus) :=
    hp.sum_elim hm
  apply (continuous_coinduced_dom).mpr
  simpa only [Function.comp_def] using hPair

/-- In particular the original constant scalar glues without
any external choice, and its genuine global value is constant
on the quotient of the TWO ORIGINAL cut compact curves. -/
theorem OriginalBalancedCutPlumbing.constant_descends
    (c : ℂ) :
    ∃ (h : pl.ScalarSeamCompatible (fun _ => c) (fun _ => c)),
      ∀ y : pl.CutGlued,
        pl.descendedScalar (fun _ => c) (fun _ => c) h y = c := by
  let h : pl.ScalarSeamCompatible (fun _ => c) (fun _ => c) :=
    fun theta => rfl
  refine ⟨h, ?_⟩
  intro y
  induction y using Quot.ind with
  | _ x =>
    cases x with
    | inl p => rfl
    | inr q => rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
