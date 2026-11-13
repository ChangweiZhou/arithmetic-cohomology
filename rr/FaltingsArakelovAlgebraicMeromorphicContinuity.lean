import FaltingsArakelovAlgebraicMeromorphicPoints
import FaltingsArakelovPrincipalLocal

/-! # M5b-close, algebraic ↔ meromorphic, part 2: continuity of `log |f|_w` off `div f`

* `arakelovPrincipal_isUnit_at_center`: if the centre of `y` is the generic point of `C.X`, or
  `y ∈ q_w` for a prime `q` outside the support of `div f`, then `f` is a unit of the stalk at
  the centre of `y`.
* `arakelovPrincipalLogAbsContinuous_of_centres`: **`ArakelovPrincipalLogAbsContinuous`** for
  every `f`, from the purely algebraic named Prop `ArakelovComplexPointCentres`
  (the centre of every complex point is either the generic point of `C.X` or a point of some
  `q_w`). The analytic part (`log ‖·‖` of a non-vanishing pulled-back regular function is
  continuous on the analytic points of an affine open) is proved in
  `arakelovLogAbs_continuousAt_of_isUnit`.
* `ArakelovComplexPointCentres` is split as `ArakelovComplexPointCentreDim`
  (a non-generic centre has a one-dimensional stalk) and `ArakelovHorizontalPrimePointsComplete`
  (every complex point centred at a horizontal prime `q` lies in `q_w`):
  `arakelovComplexPointCentres_of_parts`.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

local instance arakelovMeroContTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

/-- **Named algebraic Prop (centres of complex points).** The centre of every complex point is
the generic point of `C.X` or the centre of a point of some `q_w`. -/
def ArakelovComplexPointCentres : Prop :=
  ∀ (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding),
    arakelovComplexPointCenter C w.embedding y = genericPoint C.X ∨
      ∃ q : RR.Prime C, y ∈ arakelovPrimePoints C hregular hdim q w

/-- **Named algebraic Prop (dimension of centres).** A centre other than the generic point has
a one-dimensional stalk. -/
def ArakelovComplexPointCentreDim : Prop :=
  ∀ (σ : K →+* ℂ) (y : ComplexRationalPoint C σ),
    arakelovComplexPointCenter C σ y ≠ genericPoint C.X →
      ringKrullDim (C.X.presheaf.stalk (arakelovComplexPointCenter C σ y)) = 1

/-- **Named algebraic Prop (completeness of `q_w`).** Every complex point centred at a
horizontal prime `q` is one of the points of `q_w`. -/
def ArakelovHorizontalPrimePointsComplete : Prop :=
  ∀ (q : RR.Prime C) (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding),
    (C.f q.1).asIdeal = ⊥ → arakelovComplexPointCenter C w.embedding y = q.1 →
      y ∈ arakelovPrimePoints C hregular hdim q w

/-- The two parts give `ArakelovComplexPointCentres`. -/
theorem arakelovComplexPointCentres_of_parts (hD : ArakelovComplexPointCentreDim C)
    (hP : ArakelovHorizontalPrimePointsComplete C hregular hdim) :
    ArakelovComplexPointCentres C hregular hdim := by
  intro w y
  by_cases hg : arakelovComplexPointCenter C w.embedding y = genericPoint C.X
  · exact Or.inl hg
  · refine Or.inr ⟨⟨_, hD w.embedding y hg⟩, ?_⟩
    exact hP _ w y (arakelovComplexPointCenter_over_bot C w.embedding y) rfl

/-- `f` is a unit of the stalk at a point `x` with `ord_x f = 0`. -/
theorem arakelovPrincipal_isUnit_of_not_mem (f : C.X.functionFieldˣ) (q : RR.Prime C)
    (hqf : q ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    ∃ s : C.X.presheaf.stalk q.1, IsUnit s ∧
      algebraMap _ C.X.functionField s = (f : C.X.functionField) := by
  have h0 : actualRRFiniteOrdDivisor C hregular f q = 0 := Finsupp.notMem_support_iff.mp hqf
  rw [actualRRFiniteOrdDivisor_apply] at h0
  obtain ⟨u, hu⟩ := (frrCanonicalOrdAt_eq_zero_iff q.2 f).mp h0
  exact ⟨u, u.isUnit, hu.symm⟩

/-- Off the points of `div f`, `f` is a unit at the centre (given the centre Prop). -/
theorem arakelovPrincipal_isUnit_at_center (hc : ArakelovComplexPointCentres C hregular hdim)
    (f : C.X.functionFieldˣ) (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding)
    (hy : y ∉ arakelovPrincipalPointSet C hregular hdim f w) :
    ∃ s : C.X.presheaf.stalk (arakelovComplexPointCenter C w.embedding y), IsUnit s ∧
      algebraMap _ C.X.functionField s = (f : C.X.functionField) := by
  rcases hc w y with hgen | ⟨q, hq⟩
  · exact arakelovStalk_generic_isUnit hgen f
  · have hcen := (arakelovPrimePoints_center C hregular hdim q w y hq).2
    have hqf : q ∉ (actualRRFiniteOrdDivisor C hregular f).support := fun h =>
      hy (Finset.mem_biUnion.mpr ⟨q, h, List.mem_toFinset.mpr hq⟩)
    exact (arakelovStalk_exists_unit_iff_of_eq hcen.symm _).mp
      (arakelovPrincipal_isUnit_of_not_mem C hregular f q hqf)

/-- **`ArakelovPrincipalLogAbsContinuous` from the centre Prop.** -/
theorem arakelovPrincipalLogAbsContinuous_of_centres
    (hc : ArakelovComplexPointCentres C hregular hdim) (f : C.X.functionFieldˣ) :
    ArakelovPrincipalLogAbsContinuous C hregular hdim f := by
  intro w y hy
  obtain ⟨s, hs, hsf⟩ := arakelovPrincipal_isUnit_at_center C hregular hdim hc f w y hy
  exact (arakelovLogAbs_continuousAt_of_isUnit C w.embedding _ y s hs hsf).continuousWithinAt

/-- The same from the two parts. -/
theorem arakelovPrincipalLogAbsContinuous_of_parts (hD : ArakelovComplexPointCentreDim C)
    (hP : ArakelovHorizontalPrimePointsComplete C hregular hdim) (f : C.X.functionFieldˣ) :
    ArakelovPrincipalLogAbsContinuous C hregular hdim f :=
  arakelovPrincipalLogAbsContinuous_of_centres C hregular hdim
    (arakelovComplexPointCentres_of_parts C hregular hdim hD hP) f

end ArithCoh.Faltings.RR
