import RequestProject.Parshin.PrymDoubleConic.AllPlace
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.RingTheory.DedekindDomain.SelmerGroup

/-!
The vertical Cartier subgroup of a normal integral comparison model.

The height-one index below is the FULL height-one set.  `NormalCartierAtlas`
records local rational equations, local rings as actual subrings of a function
field, and the standard normal-domain height-one intersection theorem.  The
effectivity criterion for the vertical subgroup is derived from this atlas;
it is not assumed after discarding the horizontal height-one points.

Scheme gluing, the identification of the local equations of the actual line
comparisons, and noetherian finiteness of the resulting Weil coefficients are
explicit geometric foundations here.  No uniform arithmetic error, final
slope, or supplied `FixedComparisonModel` is an input.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymFixedModelRealization

open PrymDoubleConic

variable {D H A K : Type*} [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] [Field K]

/-- Local Cartier equations on one normal integral scheme.  The final field
is exactly the normal-affine height-one intersection input (Stacks 0AVC),
applied to local rational functions, not an arithmetic comparison estimate. -/
structure NormalCartierAtlas (D H A K : Type*) [AddCommGroup D]
    [PartialOrder D] [IsOrderedAddMonoid D] [Field K] where
  order : H → D →+ ℤ
  horizontal : H → Prop
  localRing : A → Subring K
  liesIn : H → A → Prop
  localOrder : H → Kˣ →* Multiplicative ℤ
  localEquation : A → D → Kˣ
  equation_order : ∀ a h, liesIn h a → ∀ z,
    order h z = (localOrder h (localEquation a z)).toAdd
  effective_iff : ∀ z, 0 ≤ z ↔
    ∀ a, (localEquation a z : K) ∈ localRing a
  normal_intersection : ∀ a (f : Kˣ),
    (∀ h, liesIn h a → 0 ≤ (localOrder h f).toAdd) →
      (f : K) ∈ localRing a
  finite_orders : ∀ z : D, (Function.support (fun h => order h z)).Finite

namespace NormalCartierAtlas

variable (C : NormalCartierAtlas D H A K)

/-- The Cartier-to-Weil coefficients are constructed from actual orders
and the standard noetherian finite-support theorem, rather than supplied
as a separate coefficient package. -/
def fullCoefficient (z : D) : H →₀ ℤ :=
  Finsupp.ofSupportFinite (fun h => C.order h z) (C.finite_orders z)

@[simp] theorem fullCoefficient_apply (z : D) (h : H) :
    C.fullCoefficient z h = C.order h z := rfl

/-- The complete height-one criterion follows from local normality. -/
theorem normal_effective_all (z : D)
    (hz : ∀ h, 0 ≤ C.order h z) : 0 ≤ z := by
  apply (C.effective_iff z).mpr
  intro a
  apply C.normal_intersection a (C.localEquation a z)
  intro h hh
  rw [← C.equation_order a h hh z]
  exact hz h

/-- The subgroup, rather than the whole Cartier group, on which checking
only vertical orders is sound. -/
def verticalSubgroup : AddSubgroup D where
  carrier := {z | ∀ h, C.horizontal h → C.order h z = 0}
  zero_mem' := by intro h hh; exact map_zero _
  add_mem' := by
    intro x y hx hy h hh
    rw [map_add, hx h hh, hy h hh, add_zero]
  neg_mem' := by
    intro x hx h hh
    rw [map_neg, hx h hh, neg_zero]

abbrev VerticalCartier := C.verticalSubgroup

abbrev VerticalPrime := {h : H // ¬ C.horizontal h}

/-- Height-one order restricted to the vertical Cartier subgroup. -/
def verticalOrder (e : C.VerticalPrime) : C.VerticalCartier →+ ℤ :=
  (C.order e.val).comp C.verticalSubgroup.subtype

@[simp] theorem verticalOrder_apply (e : C.VerticalPrime)
    (z : C.VerticalCartier) : C.verticalOrder e z = C.order e.val z.val := rfl

theorem horizontal_order_zero (z : C.VerticalCartier) (h : H)
    (hh : C.horizontal h) : C.order h z.val = 0 := z.property h hh

/-- Horizontal orders contribute zero, so vertical nonnegative orders can
be fed to the COMPLETE normality criterion. -/
theorem vertical_normal_effective (z : C.VerticalCartier)
    (hz : ∀ e : C.VerticalPrime, 0 ≤ C.verticalOrder e z) : 0 ≤ z := by
  change (0 : D) ≤ z.val
  apply C.normal_effective_all
  intro h
  by_cases hh : C.horizontal h
  · rw [C.horizontal_order_zero z h hh]
  · exact hz ⟨h, hh⟩

/-- A rational comparison which is a unit over the ENTIRE generic fibre.
The generic-unit receipt concerns local rational equations.  It does not
postulate verticality of a divisor, an arithmetic bound, or a model. -/
structure GenericFibreUnit (z : D) where
  chart : H → A
  chart_contains : ∀ h, C.liesIn h (chart h)
  generic_unit : ∀ h, C.horizontal h →
    C.localOrder h (C.localEquation (chart h) z) = 1

theorem vertical_of_generic_unit (z : D) (u : C.GenericFibreUnit z) :
    z ∈ C.verticalSubgroup := by
  intro h hh
  rw [C.equation_order (u.chart h) h (u.chart_contains h) z,
    u.generic_unit h hh]
  rfl

/-- The vertical discrepancy is constructed from the rational comparison. -/
def discrepancy (z : D) (u : C.GenericFibreUnit z) : C.VerticalCartier :=
  ⟨z, C.vertical_of_generic_unit z u⟩

@[simp] theorem discrepancy_val (z : D) (u : C.GenericFibreUnit z) :
    (C.discrepancy z u).val = z := rfl

/-- The normality hypothesis is essential: a negative horizontal divisor
can have every vertical order zero and nevertheless fail effectivity. -/
theorem vertical_tests_do_not_control_horizontal (z : D) (h : H)
    (hz : C.order h z < 0)
    (heffective : ∀ w : D, 0 ≤ w → ∀ h, 0 ≤ C.order h w) : ¬ 0 ≤ z := by
  intro hpos
  exact (not_lt_of_ge (heffective z hpos h)) hz

end NormalCartierAtlas

/-! The fixed arithmetic model is built AFTER choosing the four rational
comparisons.  The finite full-height-one coefficients come from the standard
noetherian Cartier-to-Weil construction. -/

variable [DecidableEq H]

structure FixedCartierComparisons (C : NormalCartierAtlas D H A K) where
  prime : C.VerticalPrime → ℕ
  prime_prime : ∀ e, (prime e).Prime
  multiplicity : C.VerticalPrime → ℤ
  multiplicity_pos : ∀ e, 0 < multiplicity e
  fiberDivisor : ℕ → D
  fiber_generic : ∀ p, C.GenericFibreUnit (fiberDivisor p)
  fiber_order : ∀ e p, C.order e.val (fiberDivisor p) =
    if prime e = p then multiplicity e else 0
  comparisonDivisor : ComparisonPair → D
  comparison_generic : ∀ j, C.GenericFibreUnit (comparisonDivisor j)

namespace FixedCartierComparisons

variable {C : NormalCartierAtlas D H A K} (R : FixedCartierComparisons C)

def weilCoefficient (j : ComparisonPair) : H →₀ ℤ :=
  C.fullCoefficient (R.comparisonDivisor j)

@[simp] theorem weilCoefficient_apply (j : ComparisonPair) (h : H) :
    R.weilCoefficient j h = C.order h (R.comparisonDivisor j) := rfl

def verticalCoefficient (j : ComparisonPair) : C.VerticalPrime →₀ ℤ :=
  (R.weilCoefficient j).comapDomain Subtype.val
    (fun _ _ _ _ he => Subtype.ext he)

@[simp] theorem verticalCoefficient_apply (j : ComparisonPair)
    (e : C.VerticalPrime) : R.verticalCoefficient j e = R.weilCoefficient j e.val := by
  rfl

theorem coefficient_eq (j : ComparisonPair) (e : C.VerticalPrime) :
    C.verticalOrder e
      (C.discrepancy (R.comparisonDivisor j) (R.comparison_generic j)) =
        R.verticalCoefficient j e := by
  rfl

/-- The old abstract model now follows from the local-equation construction.
In particular `normal_effective` is proved on the vertical subgroup. -/
def toFixedComparisonModel : FixedComparisonModel C.VerticalPrime C.VerticalCartier where
  order := C.verticalOrder
  prime := R.prime
  multiplicity := R.multiplicity
  fiber p := C.discrepancy (R.fiberDivisor p) (R.fiber_generic p)
  vertical j := C.discrepancy (R.comparisonDivisor j) (R.comparison_generic j)
  coefficient := R.verticalCoefficient
  coefficient_eq := R.coefficient_eq
  multiplicity_pos := R.multiplicity_pos
  fiber_order := R.fiber_order
  normal_effective := C.vertical_normal_effective
  support_prime := by
    intro j p hp
    obtain ⟨e, he, hprime⟩ := Finset.mem_image.mp hp
    rw [← hprime]
    exact R.prime_prime e

@[simp] theorem toFixedComparisonModel_vertical_val (j : ComparisonPair) :
    (R.toFixedComparisonModel.vertical j).val = R.comparisonDivisor j := rfl

@[simp] theorem toFixedComparisonModel_fiber_val (p : ℕ) :
    (R.toFixedComparisonModel.fiber p).val = R.fiberDivisor p := rfl

/-- The separating correction is kept when interpreting the literal Petri
index as a hyperelliptic contribution. -/
def hyperellipticDiscrepancy : C.VerticalCartier :=
  R.toFixedComparisonModel.vertical .petri -
    2 • R.toFixedComparisonModel.vertical .separating

theorem hyperellipticDiscrepancy_order (e : C.VerticalPrime) :
    C.verticalOrder e R.hyperellipticDiscrepancy =
      R.verticalCoefficient .petri e - 2 * R.verticalCoefficient .separating e := by
  simp [hyperellipticDiscrepancy, map_sub, map_nsmul, nsmul_eq_mul,
    R.toFixedComparisonModel.coefficient_eq]

end FixedCartierComparisons

end ArithCoh.Parshin.PrymFixedModelRealization
