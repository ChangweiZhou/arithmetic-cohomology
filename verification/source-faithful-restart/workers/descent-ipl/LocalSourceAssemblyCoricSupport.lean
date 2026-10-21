import ActualOriginalAllLogDiagramVerticesCoric
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Roots

/-!
# Number-field-defined finite support of original global core functions

The coefficient map is the ORIGINAL closureValue D w at the selected place.
Numerator and denominator come from the SAME descended core function and its
specified genuine coarse coordinate. Every finite zero/pole of their actual
scalar base change is algebraic over Q; the finite support generates an actual
number field INSIDE that original PadicAlgCl. Its support is invariant under
the original local GK action, which fixes the original global coefficients.

This is a derived local coric prerequisite, not a definition declaring arbitrary
local functions coric. No total evaluation of a function field is used. Matching
this scalar-coordinate expression to the actual localized core coordinate and
all critical/stabilizer conditions remains a separate source base-change step.
UNVERIFIED draft; no compiler launched by this owner.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoricSupport

open NumberField Polynomial IntermediateField
open ActualGaloisUnits ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoric

section Coefficients

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace (WholeField D))
local notation "Ω" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

/-- Literal scalar base change by the retained selected-place embedding. -/
def polynomialAt (P : Polynomial (WholeField D)) : Polynomial Ω :=
  P.map (closureValue D w)

/-- The algebra structure is the SAME original global coefficient embedding. -/
private abbrev coefficientAlgebra : Algebra (WholeField D) Ω :=
  (closureValue D w).toAlgebra

/-- A root of a genuine global polynomial remains algebraic over Q at the
actual p-adic place. This is false for arbitrary p-adic coefficients. -/
theorem root_algebraic (P : Polynomial (WholeField D)) (hP : P ≠ 0)
    (x : Ω) (hx : (polynomialAt D w P).IsRoot x) : IsAlgebraic ℚ x := by
  letI : Algebra (WholeField D) Ω := coefficientAlgebra D w
  letI : IsScalarTower ℚ (WholeField D) Ω :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      change (a : Ω) = closureValue D w (a : WholeField D)
      rw [map_ratCast])
  letI : Algebra.IsAlgebraic ℚ (WholeField D) := NumberField.isAlgebraic _
  have ha : IsAlgebraic (WholeField D) x := by
    refine ⟨P, hP, ?_⟩
    rw [Polynomial.aeval_def]
    change P.eval₂ (closureValue D w) x = 0
    change (P.map (closureValue D w)).eval x = 0 at hx
    rw [Polynomial.eval_map] at hx
    exact hx
  exact ha.restrictScalars (R := ℚ)

/-- The actual local GK fixes every original global coefficient. -/
theorem polynomialAt_galois
    (sigma : GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w)) (P : Polynomial (WholeField D)) :
    (polynomialAt D w P).map sigma.toRingHom = polynomialAt D w P := by
  have he : sigma.toRingHom.comp (closureValue D w) = closureValue D w := by
    ext a
    exact closureValue_fixed D w sigma a
  simp only [polynomialAt, Polynomial.map_map, he]

/-- Finite geometric roots are transported by the original field action,
not by an independently imposed trivial action on a replacement support. -/
theorem root_galois
    (sigma : GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w))
    (P : Polynomial (WholeField D)) {x : Ω}
    (hx : x ∈ (polynomialAt D w P).roots) :
    sigma x ∈ (polynomialAt D w P).roots := by
  apply (Polynomial.mem_roots (Polynomial.ne_zero_of_mem_roots hx)).mpr
  have hr := (Polynomial.isRoot_of_mem_roots hx).map (f := sigma.toRingHom)
  rw [polynomialAt_galois] at hr
  exact hr

end Coefficients

section OriginalCore

variable (h27 : AffOrbicurve.CanLift27.{u})
  (D : Iut.SourceFaithful.ThetaData h27) (S : CoreDescent h27 D)
  (c : CoarseCoordinate h27 D S) (w : FinitePlace (WholeField D))
local notation "Ω" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

/-- The actual numerator and denominator of the SAME global core function. -/
def numeratorAt (f : CoreFunctions h27 D S) : Polynomial Ω :=
  polynomialAt D w (rationalCoordinate h27 D S c f).num

def denominatorAt (f : CoreFunctions h27 D S) : Polynomial Ω :=
  polynomialAt D w (rationalCoordinate h27 D S c f).denom

/-- Finite support, retaining all geometric roots rather than selected labels.
It represents finite zeros/poles for nonzero f; the missing cusp is separate. -/
def finiteDivisorSupport (f : CoreFunctions h27 D S) : Finset Ω :=
  (numeratorAt h27 D S c w f).roots.toFinset ∪
    (denominatorAt h27 D S c w f).roots.toFinset

/-- The literal support is exactly the finite numerator/denominator zero set
of the actual scalar-base-changed nonzero rational function. -/
theorem mem_finiteDivisorSupport (f : CoreFunctions h27 D S) (hf : f ≠ 0) (x : Ω) :
    x ∈ finiteDivisorSupport h27 D S c w f ↔
      (numeratorAt h27 D S c w f).eval x = 0 ∨
        (denominatorAt h27 D S c w f).eval x = 0 := by
  have hf' : rationalCoordinate h27 D S c f ≠ 0 := by
    intro hz
    apply hf
    apply (rationalCoordinate h27 D S c).injective
    simpa only [map_zero] using hz
  have hn : (rationalCoordinate h27 D S c f).num ≠ 0 := RatFunc.num_ne_zero hf'
  have hd := (rationalCoordinate h27 D S c f).denom_ne_zero
  have hn' : numeratorAt h27 D S c w f ≠ 0 :=
    (Polynomial.map_ne_zero_iff (closureValue D w).injective).mpr hn
  have hd' : denominatorAt h27 D S c w f ≠ 0 :=
    (Polynomial.map_ne_zero_iff (closureValue D w).injective).mpr hd
  simp only [finiteDivisorSupport, Finset.mem_union, Multiset.mem_toFinset,
    Polynomial.mem_roots hn', Polynomial.mem_roots hd', Polynomial.IsRoot.def]

/-- Scalar extension does not create a common zero/pole: the actual global
numerator/denominator remain coprime under the retained coefficient map. -/
theorem no_common_zero (f : CoreFunctions h27 D S) (x : Ω) :
    ¬ ((numeratorAt h27 D S c w f).eval x = 0 ∧
      (denominatorAt h27 D S c w f).eval x = 0) := by
  intro hx
  have hc : IsCoprime (numeratorAt h27 D S c w f)
      (denominatorAt h27 D S c w f) :=
    (RatFunc.isCoprime_num_denom (rationalCoordinate h27 D S c f)).map
      (Polynomial.mapRingHom (closureValue D w))
  have he := hc.map (Polynomial.evalRingHom x)
  change IsCoprime ((numeratorAt h27 D S c w f).eval x)
    ((denominatorAt h27 D S c w f).eval x) at he
  rw [hx.1, hx.2] at he
  exact not_isCoprime_zero_zero he

/-- The global-source coefficient condition forces every local support point
to be a genuine algebraic number, not an arbitrary p-adic point. -/
theorem support_algebraic (f : CoreFunctions h27 D S) {x : Ω}
    (hx : x ∈ finiteDivisorSupport h27 D S c w f) : IsAlgebraic ℚ x := by
  rcases Finset.mem_union.mp hx with hx | hx
  · have hr := Multiset.mem_toFinset.mp hx
    apply root_algebraic D w (rationalCoordinate h27 D S c f).num ?_ x
      (Polynomial.isRoot_of_mem_roots hr)
    intro hz
    exact (Polynomial.ne_zero_of_mem_roots hr) (by simp [numeratorAt, polynomialAt, hz])
  · have hr := Multiset.mem_toFinset.mp hx
    apply root_algebraic D w (rationalCoordinate h27 D S c f).denom ?_ x
      (Polynomial.isRoot_of_mem_roots hr)
    intro hz
    exact (Polynomial.ne_zero_of_mem_roots hr) (by simp [denominatorAt, polynomialAt, hz])

/-- A number field inside the ORIGINAL local closure, generated by the actual
finite support. No copied field or arbitrary coric subset is introduced. -/
def supportField (f : CoreFunctions h27 D S) : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ (finiteDivisorSupport h27 D S c w f : Set Ω)

theorem supportField_finite (f : CoreFunctions h27 D S) :
    FiniteDimensional ℚ (supportField h27 D S c w f) := by
  letI := (finiteDivisorSupport h27 D S c w f).finite_toSet.fintype
  exact IntermediateField.finiteDimensional_adjoin
    (fun x hx => (support_algebraic h27 D S c w f hx).isIntegral)

theorem supportField_numberField (f : CoreFunctions h27 D S) :
    NumberField (supportField h27 D S c w f) where
  to_charZero := inferInstance
  to_finiteDimensional := supportField_finite h27 D S c w f

theorem support_mem_field (f : CoreFunctions h27 D S) {x : Ω}
    (hx : x ∈ finiteDivisorSupport h27 D S c w f) :
    x ∈ supportField h27 D S c w f :=
  IntermediateField.subset_adjoin ℚ _ hx

/-- The SAME actual finite support is preserved by original local GK. -/
theorem support_galois
    (sigma : GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w))
    (f : CoreFunctions h27 D S) {x : Ω}
    (hx : x ∈ finiteDivisorSupport h27 D S c w f) :
    sigma x ∈ finiteDivisorSupport h27 D S c w f := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      (root_galois D w sigma _ (Multiset.mem_toFinset.mp hx)))
  · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      (root_galois D w sigma _ (Multiset.mem_toFinset.mp hx)))

/-- Exact invariance, with the inverse direction derived from the SAME actual
field automorphism rather than assumed as a separate set correspondence. -/
theorem support_galois_iff
    (sigma : GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w))
    (f : CoreFunctions h27 D S) (x : Ω) :
    sigma x ∈ finiteDivisorSupport h27 D S c w f ↔
      x ∈ finiteDivisorSupport h27 D S c w f := by
  constructor
  · intro hx
    have h := support_galois h27 D S c w sigma.symm f hx
    simpa only [sigma.symm_apply_apply] using h
  · exact support_galois h27 D S c w sigma f

end OriginalCore
end Iut.SourceFaithful.LocalSourceAssemblyCoricSupport

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.root_algebraic
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.mem_finiteDivisorSupport
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.supportField_numberField
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.support_mem_field
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.support_galois

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.support_galois_iff

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricSupport.no_common_zero
