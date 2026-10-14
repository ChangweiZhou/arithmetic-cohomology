module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNonzeroAffineIdeal
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAwayLineFrame
public import RequestProject.Archimedean.SmoothSectionIdealFrames

/-!
# The SAME original vertical component ideal is effective Cartier

The input is Faltings' literal height-one component C_v, its genuine
closed immersion i into the original arithmetic surface X, and
explicit original regular-integral-model hypotheses.

On the component: earlier exact stalk generators spread to bases
on actual principal localizations. The original ideal SHEAF is
trivialized on the true surface basic open by the over-X square.
The existing inclusion-preserving affine kernel comparison turns
that frame into a principal equation for i.ker; the height-one
prime argument shows that equation is nonzero, hence regular on the
integral affine chart.

Away from the component: i.ker is the unit ideal on original affine
neighborhoods, already proved by the original ideal vanishing-locus
producer.

The outputs are the SAME native i.ker's regular local equations
and its existing IdealSheafData.IsInvertible predicate. This does not
assume any finite-flat horizontal divisor, formal Cartier frame,
projective line bundle, or original vertical arithmetic RR.

SOURCE ONLY: not Lean/Lake/kernel/CI checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- At EVERY point on the actual original component, a principal
basic-open neighborhood of the original surface carries a
NONZERODIVISOR equation generating that component's literal
scheme-theoretic immersion kernel ideal. -/
theorem originalRegularModel_component_onSupportCartierEquation
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (z : originalVerticalComponentScheme C x v hx) :
    let i := originalVerticalComponentImmersion C x v hx
    ∃ (U : C.X.affineOpens) (r : Γ(C.X,U)),
      i z ∈ C.X.basicOpen r ∧
      ∃ t ∈ nonZeroDivisors Γ(C.X,C.X.affineBasicOpen r),
        i.ker.ideal (C.X.affineBasicOpen r) = Ideal.span {t} := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset
    (show i z ∈ (⊤ : C.X.Opens) from trivial)
  obtain ⟨r,hr,⟨b⟩⟩ :=
    originalRegularModel_componentIdeal_existsBasicOpenBasis
      C hregular hdim x v hx U hU z hz
  let W : C.X.Opens := C.X.basicOpen r
  let hW : IsAffineOpen W := hU.basicOpen r
  letI : Nonempty W := ⟨⟨i z,hr⟩⟩
  letI : IsDomain Γ(C.X,W) := inferInstance
  let e := originalVerticalComponent_originalBasicOpenIdealLineFrame
    C x v hx U hU r b
  obtain ⟨t,ht,hEq⟩ :=
    originalImmersionIdeal_regularEquationOfLineFrame i W hW
      (originalVerticalComponent_idealOn_ne_bot_atComponent
        C x v hx z W hW hr) e
  exact ⟨⟨U,hU⟩,r,hr,t,ht,hEq⟩

/-- Effective Cartier invertibility of the ORIGINAL vertical height-one
component. Every point is covered by either the native on-component
regular principal equation or the actual off-component unit equation.
No equation, invertible ideal, line frame, or determinant relation
is supplied as a separate hypothesis. -/
theorem originalRegularModel_componentIdeal_isInvertible
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    (originalVerticalComponentImmersion C x v hx).ker.IsInvertible := by
  intro y
  by_cases hy : y ∈ closure ({x.1} : Set C.X)
  · have hyRange : y ∈ Set.range
        (originalVerticalComponentImmersion C x v hx) := by
      rw [originalVerticalComponentImmersion_range C x v hx]
      exact hy
    obtain ⟨z,hz⟩ := hyRange
    subst y
    exact originalRegularModel_component_onSupportCartierEquation
      C hregular hdim x v hx z
  · exact originalVerticalComponent_away_hasCartierEquation C x v hx y hy

/-- The existing Vasiu/Archimedean regular-equation sheaf theorem,
now applied to the actually constructed original vertical component,
gives a true locally rank-one ideal MODULE SHEAF, including its
nonreduced and bad-reduction locations. -/
theorem originalRegularModel_componentIdeal_toModules_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    LocallyRankOne
      ((originalVerticalComponentImmersion C x v hx).ker.toModules) := by
  exact ArithCoh.Archimedean.invertibleIdeal_toModules_locallyRankOne
    (originalVerticalComponentImmersion C x v hx).ker
    (originalRegularModel_componentIdeal_isInvertible
      C hregular hdim x v hx)

end ArithCoh.Faltings.Calculus
