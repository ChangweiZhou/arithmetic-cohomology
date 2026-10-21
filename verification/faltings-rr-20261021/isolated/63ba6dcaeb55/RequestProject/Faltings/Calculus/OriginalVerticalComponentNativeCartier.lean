module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNonzeroAffineIdeal
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAwayCartierEquation

/-! Native regular equations for the original component kernel ideal.
The support/complement construction is retained from the pinned GlobalCartier
source. The conclusion states the actual local nonzerodivisor equations
explicitly using current Mathlib ideal data, without a legacy custom predicate
or ideal-module API. Verification status is recorded in the focused receipt. -/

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
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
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

/-- Regular local equations for the ORIGINAL vertical height-one
component. Every point is covered by either the native on-component
regular principal equation or the actual off-component unit equation.
No equation, invertible ideal, line frame, or determinant relation
is supplied as a separate hypothesis. -/
theorem originalRegularModel_componentIdeal_regularLocalEquations
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    let i := originalVerticalComponentImmersion C x v hx
    ∀ y : C.X, ∃ (U : C.X.affineOpens) (r : Γ(C.X,U)),
      y ∈ C.X.basicOpen r ∧
      ∃ t ∈ nonZeroDivisors Γ(C.X,C.X.affineBasicOpen r),
        i.ker.ideal (C.X.affineBasicOpen r) = Ideal.span {t} := by
  dsimp only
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

end ArithCoh.Faltings.Calculus
