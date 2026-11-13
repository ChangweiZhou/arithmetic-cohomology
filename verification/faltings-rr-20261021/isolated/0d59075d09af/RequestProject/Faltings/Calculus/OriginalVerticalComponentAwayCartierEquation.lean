module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAwayUnitIdeal

/-! The unchanged off-support regular unit equation from the pinned
OriginalVerticalComponentAwayLineFrame source. Its unused legacy ideal-module
frame declaration is deliberately outside this native equation module.
Verification status is recorded in the accompanying focused receipt. -/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The exact original vertical ideal meets the existing
IsInvertible local-equation specification away from the true
component. Its equation is the regular UNIT, not a supplied
Cartier parameter. -/
theorem originalVerticalComponent_away_hasCartierEquation
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (y : C.X) (hy : y ∉ closure ({x.1} : Set C.X)) :
    let i := originalVerticalComponentImmersion C x v hx
    ∃ (U : C.X.affineOpens) (r : Γ(C.X,U)),
      y ∈ C.X.basicOpen r ∧
      ∃ g ∈ nonZeroDivisors Γ(C.X,C.X.affineBasicOpen r),
        i.ker.ideal (C.X.affineBasicOpen r) = Ideal.span {g} := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨U,hU,hyU,hTop⟩ :=
    originalVerticalComponent_away_exists_affineUnitIdeal C x v hx y hy
  let V : C.X.affineOpens := ⟨U,hU⟩
  have hV : C.X.affineBasicOpen (1 : Γ(C.X,V)) = V := by
    apply Subtype.ext
    exact C.X.basicOpen_one
  refine ⟨V,1,?_,1,one_mem _,?_⟩
  · simpa only [Scheme.basicOpen_one] using hyU
  · rw [hV]
    simpa only [Ideal.span_singleton_one] using hTop

end ArithCoh.Faltings.Calculus
