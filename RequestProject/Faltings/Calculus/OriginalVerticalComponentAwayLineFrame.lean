module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentAwayUnitIdeal
public import RequestProject.Archimedean.SmoothSectionIdealFrames

/-!
# Genuine original vertical Cartier frames away from the component

The original component's actual closed immersion kernel is the unit ideal
off its support.  The existing Vasiu regular-principal ideal sheaf frame
and SectionFrameRestrictionUnitIso constructions therefore produce an
actual sheaf frame, on the ORIGINAL surface, with the original unit
inclusion (rather than just a ring-theoretic locally free model).

This discharges the off-support half of the vertical Cartier atlas.
On-support basic-open frames remain a separate compatibility step.

Source-level proof, uncompiled.
-/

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

/-- The original ideal-module sheaf, not only the ring ideal, has
its canonical unit frame on a genuine basic open around any point
outside the original vertical component. -/
theorem originalVerticalComponent_away_hasSheafLineFrame
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (y : C.X) (hy : y ∉ closure ({x.1} : Set C.X)) :
    let i := originalVerticalComponentImmersion C x v hx
    ∃ (W : C.X.Opens), y ∈ W ∧
      Nonempty ((i.ker.toModules).restrict W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨U,r,hyr,g,hg,hI⟩ :=
    originalVerticalComponent_away_hasCartierEquation C x v hx y hy
  let W : C.X.Opens := C.X.basicOpen r
  let A : C.X.affineOpens := C.X.affineBasicOpen r
  let s := i.ker.regularEquationSection A g hI
  have hs : Scheme.Modules.IsFrameOn s W :=
    i.ker.isFrameOn_regularEquationSection A hg hI
  exact ⟨W,hyr,
    ⟨ArithCoh.RelativeCanonical.sectionFrameRestrictionUnitIso
      i.ker.toModules W s hs⟩⟩

end ArithCoh.Faltings.Calculus
