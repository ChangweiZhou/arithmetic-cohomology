module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeIdealEquation
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.Faltings.Calculus.ImmersionIdealAffineModule

/-!
# A line frame of the ORIGINAL immersion kernel produces its own ideal equation

The input is a genuine frame of the actual sheaf
  immersionIdealSheaf i = ker(O_Y -> i_* O_X)
on an actual affine open U of Y. The affine section identification
immersionIdealSectionsIso has already been proved with its literal
inclusion, so we transport the standard singleton basis of O(U) into
the ACTUAL ideal RingHom.ker (i.app U).hom.

The first theorem gives an equation for i.ker on U, not a model ideal.
The second additionally shows it is regular when O(U) is a domain and
the true ideal is nonzero. Neither theorem inserts a Cartier frame or
nonzerodivisor as an extra hypothesis.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {X Y : Scheme.{0}} (i : X ⟶ Y)
  (U : Y.Opens) (hU : IsAffineOpen U)

/-- A frame of the actual immersion ideal sheaf yields a singleton
basis of the literal ring-map kernel, and thus preserves the
original ideal inclusion rather than passing through a different line. -/
noncomputable def originalImmersionIdeal_nativeBasisOfLineFrame
    (e : (immersionIdealSheaf i).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Basis Unit Γ(Y,U) (RingHom.ker (i.app U).hom) := by
  let A := lineCoordinatesOfRestrictionIso e
  let m : Γ(Y,U) ≃ₗ[Γ(Y,U)] Γ(immersionIdealSheaf i,U) :=
    (A.e U le_rfl).symm
  let k : Γ(immersionIdealSheaf i,U) ≃ₗ[Γ(Y,U)]
      (RingHom.ker (i.app U).hom) :=
    (immersionIdealSectionsIso i U).toLinearEquiv
  exact (Basis.singleton Unit Γ(Y,U)).map (m.trans k)

/-- With the SAME original immersion and ideal section/inclusion
comparison, local freeness of its ideal sheaf yields a principal
equation for the original scheme-theoretic ideal. -/
theorem originalImmersionIdeal_principalEquationOfLineFrame
    [QuasiCompact i]
    (e : (immersionIdealSheaf i).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ∃ t : Γ(Y,U), i.ker.ideal ⟨U,hU⟩ = Ideal.span {t} := by
  let b := originalImmersionIdeal_nativeBasisOfLineFrame i U e
  let t : Γ(Y,U) := (b () : RingHom.ker (i.app U).hom)
  refine ⟨t, ?_⟩
  rw [Scheme.Hom.ker_apply]
  exact originalNativeIdeal_span_of_unitBasis _ b

/-- The same equation is a genuine NONZERODIVISOR when the original
affine coordinate ring is a domain and the original component
ideal is nonzero. The equation was constructed from the basis of
the original kernel, so no regular element was postulated. -/
theorem originalImmersionIdeal_regularEquationOfLineFrame
    [QuasiCompact i]
    [IsDomain Γ(Y,U)]
    (hne : i.ker.ideal ⟨U,hU⟩ ≠ ⊥)
    (e : (immersionIdealSheaf i).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ∃ t : Γ(Y,U), t ∈ nonZeroDivisors Γ(Y,U) ∧
      i.ker.ideal ⟨U,hU⟩ = Ideal.span {t} := by
  let b := originalImmersionIdeal_nativeBasisOfLineFrame i U e
  have hkernel : RingHom.ker (i.app U).hom ≠ ⊥ := by
    simpa only [Scheme.Hom.ker_apply] using hne
  refine ⟨(b () : RingHom.ker (i.app U).hom),
    originalNativeIdeal_unitBasis_generator_regular _ hkernel b, ?_⟩
  rw [Scheme.Hom.ker_apply]
  exact originalNativeIdeal_span_of_unitBasis _ b

end ArithCoh.Faltings.Calculus
