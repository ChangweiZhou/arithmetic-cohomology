module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentCanonicalInsertion
public import RequestProject.Vasiu.IdealSheafModules
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The original vertical component is its own ideal's native subscheme

Let i : C_v ⟶ X be the ORIGINAL closed immersion built from the genuine
height-one vertical point. Set I := i.ker, its actual IdealSheafData.

There are two prior representations of the same ideal module:
  I.toModules = ker(O_X ⟶ (I.subschemeι)_* O_{I.subscheme})
  immersionIdealSheaf (I.subschemeι)
    = ker(O_X ⟶ (I.subschemeι)_* O_{I.subscheme}).
These are literally the same categorical kernel: no derived affine
identification, auxiliary Cartier hypothesis or noncanonical choice is needed.

The existing Mathlib closed-immersion factorization i.toImage is an
ISOMORPHISM C_v ≅ I.subscheme, and its composite with I.subschemeι is
the very original immersion i. The existing ideal inclusion is likewise
definitionally the immersion ideal inclusion for that native subscheme.

Source candidate only: Lean/Lake and kernel acceptance have not been run.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The exact original component closed immersion is isomorphic, over
the same arithmetic surface, to the closed subscheme defined by
its own native immersion kernel. -/
noncomputable def originalVerticalComponent_nativeSubschemeIso
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    originalVerticalComponentScheme C x v hx ≅
      (originalVerticalComponentImmersion C x v hx).ker.subscheme := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i :=
    originalVerticalComponent_isClosedImmersion C x v hx
  exact asIso i.toImage

/-- Crucial exact map equality: this is an isomorphism over X,
not just an abstract isomorphism between two algebraic curves. -/
theorem originalVerticalComponent_nativeSubschemeIso_comp_immersion
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    (originalVerticalComponent_nativeSubschemeIso C x v hx).hom ≫
      (originalVerticalComponentImmersion C x v hx).ker.subschemeι =
      originalVerticalComponentImmersion C x v hx := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i :=
    originalVerticalComponent_isClosedImmersion C x v hx
  exact i.toImage_imageι

/-- The original ideal-module sheaf and the immersion-ideal sheaf
of its own defining subscheme are IDENTICAL categorical kernels. -/
theorem originalVerticalComponent_nativeIdealModule_eq_immersionIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    I.toModules = immersionIdealSheaf I.subschemeι := by
  rfl

/-- Likewise both original ideal inclusions into O_X are literally
the same kernel morphism, not merely isomorphic objects. -/
theorem originalVerticalComponent_nativeIdealInclusion_eq
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    I.toModulesι = immersionIdealInclusion I.subschemeι := by
  rfl

end ArithCoh.Faltings.Calculus
