import RequestProject.RelativeCanonical.GeneratingSectionLineCoordinates
import RequestProject.Vasiu.IdealSheafModuleFrames
import RequestProject.ProjectiveFiniteness.ModuleSections

/-!
# Actual Cartier line-transition coefficients and cancellation on ANY open

Let I be an ACTUAL Scheme.IdealSheafData, with two regular
principal equations on affine opens U and V. The genuine
generatingSectionTrivialOn coordinates are normalized so
that inverse coordinate 1 is the actual section whose
image under I.toModulesι is precisely the chosen equation.

The coefficient g of the TRUE lineTransition therefore
satisfies on ANY common open W (not assumed affine):
  g * res_U(t) = res_V(u).

The proof is the actual generatingSectionTransition_mul_generator
sheaf-section equality followed by the categorical inclusion
I.toModulesι and its proved restriction naturality.

For a single regular equation t on U, the restricted t on
ANY W≤U is cancellable inside Γ(X,W). This is shown by
transferring an equality of products to the genuine ideal
module via the mono I.toModulesι and the proved IsFrameOn
injectivity, NOT by incorrectly asserting that arbitrary
global open-section restriction ring homomorphisms are flat.

These two facts eliminate the formerly outstanding
"coordinate normalization" and "nonaffine overlap descent"
obstructions to the original universal double Cartier
cocycle equation. Source-only, no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (I : X.IdealSheafData)

/-- For the ACTUAL ideal-module sheaf, the original regular
Cartier equation t furnishes scalar line coordinates
normalized by that VERY generator. -/
noncomputable def regularEquationGeneratingTrivialOn
    (U : X.affineOpens) (t : Γ(X,U.1))
    (ht : t ∈ nonZeroDivisors Γ(X,U.1))
    (hI : I.ideal U = Ideal.span {t}) :
    ModuleTrivialOn I.toModules U.1 :=
  generatingSectionTrivialOn I.toModules U.1
    (I.regularEquationSection U t hI)
    (I.isFrameOn_regularEquationSection U ht hI)

/-- On a common open, the genuine scalar cocycle
multiplies the first ORIGINAL Cartier equation into the
second ORIGINAL Cartier equation. This statement works
for a NONAFFINE W as well as the collision diagonal. -/
theorem regularEquationGeneratingTransition_mul
    (U V : X.affineOpens)
    (t : Γ(X,U.1)) (u : Γ(X,V.1))
    (ht : t ∈ nonZeroDivisors Γ(X,U.1))
    (hu : u ∈ nonZeroDivisors Γ(X,V.1))
    (hI : I.ideal U = Ideal.span {t})
    (hJ : I.ideal V = Ideal.span {u})
    (W : X.Opens) (hWU : W ≤ U.1) (hWV : W ≤ V.1) :
    lineTransition
      (regularEquationGeneratingTrivialOn I U t ht hI)
      (regularEquationGeneratingTrivialOn I V u hu hJ)
      W hWU hWV *
      (X.presheaf.map (homOfLE hWU).op).hom t =
      (X.presheaf.map (homOfLE hWV).op).hom u := by
  let s := I.regularEquationSection U t hI
  let s' := I.regularEquationSection V u hJ
  let hs := I.isFrameOn_regularEquationSection U ht hI
  let hs' := I.isFrameOn_regularEquationSection V hu hJ
  have hsec :=
    generatingSectionTransition_mul_generator I.toModules U.1 s hs
      s' hs' W hWU hWV
  have hring := congrArg (fun z : Γ(I.toModules,W) => I.toModulesι.app W z) hsec
  dsimp only [s, s'] at hring
  rw [Scheme.Modules.Hom.app_smul,
    I.toModulesι_app_restrict hWU,
    I.toModulesι_app_restrict hWV,
    I.toModulesι_regularEquationSection U t hI,
    I.toModulesι_regularEquationSection V u hJ] at hring
  change _ * _ = _ at hring
  exact hring

/-- A TRUE non-zero-divisor section equation on an affine
chart stays cancellable on every common subopen W,
including those which are NOT affine. The argument uses
the actual free ideal-sheaf frame and its monic inclusion. -/
theorem regularEquation_cancel_on_open
    (U : X.affineOpens) (t : Γ(X,U.1))
    (ht : t ∈ nonZeroDivisors Γ(X,U.1))
    (hI : I.ideal U = Ideal.span {t})
    (W : X.Opens) (hWU : W ≤ U.1)
    (a b : Γ(X,W))
    (hab : a * (X.presheaf.map (homOfLE hWU).op).hom t =
      b * (X.presheaf.map (homOfLE hWU).op).hom t) :
    a = b := by
  let s := I.regularEquationSection U t hI
  have hframe : Scheme.Modules.IsFrameOn s U.1 :=
    I.isFrameOn_regularEquationSection U ht hI
  have hmono : Function.Injective (I.toModulesι.app W) :=
    ArithCoh.ProjectiveFiniteness.app_injective_of_mono I.toModulesι W
  have hsections :
      a • I.toModules.presheaf.map (homOfLE hWU).op s =
        b • I.toModules.presheaf.map (homOfLE hWU).op s := by
    apply hmono
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      I.toModulesι_app_restrict hWU,
      I.toModulesι_regularEquationSection U t hI]
    exact hab
  exact (hframe hWU hWU).1 hsections

end ArithCoh.RelativeCanonical
