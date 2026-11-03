module

public import RequestProject.DRR.HorizontalIteration.TensorCancellation
public import RequestProject.DRR.Divisor.CurveInsertionMaps

/-!
# Order interchange of two original Cartier kernel twists

For original finite-flat effective relative Cartier divisors E,F on the
projective-flat curve and a genuine line module N, construct an ACTUAL
sheaf isomorphism

    N(-F)(-E) ≅ N(-E)(-F)

by passing through the already-constructed geometric tensor description
I_E ⊗ I_F ⊗ N, commuting the two immersion-ideal factors, and returning
to the opposite kernel twist. No equality of Picard classes is substituted
for the sheaf map; both genuine chart tensor maps and their inverse are used.

This is the needed *source-sheaf* component of the exchange square for
two actual nonacyclic S6 insertion maps. The determinant sign, quotient
filtration comparison and entire insertion-map exchange square are NOT
proved here and must not be inferred from this object isomorphism.
This is an uncompiled Lean source candidate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Canonical *sheaf-level* interchange of the two actual Cartier kernels
of N, mediated by the honest ideal-tensor descriptions in both orders. -/
def doubleTwistDownCommutes (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    twistDown E.ι (twistDown F.ι N) ≅
      twistDown F.ι (twistDown E.ι N) := by
  let O : C.X.Modules := SheafOfModules.unit C.X.ringCatSheaf
  let IE : C.X.Modules := twistDown E.ι O
  let IF : C.X.Modules := twistDown F.ι O
  have hIE : LocallyRankOne IE := locallyRankOne_twistDownUnit E
  have hIF : LocallyRankOne IF := locallyRankOne_twistDownUnit F
  have hNF : LocallyRankOne (twistDown F.ι N) :=
    locallyRankOne_twistDown F.ι N F.cartier hN
  have hNE : LocallyRankOne (twistDown E.ι N) :=
    locallyRankOne_twistDown E.ι N E.cartier hN
  exact
    (twistDownTensorIso E.ι (twistDown F.ι N) hNF).symm ≪≫
    sheafTensorIso (Iso.refl IE) (twistDownTensorIso F.ι N hN).symm ≪≫
    (tensorAssocLineIso IE IF N hIE hIF hN).symm ≪≫
    sheafTensorIso (tensorCommLineIso IE IF hIE hIF) (Iso.refl N) ≪≫
    tensorAssocLineIso IF IE N hIF hIE hN ≪≫
    sheafTensorIso (Iso.refl IF) (twistDownTensorIso E.ι N hN) ≪≫
    twistDownTensorIso F.ι (twistDown E.ι N) hNE

end ArithCoh.DRR.Divisor
