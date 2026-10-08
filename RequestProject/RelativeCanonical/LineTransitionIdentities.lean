module

public import RequestProject.RelativeCanonical.LineCoordinates

/-! Scalar identities derived from genuine line-sheaf coordinate changes. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

open ArithCoh.Curves

variable {X : Scheme.{0}} {F : X.Modules} {U V T : X.Opens}

/-- Changing a genuine frame to itself gives the unit section. -/
@[simp]
theorem lineTransition_self (A : ModuleTrivialOn F U)
    (W : X.Opens) (hU : W ≤ U) :
    lineTransition A A W hU hU = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The scalar coordinate changes compose in the same order as the coordinates. -/
theorem lineTransition_comp (A : ModuleTrivialOn F U)
    (B : ModuleTrivialOn F V) (D : ModuleTrivialOn F T)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (hT : W ≤ T) :
    lineTransition A B W hU hV * lineTransition B D W hV hT =
      lineTransition A D W hU hT :=
  (lineTransition_apply A B W hU hV ((D.e W hT).symm 1)).symm

/-- The reverse genuine frame change is an explicit multiplicative inverse. -/
theorem lineTransition_mul_reverse (A : ModuleTrivialOn F U)
    (B : ModuleTrivialOn F V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) :
    lineTransition A B W hU hV * lineTransition B A W hV hU = 1 := by
  rw [lineTransition_comp, lineTransition_self]

end ArithCoh.RelativeCanonical
