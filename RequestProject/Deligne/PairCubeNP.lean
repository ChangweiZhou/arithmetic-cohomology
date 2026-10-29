import RequestProject.Deligne.CubeNaturality
import RequestProject.Deligne.Var2Structure

/-! Deligne7.4.1/9.7 determinant cross-effect assembly on the existing opaque
norm-line carrier NP. Geometric unit/tensor attachment and intrinsic descent
remain separate from these algebraic model-change squares. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  (E : EffDiv R A0)
attribute [local irreducible] CBun.lam

def divStepNP {B B' : CBun R A0 A1} (h : IsTwist E B B') :
    B.lam ≃ₗ[R] B'.lam ⊗[R] ((⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) ⊗[R] NP E B) :=
  divStepN E h

attribute [local irreducible] CBun.remodel divStepN

lemma divStepNP_remodel {B B' : CBun R A0 A1} (h : IsTwist E B B')
    (m : B.Model) (m' : B'.Model) (x : B.lam) :
    divStepNP E (h.remodel m m') (B.remodel m x) =
      TensorProduct.congr (B'.remodel m') (LinearEquiv.refl R _) (divStepNP E h x) :=
  divStepN_remodel E h m m' x

/-- Right cross-effect head with the existing typed norm carriers. -/
def pairCubeRightNP (O a OE aE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a) :
    pairDet O a OE aE ≃ₗ[R] (NP E OE →ₗ[R] NP E aE) :=
  cubeRight (La := a.lam) (LO := O.lam) (LaE := aE.lam) (LOE := OE.lam)
    (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f}))
    (Na := NP E aE) (No := NP E OE) (divStepNP E ha) (divStepNP E hO)

attribute [local irreducible] pairCubeRightNP pairRemodel divStepNP

/-- The actual normalized right head is independent of perfect models;
no geometric pairing/descent conclusion is built into this algebraic square. -/
theorem pairCubeRightNP_remodel (O a OE aE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (mO : O.Model) (ma : a.Model) (mOE : OE.Model) (maE : aE.Model) :
    (pairRemodel O a OE aE mO ma mOE maE).trans
      (pairCubeRightNP E (O.withModel mO) (a.withModel ma) (OE.withModel mOE) (aE.withModel maE)
        (hO.remodel mOE mO) (ha.remodel maE ma)) =
      pairCubeRightNP E O a OE aE hO ha := by
  apply LinearEquiv.ext
  intro F
  simp only [LinearEquiv.trans_apply]
  unfold pairCubeRightNP pairRemodel
  exact cubeRight_natural (R := R)
    (La := a.lam) (LO := O.lam) (LaE := aE.lam) (LOE := OE.lam)
    (La' := (a.withModel ma).lam) (LO' := (O.withModel mO).lam)
    (LaE' := (aE.withModel maE).lam) (LOE' := (OE.withModel mOE).lam)
    (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) (Na := NP E aE) (No := NP E OE)
    (a.remodel ma) (O.remodel mO) (aE.remodel maE) (OE.remodel mOE)
    (divStepNP E ha) (divStepNP E hO)
    (divStepNP E (ha.remodel maE ma)) (divStepNP E (hO.remodel mOE mO))
    (divStepNP_remodel E ha maE ma) (divStepNP_remodel E hO mOE mO) F

end ArithCoh.Deligne
