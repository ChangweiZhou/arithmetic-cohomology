import RequestProject.Deligne.PairCubeNP

/-! Left normalized determinant cross-effect head, required by Deligne7.4.1
and9.7.4–9.7.9. Actual model changes are transported; intrinsic geometric
unit/tensor attachment and descent are separate gates. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  (E : EffDiv R A0)
attribute [local irreducible] CBun.lam

def pairCubeLeftNP (O a b ab bE abE : CBun R A0 A1)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab) :
    pairDet O a bE abE ≃ₗ[R] pairDet O a b ab ⊗[R] (NP E bE →ₗ[R] NP E abE) :=
  cubeLeft (La := a.lam) (Lb := b.lam) (Lab := ab.lam) (LO := O.lam)
    (LbE := bE.lam) (LabE := abE.lam)
    (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f}))
    (Nb := NP E bE) (Nab := NP E abE) (divStepNP E hb) (divStepNP E hab)

attribute [local irreducible] CBun.remodel pairRemodel divStepNP pairCubeLeftNP

theorem pairCubeLeftNP_remodel (O a b ab bE abE : CBun R A0 A1)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (mO : O.Model) (ma : a.Model) (mb : b.Model) (mab : ab.Model)
    (mbE : bE.Model) (mabE : abE.Model) :
    (pairRemodel O a bE abE mO ma mbE mabE).trans
      (pairCubeLeftNP E (O.withModel mO) (a.withModel ma) (b.withModel mb) (ab.withModel mab)
        (bE.withModel mbE) (abE.withModel mabE) (hb.remodel mbE mb) (hab.remodel mabE mab)) =
    (pairCubeLeftNP E O a b ab bE abE hb hab).trans
      (TensorProduct.congr (pairRemodel O a b ab mO ma mb mab) (LinearEquiv.refl R _)) := by
  apply LinearEquiv.ext
  intro F
  simp only [LinearEquiv.trans_apply]
  unfold pairCubeLeftNP pairRemodel
  exact cubeLeft_natural (R := R)
    (La := a.lam) (Lb := b.lam) (Lab := ab.lam) (LO := O.lam)
    (LbE := bE.lam) (LabE := abE.lam)
    (La' := (a.withModel ma).lam) (Lb' := (b.withModel mb).lam)
    (Lab' := (ab.withModel mab).lam) (LO' := (O.withModel mO).lam)
    (LbE' := (bE.withModel mbE).lam) (LabE' := (abE.withModel mabE).lam)
    (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) (Nb := NP E bE) (Nab := NP E abE)
    (a.remodel ma) (b.remodel mb) (ab.remodel mab) (O.remodel mO)
    (bE.remodel mbE) (abE.remodel mabE) (divStepNP E hb) (divStepNP E hab)
    (divStepNP E (hb.remodel mbE mb)) (divStepNP E (hab.remodel mabE mab))
    (divStepNP_remodel E hb mbE mb) (divStepNP_remodel E hab mabE mab) F

end ArithCoh.Deligne
