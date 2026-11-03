import RequestProject.Deligne.CBunFrameNaturality

/-! Explicit identity transport on unchanged determinant carriers when local
frames change. These maps prevent large implicit carrier conversions in the
full normalized cube square; no geometric comparison is supplied as a premise. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
namespace CBun

def frameLam (B : CBun R A0 A1) (f : B.ChartFrames) : B.lam ≃ₗ[R] (B.reframe f).lam :=
  LinearEquiv.refl R _

end CBun

def pairReframe (O L M LM : CBun R A0 A1)
    (fO : O.ChartFrames) (fL : L.ChartFrames) (fM : M.ChartFrames) (fLM : LM.ChartFrames) :
    pairDet O L M LM ≃ₗ[R] pairDet (O.reframe fO) (L.reframe fL) (M.reframe fM) (LM.reframe fLM) :=
  LinearEquiv.arrowCongr (TensorProduct.congr (L.frameLam fL) (M.frameLam fM))
    (TensorProduct.congr (LM.frameLam fLM) (O.frameLam fO))

lemma pairReframe_eq_refl (O L M LM : CBun R A0 A1)
    (fO : O.ChartFrames) (fL : L.ChartFrames) (fM : M.ChartFrames) (fLM : LM.ChartFrames) :
    pairReframe O L M LM fO fL fM fLM = LinearEquiv.refl R (pairDet O L M LM) := by
  unfold pairReframe CBun.frameLam
  simp only [TensorProduct.congr_refl_refl]
  rfl

variable (E : EffDiv R A0)

lemma pairCubeRightNP_frameTransport (O a OE aE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (fO : O.ChartFrames) (fa : a.ChartFrames) (fOE : OE.ChartFrames) (faE : aE.ChartFrames) :
    (pairReframe O a OE aE fO fa fOE faE).trans
      (pairCubeRightNP E (O.reframe fO) (a.reframe fa) (OE.reframe fOE) (aE.reframe faE)
        (hO.reframe fOE fO) (ha.reframe faE fa)) = pairCubeRightNP E O a OE aE hO ha := by
  rw [pairReframe_eq_refl, LinearEquiv.refl_trans, pairCubeRightNP_reframe]

lemma divStepNP_frameTransport {B B' : CBun R A0 A1} (h : IsTwist E B B')
    (f : B.ChartFrames) (f' : B'.ChartFrames) (x : B.lam) :
    divStepNP E (h.reframe f f') (B.frameLam f x) =
      TensorProduct.congr (B'.frameLam f') (LinearEquiv.refl R _) (divStepNP E h x) := by
  change divStepNP E h x = TensorProduct.congr (LinearEquiv.refl R B'.lam)
    (LinearEquiv.refl R _) (divStepNP E h x)
  simp only [TensorProduct.congr_refl_refl, LinearEquiv.refl_apply]

attribute [local irreducible] CBun.lam

lemma pairCubeLeftNP_frameTransport (O a b ab bE abE : CBun R A0 A1)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (fO : O.ChartFrames) (fa : a.ChartFrames) (fb : b.ChartFrames) (fab : ab.ChartFrames)
    (fbE : bE.ChartFrames) (fabE : abE.ChartFrames) :
    (pairReframe O a bE abE fO fa fbE fabE).trans
      (pairCubeLeftNP E (O.reframe fO) (a.reframe fa) (b.reframe fb) (ab.reframe fab)
        (bE.reframe fbE) (abE.reframe fabE) (hb.reframe fbE fb) (hab.reframe fabE fab)) =
    (pairCubeLeftNP E O a b ab bE abE hb hab).trans
      (TensorProduct.congr (pairReframe O a b ab fO fa fb fab) (LinearEquiv.refl R _)) := by
  apply LinearEquiv.ext
  intro F
  simp only [LinearEquiv.trans_apply]
  unfold pairCubeLeftNP pairReframe
  exact cubeLeft_natural (R := R)
    (La := a.lam) (Lb := b.lam) (Lab := ab.lam) (LO := O.lam)
    (LbE := bE.lam) (LabE := abE.lam)
    (La' := (a.reframe fa).lam) (Lb' := (b.reframe fb).lam)
    (Lab' := (ab.reframe fab).lam) (LO' := (O.reframe fO).lam)
    (LbE' := (bE.reframe fbE).lam) (LabE' := (abE.reframe fabE).lam)
    (X := ⋀[R]^E.deg (A0 ⧸ Ideal.span {E.f})) (Nb := NP E bE) (Nab := NP E abE)
    (a.frameLam fa) (b.frameLam fb) (ab.frameLam fab) (O.frameLam fO)
    (bE.frameLam fbE) (abE.frameLam fabE) (divStepNP E hb) (divStepNP E hab)
    (divStepNP E (hb.reframe fbE fb)) (divStepNP E (hab.reframe fabE fab))
    (divStepNP_frameTransport E hb fbE fb) (divStepNP_frameTransport E hab fabE fab) F

end ArithCoh.Deligne
