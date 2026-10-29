import RequestProject.Deligne.CBunFrameTransport

/-! Exact chart-frame invariance of the constructed normalized7.4.1 cube on
fixed supplied chart modules/restrictions/models. This is a same-map square,
not geometric carrier attachment, change of cover, or scheme base change. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  (E : EffDiv R A0)

/-- Arbitrary changes of chart frames cancel in the original finite norm
comparison; this uses the checked finite norm frame-independence producer. -/
lemma pairCubeNormSwapNP_reframe (OE aE bE abE : CBun R A0 A1)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0)
    (fOE : OE.ChartFrames) (faE : aE.ChartFrames) (fbE : bE.ChartFrames) (fabE : abE.ChartFrames) :
    pairCubeNormSwapNP E (OE.reframe fOE) (aE.reframe faE)
      (bE.reframe fbE) (abE.reframe fabE) ι = pairCubeNormSwapNP E OE aE bE abE ι := by
  unfold pairCubeNormSwapNP
  rw [pairingMul_frames E fabE.zero abE.fr0 fOE.zero OE.fr0,
    pairingMul_frames E faE.zero aE.fr0 fbE.zero bE.fr0]

attribute [local irreducible] CBun.lam

/-- The SAME constructed cube map survives all sixteen local frame changes
on its eight fixed chart-module/restriction/model objects. Frames may differ
by nonconstant chart units. No alternate map or scalar is supplied. -/
theorem pairDetAddNP_reframe (O a b ab OE aE bE abE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0)
    (fO : O.ChartFrames) (fa : a.ChartFrames) (fb : b.ChartFrames) (fab : ab.ChartFrames)
    (fOE : OE.ChartFrames) (faE : aE.ChartFrames) (fbE : bE.ChartFrames) (fabE : abE.ChartFrames) :
    (pairReframe O a bE abE fO fa fbE fabE).trans
      (pairDetAddNP E (O.reframe fO) (a.reframe fa) (b.reframe fb) (ab.reframe fab)
        (OE.reframe fOE) (aE.reframe faE) (bE.reframe fbE) (abE.reframe fabE)
        (hO.reframe fOE fO) (ha.reframe faE fa) (hb.reframe fbE fb) (hab.reframe fabE fab) ι) =
    (pairDetAddNP E O a b ab OE aE bE abE hO ha hb hab ι).trans
      (TensorProduct.congr (pairReframe O a b ab fO fa fb fab)
        (pairReframe O a OE aE fO fa fOE faE)) := by
  unfold pairDetAddNP
  rw [pairCubeNormSwapNP_reframe]
  exact cubeAssembly_natural (R := R)
    (pairReframe O a bE abE fO fa fbE fabE)
    (pairReframe O a b ab fO fa fb fab) (pairReframe O a OE aE fO fa fOE faE)
    (pairCubeLeftNP E O a b ab bE abE hb hab)
    (pairCubeLeftNP E (O.reframe fO) (a.reframe fa) (b.reframe fb) (ab.reframe fab)
      (bE.reframe fbE) (abE.reframe fabE) (hb.reframe fbE fb) (hab.reframe fabE fab))
    (pairCubeRightNP E O a OE aE hO ha)
    (pairCubeRightNP E (O.reframe fO) (a.reframe fa) (OE.reframe fOE) (aE.reframe faE)
      (hO.reframe fOE fO) (ha.reframe faE fa)) (pairCubeNormSwapNP E OE aE bE abE ι)
    (pairCubeLeftNP_frameTransport E O a b ab bE abE hb hab fO fa fb fab fbE fabE)
    (pairCubeRightNP_frameTransport E O a OE aE hO ha fO fa fOE faE)

end ArithCoh.Deligne
