import RequestProject.Deligne.PairCubeNPLeft

/-! Normalized Deligne7.4.1 determinant cross-effect cube, with actual
perfect-model transport needed by9.7.4–9.7.9. Geometric unit/tensor attachment,
cover/frame/base-change descent and independent Mumford remain separate. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  (E : EffDiv R A0)
attribute [local irreducible] CBun.lam

/-- Original finite norm multiplicativity, on the existing NP carriers. -/
def pairCubeNormSwapNP (OE aE bE abE : CBun R A0 A1)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0) :
    (NP E bE →ₗ[R] NP E abE) ≃ₗ[R] (NP E OE →ₗ[R] NP E aE) :=
  cubeSwap (Na := NP E aE) (Nb := NP E bE) (Nab := NP E abE) (No := NP E OE)
    ((pairingMul E abE.fr0 OE.fr0).trans
      ((pairingCongr E ι).trans (pairingMul E aE.fr0 bE.fr0).symm))

/-- Perfect models do not change the actual underlying chart norm data. -/
lemma pairCubeNormSwapNP_remodel (OE aE bE abE : CBun R A0 A1)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0)
    (mOE : OE.Model) (maE : aE.Model) (mbE : bE.Model) (mabE : abE.Model) :
    pairCubeNormSwapNP E (OE.withModel mOE) (aE.withModel maE)
      (bE.withModel mbE) (abE.withModel mabE) ι = pairCubeNormSwapNP E OE aE bE abE ι := by
  rfl

/-- The normalized cube map on the original determinant cross-effect lines. -/
def pairDetAddNP (O a b ab OE aE bE abE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0) :
    pairDet O a bE abE ≃ₗ[R] pairDet O a b ab ⊗[R] pairDet O a OE aE :=
  (pairCubeLeftNP E O a b ab bE abE hb hab).trans
    (TensorProduct.congr (LinearEquiv.refl R _)
      ((pairCubeNormSwapNP E OE aE bE abE ι).trans
        (pairCubeRightNP E O a OE aE hO ha).symm))

attribute [local irreducible] CBun.remodel divStepNP pairRemodel
  pairCubeLeftNP pairCubeRightNP pairCubeNormSwapNP pairDetAddNP

/-- Exact normalized7.4.1 cube transport under all eight actual perfect-model
changes, on its original source and both original target pairing lines. -/
theorem pairDetAddNP_remodel (O a b ab OE aE bE abE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (ι : abE.M0 ⊗[A0] OE.M0 ≃ₗ[A0] aE.M0 ⊗[A0] bE.M0)
    (mO : O.Model) (ma : a.Model) (mb : b.Model) (mab : ab.Model)
    (mOE : OE.Model) (maE : aE.Model) (mbE : bE.Model) (mabE : abE.Model) :
    (pairRemodel O a bE abE mO ma mbE mabE).trans
      (pairDetAddNP E (O.withModel mO) (a.withModel ma) (b.withModel mb) (ab.withModel mab)
        (OE.withModel mOE) (aE.withModel maE) (bE.withModel mbE) (abE.withModel mabE)
        (hO.remodel mOE mO) (ha.remodel maE ma) (hb.remodel mbE mb) (hab.remodel mabE mab) ι) =
    (pairDetAddNP E O a b ab OE aE bE abE hO ha hb hab ι).trans
      (TensorProduct.congr (pairRemodel O a b ab mO ma mb mab)
        (pairRemodel O a OE aE mO ma mOE maE)) := by
  unfold pairDetAddNP
  rw [pairCubeNormSwapNP_remodel]
  exact cubeAssembly_natural (R := R)
    (pairRemodel O a bE abE mO ma mbE mabE)
    (pairRemodel O a b ab mO ma mb mab) (pairRemodel O a OE aE mO ma mOE maE)
    (pairCubeLeftNP E O a b ab bE abE hb hab)
    (pairCubeLeftNP E (O.withModel mO) (a.withModel ma) (b.withModel mb) (ab.withModel mab)
      (bE.withModel mbE) (abE.withModel mabE) (hb.remodel mbE mb) (hab.remodel mabE mab))
    (pairCubeRightNP E O a OE aE hO ha)
    (pairCubeRightNP E (O.withModel mO) (a.withModel ma) (OE.withModel mOE) (aE.withModel maE)
      (hO.remodel mOE mO) (ha.remodel maE ma)) (pairCubeNormSwapNP E OE aE bE abE ι)
    (pairCubeLeftNP_remodel E O a b ab bE abE hb hab mO ma mb mab mbE mabE)
    (pairCubeRightNP_remodel E O a OE aE hO ha mO ma mOE maE)

end ArithCoh.Deligne
