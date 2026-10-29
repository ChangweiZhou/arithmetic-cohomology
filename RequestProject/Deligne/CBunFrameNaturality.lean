import RequestProject.Deligne.PairCubeNPAssembly

/-! Arbitrary chart-frame changes on the SAME chart modules and restriction
complex, for the normalized Deligne7.4.1/9.7 cross-effect maps. This addresses
frame choice, not change of cover or an assumed derived RΓ identification. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
namespace CBun

/-- New local frames of the same intrinsic chart modules; arbitrary chart
units are allowed, not only constant scalars from the base. -/
structure ChartFrames (B : CBun R A0 A1) where
  zero : A0 ≃ₗ[A0] B.M0
  one : A1 ≃ₗ[A1] B.M1

/-- Change only chart frames; retain the actual section modules, restriction
maps and perfect complex, including its comparison to that same complex. -/
abbrev reframe (B : CBun R A0 A1) (f : B.ChartFrames) : CBun R A0 A1 :=
  { B with fr0 := f.zero, fr1 := f.one }

end CBun

def IsTwist.reframe {E : EffDiv R A0} {B B' : CBun R A0 A1}
    (h : IsTwist E B B') (f : B.ChartFrames) (f' : B'.ChartFrames) :
    IsTwist E (B.reframe f) (B'.reframe f') :=
  ⟨h.τ0, h.τ1, h.hτ⟩

variable [Nontrivial R] (E : EffDiv R A0)

/-- The actual normalized step depends on the chart frame only through
propositions giving rank/projectivity; the actual divisor comparison stays fixed. -/
lemma divStepNP_reframe {B B' : CBun R A0 A1} (h : IsTwist E B B')
    (f : B.ChartFrames) (f' : B'.ChartFrames) :
    divStepNP E (h.reframe f f') = divStepNP E h := by
  rfl

lemma pairCubeRightNP_reframe (O a OE aE : CBun R A0 A1)
    (hO : IsTwist E OE O) (ha : IsTwist E aE a)
    (fO : O.ChartFrames) (fa : a.ChartFrames) (fOE : OE.ChartFrames) (faE : aE.ChartFrames) :
    pairCubeRightNP E (O.reframe fO) (a.reframe fa) (OE.reframe fOE) (aE.reframe faE)
      (hO.reframe fOE fO) (ha.reframe faE fa) = pairCubeRightNP E O a OE aE hO ha := by
  rfl

lemma pairCubeLeftNP_reframe (O a b ab bE abE : CBun R A0 A1)
    (hb : IsTwist E bE b) (hab : IsTwist E abE ab)
    (fO : O.ChartFrames) (fa : a.ChartFrames) (fb : b.ChartFrames) (fab : ab.ChartFrames)
    (fbE : bE.ChartFrames) (fabE : abE.ChartFrames) :
    pairCubeLeftNP E (O.reframe fO) (a.reframe fa) (b.reframe fb) (ab.reframe fab)
      (bE.reframe fbE) (abE.reframe fabE) (hb.reframe fbE fb) (hab.reframe fabE fab) =
      pairCubeLeftNP E O a b ab bE abE hb hab := by
  rfl

/-- Exact reuse of finite norm tensor frame independence on the actual
restricted chart modules; no new norm theory is introduced. -/
lemma pairingMul_frames {M M' : Type u}
    [AddCommGroup M] [Module A0 M] [Module R M] [IsScalarTower R A0 M]
    [AddCommGroup M'] [Module A0 M'] [Module R M'] [IsScalarTower R A0 M']
    (f g : A0 ≃ₗ[A0] M) (f' g' : A0 ≃ₗ[A0] M') :
    pairingMul E f f' = pairingMul E g g' := by
  unfold pairingMul
  rw [normTensor_indep E.rank (E.frameD f) (E.frameD g) (E.frameD f') (E.frameD g')]

end ArithCoh.Deligne
