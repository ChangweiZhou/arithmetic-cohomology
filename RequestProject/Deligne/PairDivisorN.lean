import RequestProject.Deligne.LineNat

/-!
# (7.2.1) with normalized divisor steps; independence of the models (D3d-4b)

Over any nontrivial commutative ring, for two-chart curves (D3b-1's `CBun`).

* `pairRemodel`: `⟨L, M⟩` computed on two systems of models (conjugation by `CBun.remodel`).
* `pairDetDivisorN`: D3b-1's `pairDetDivisor` (`⟨𝒪(D), M⟩ ≅ N_{D/S}(M|_D)`) built from the
  normalized steps `divStepN`.
* **`pairDetDivisorN_eq`**: `pairDetDivisorN = (−1)^{(n_M + n_𝒪)·deg D} · pairDetDivisor`, with
  `n_M`, `n_𝒪` the windows of the models of `M` and `𝒪`.
* **`pairDetDivisorN_remodel`**: `pairDetDivisorN` is independent of the models of the four
  bundles `𝒪`, `𝒪(D)`, `M`, `M(D)`.

All statements are equalities of equivalences (see the D3d-4a note on instance paths).
-/

noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- `⟨L, M⟩` on two systems of models: conjugation by `remodel`. -/
def pairRemodel (O L M LM : CBun R A0 A1) (mO : O.Model) (mL : L.Model) (mM : M.Model)
    (mLM : LM.Model) : pairDet O L M LM ≃ₗ[R]
      pairDet (O.withModel mO) (L.withModel mL) (M.withModel mM) (LM.withModel mLM) :=
  LinearEquiv.arrowCongr (TensorProduct.congr (L.remodel mL) (M.remodel mM))
    (TensorProduct.congr (LM.remodel mLM) (O.remodel mO))

variable (D : EffDiv R A0)

/-- The model-free tail of (7.2.1): `Hom(⟨𝒪(D),𝒪(D)⟩, ⟨𝒪(D), M(D)⟩) ≃ ⟨𝒪(D), M⟩`. -/
def pairTail (M OD MD : CBun R A0 A1) (ι : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) :
    (D.pairing OD.M0 →ₗ[R] D.pairing MD.M0) ≃ₗ[R] D.pairing M.M0 :=
  (LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      ((pairingCongr D ι).trans (pairingMul D M.fr0 OD.fr0).symm)).trans
      (homRightCancel (R := R) (D.pairing M.M0) (D.pairing OD.M0))

/-- The step part of (7.2.1). -/
def pairHead (O OD M MD : CBun R A0 A1) (hD : IsTwist D OD O) (hM : IsTwist D MD M) :
    pairDet O OD M MD ≃ₗ[R] (D.pairing OD.M0 →ₗ[R] D.pairing MD.M0) :=
  pairLines (LO := O.lam) (LM := M.lam) (LN := MD.lam) (LD := OD.lam)
    (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f})) (P := D.pairing MD.M0) (Q := D.pairing OD.M0)
    (divStepN D hM) (divStepN D hD)

/-- **(7.2.1) in determinant form, normalized**: D3b-1's `pairDetDivisor` built from the
normalized steps `divStepN`. -/
def pairDetDivisorN (O OD M MD : CBun R A0 A1) (hD : IsTwist D OD O) (hM : IsTwist D MD M)
    (ι : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) : pairDet O OD M MD ≃ₗ[R] D.pairing M.M0 :=
  (pairHead D O OD M MD hD hM).trans (pairTail D M OD MD ι)

-- Same bound as D3b-1's `pairDetDivisor`: matching the steps against `pairLines`' slots compares the
-- exterior-power and norm-line instance paths.
set_option maxHeartbeats 1000000 in
/-- **The sign of D3b-1's (7.2.1)**: `pairDetDivisorN = (−1)^{(n_M + n_𝒪)·deg D} · pairDetDivisor`. -/
theorem pairDetDivisorN_eq (O OD M MD : CBun R A0 A1) (hD : IsTwist D OD O) (hM : IsTwist D MD M)
    (ι : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) :
    pairDetDivisorN D O OD M MD hD hM ι =
      (pairDetDivisor D O OD M MD hD hM ι).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ ((M.n + O.n) * D.deg))) := by
  have e1 := pairLines_smulOfUnit (LO := O.lam) (LM := M.lam) (LN := MD.lam) (LD := OD.lam)
    (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f})) (P := D.pairing MD.M0) (Q := D.pairing OD.M0)
    (divStep D hM) (divStep D hD) _ _ _ (neg_one_units_ratio' M.n O.n D.deg)
  unfold pairDetDivisorN pairHead divStepN pairDetDivisor
  rw [e1, trans_smulOfUnit_comm]
  rfl

-- Same bound as D3b-1's composites (`pairDetAdd`): matching the model-change hypotheses against
-- `pairLines`' slots compares the exterior-power and norm-line instance paths.
set_option maxHeartbeats 4000000 in
/-- **The normalized (7.2.1) is independent of the models** of the four bundles. -/
theorem pairDetDivisorN_remodel (O OD M MD : CBun R A0 A1) (hD : IsTwist D OD O)
    (hM : IsTwist D MD M) (ι : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) (mO : O.Model) (mOD : OD.Model)
    (mM : M.Model) (mMD : MD.Model) :
    (pairRemodel O OD M MD mO mOD mM mMD).trans
      (pairDetDivisorN D (O.withModel mO) (OD.withModel mOD) (M.withModel mM) (MD.withModel mMD)
        (hD.remodel mOD mO) (hM.remodel mMD mM) ι) =
      pairDetDivisorN D O OD M MD hD hM ι := by
  have e1 := pairLines_natural_equiv (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}))
    (P := D.pairing MD.M0) (Q := D.pairing OD.M0) (O.remodel mO) (M.remodel mM)
    (MD.remodel mMD) (OD.remodel mOD) (divStepN D hM) (divStepN D hD)
    (divStepN D (hM.remodel mMD mM)) (divStepN D (hD.remodel mOD mO))
    (divStepN_remodel_equiv D hM mMD mM) (divStepN_remodel_equiv D hD mOD mO)
  unfold pairDetDivisorN pairHead pairRemodel
  rw [← LinearEquiv.trans_assoc, e1]
  rfl

end ArithCoh.Deligne
