import RequestProject.Deligne.SymmCanonGen
import RequestProject.Deligne.SymmDeligne
import RequestProject.Deligne.Sec76Pair

/-!
# The "canonical up to sign" rows on `P1Cover`s, restated with Deligne's symmetry (worker K)

Every `P1Cover` over a connected base, `ω = L_w`, degrees `degL` (H3a), Deligne's symmetry
`prSymmDeg` (H3b, `prSymmDeg_isDeligneSymm`). Each restated isomorphism is the old one followed by
an explicit sign:

* `pairDetCommDeg_P1`: the general graded swap `pairDetCommDeg` (`SymmCanonGen`) on `L_a`, `L_b`
  **is** `prSymmDeg a b` (`rfl`); `mDetMulDeg_P1`: `mDetMulDeg = mDetMul ≫ (−1)^{deg a deg b}`.
* `thetaBetaDeg`, `thetaBetaDeg_eq`: `⟨S, Sω^{-1}⟩ ≃ ⟨S,S⟩^{-1}` with `prSymmDeg`;
  `= thetaBeta ≫ (−1)^{deg S}` (`deg s⁻¹ = −deg s`).
* `thetaVar2P1Deg`, `thetaVar2P1Deg_eq`: `= thetaVar2P1 ≫ (−1)^{deg S}`.
* `mPrDualDeg`, `mPrDualDeg_eq`: (7.6.2), pairing side, with `prSymmDeg`;
  `= mPrDual ≫ (−1)^{deg(ωL^{-1}) deg L^{-1}}`, and `mPrDualDeg_eq'`: the sign is
  `(−1)^{deg L · (deg ω + 1)}`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

namespace RR
variable {R : Type u} [CommRing R]
  {LS LO Q PS : Type u} [AddCommGroup LS] [Module R LS] [AddCommGroup LO] [Module R LO]
  [AddCommGroup Q] [Module R Q] [AddCommGroup PS] [Module R PS]
  [Module.Invertible R LO] [Module.Invertible R Q]

/-- `thetaVar2` is linear in `β`: scaling `β` by a unit scales the result. -/
lemma thetaVar2_trans_smul (νS : (LO →ₗ[R] LS) ⊗[R] (LO →ₗ[R] LS) ≃ₗ[R] PS)
    (β : PS ≃ₗ[R] Module.Dual R Q) (c : Rˣ) :
    thetaVar2 νS (β.trans (LinearEquiv.smulOfUnit c)) =
      (thetaVar2 νS β).trans (LinearEquiv.smulOfUnit c) := by
  unfold thetaVar2
  rw [← LinearEquiv.trans_assoc νS β, congr_trans_smul_left, LinearEquiv.trans_assoc,
    ← smulOfUnit_trans_swap (Module.Invertible.linearEquiv R Q),
    ← LinearEquiv.trans_assoc (TensorProduct.congr (νS.trans β) (LinearEquiv.refl R Q)),
    congr_trans_smul_right, LinearEquiv.trans_assoc,
    ← smulOfUnit_trans_swap (TensorProduct.rid R _)]
  rfl

end RR

namespace P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R} [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- On a `P1Cover`, the general graded swap is Deligne's symmetry `prSymmDeg`. -/
theorem pairDetCommDeg_P1 (a b : C.A01ˣ) :
    pairDetCommDeg (C.L 1) (C.L a) (C.L b) (C.L (a * b)) (C.L (b * a))
      (C.lamOfEq (mul_comm a b)) = C.prSymmDeg a b := rfl

/-- **(7.6.1), determinant side, with Deligne's symmetry** on a `P1Cover`: the cross term of
`mDetMulDeg` is `prSymmDeg a b`, and `mDetMulDeg = mDetMul ≫ (−1)^{deg L_a · deg L_b}`. -/
theorem mDetMulDeg_P1 (a b : C.A01ˣ) :
    mDetMulDeg (C.L 1) (C.L a) (C.L b) (C.L (a * b)) (C.L (b * a)) (C.lamOfEq (mul_comm a b)) =
      (mDetMul (C.L 1) (C.L a) (C.L b) (C.L (a * b)) (C.L (b * a))
        (C.lamOfEq (mul_comm a b))).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (C.degL a * C.degL b))) :=
  mDetMulDeg_eq _ _ _ _ _ _

variable {s w : C.A01ˣ} (hw : s * s = w)

variable (C) in
/-- **`⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S, S⟩^{-1}` with Deligne's symmetry** (`thetaBeta` with `prSymmDeg`). -/
def thetaBetaDeg : C.pr s (s * w⁻¹) ≃ₗ[R] Module.Dual R (C.pr s s) :=
  (C.prOfEq rfl (C.inv_of_sq hw)).trans <| (C.prSymmDeg s s⁻¹).trans <|
    (RR.moveRight (Y := C.pr s s) ((TensorProduct.comm R _ _).trans (C.prInvTriv s s))).trans
      (TensorProduct.lid R _)

/-- `thetaBetaDeg = thetaBeta ≫ (−1)^{deg S}`. -/
theorem thetaBetaDeg_eq : C.thetaBetaDeg hw =
    (C.thetaBeta hw).trans (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ C.degL s)) := by
  rw [thetaBetaDeg, thetaBeta, prSymmDeg, LinearEquiv.trans_assoc,
    ← smulOfUnit_trans_swap, degL_inv, negOne_zpow_mul_neg_self,
    ← LinearEquiv.trans_assoc (C.prComm s s⁻¹),
    ← LinearEquiv.trans_assoc (C.prOfEq rfl (C.inv_of_sq hw))]

variable (C) in
/-- **Theta characteristic, (7.5.1) for `S`, with Deligne's symmetry**:
`λ(S)^{⊗2} ⊗ ⟨S, S⟩ ≃ λ(𝒪)^{⊗2}` through `thetaBetaDeg`. -/
def thetaVar2P1Deg
    (νS : ((C.L 1).lam →ₗ[R] (C.L s).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L s).lam) ≃ₗ[R]
      C.pr s (s * w⁻¹)) :
    ((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] C.pr s s ≃ₗ[R] (C.L 1).lam ⊗[R] (C.L 1).lam :=
  RR.thetaVar2 νS (C.thetaBetaDeg hw)

/-- `thetaVar2P1Deg = thetaVar2P1 ≫ (−1)^{deg S}`. -/
theorem thetaVar2P1Deg_eq
    (νS : ((C.L 1).lam →ₗ[R] (C.L s).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L s).lam) ≃ₗ[R]
      C.pr s (s * w⁻¹)) :
    C.thetaVar2P1Deg hw νS =
      (C.thetaVar2P1 hw νS).trans (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ C.degL s)) := by
  haveI := cbun_lam_tensor_invertible (C.L s) (C.L s)
  rw [thetaVar2P1Deg, thetaBetaDeg_eq, RR.thetaVar2_trans_smul]
  rfl

end P1Cover

namespace RR.P1C
variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)] {w : C.A01ˣ}

/-- **(7.6.2), pairing side, with Deligne's symmetry**: `mPrDual` with `prSymmDeg`. -/
def mPrDualDeg (t : C.A01ˣ) : C.pr (w * t⁻¹) (w * t⁻¹ * w⁻¹) ≃ₗ[R] C.pr t (t * w⁻¹) :=
  haveI := cbun_lam_tensor_invertible (C.L 1) (C.L t)
  (C.prOfEq rfl (s76_eq3 C t)).trans <| (C.prSymmDeg (w * t⁻¹) t⁻¹).trans <|
    (Module.Invertible.linearEquivDual
      ((TensorProduct.comm R _ _).trans (C.prInvTriv t (w * t⁻¹)))).trans
    (Module.Invertible.linearEquivDual
      ((TensorProduct.comm R _ _).trans (prPairTriv C t (w * t⁻¹) (t * w⁻¹) (s76_eq4 C t)))).symm

/-- `mPrDualDeg = mPrDual ≫ (−1)^{deg(ωL^{-1}) · deg L^{-1}}`. -/
theorem mPrDualDeg_eq (t : C.A01ˣ) : mPrDualDeg (w := w) C t =
    (mPrDual (w := w) C t).trans
      (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (C.degL (w * t⁻¹) * C.degL t⁻¹))) := by
  rw [mPrDualDeg, mPrDual, P1Cover.prSymmDeg, LinearEquiv.trans_assoc, ← smulOfUnit_trans_swap,
    ← LinearEquiv.trans_assoc (C.prComm (w * t⁻¹) t⁻¹),
    ← LinearEquiv.trans_assoc (C.prOfEq rfl (s76_eq3 C t))]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma sign_dual (a b : ℤ) : (-1 : Rˣ) ^ ((b - a) * -a) = (-1 : Rˣ) ^ (a * (b + 1)) := by
  have h : Even ((b - a) * -a) ↔ Even (a * (b + 1)) := by
    simp only [Int.even_mul, even_neg, Int.even_sub, Int.even_add_one]
    tauto
  simp only [neg_one_zpow_eq_ite, h]

/-- The sign of `mPrDualDeg_eq` is `(−1)^{deg L · (deg ω + 1)}`; `(−1)^{deg L}` when `deg ω` is
even. -/
theorem mPrDualDeg_eq' (t : C.A01ˣ) : mPrDualDeg (w := w) C t =
    (mPrDual (w := w) C t).trans
      (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (C.degL t * (C.degL w + 1)))) := by
  rw [mPrDualDeg_eq, P1Cover.degL_mul, P1Cover.degL_inv, ← sub_eq_add_neg, sign_dual]

end RR.P1C
end ArithCoh.Deligne
