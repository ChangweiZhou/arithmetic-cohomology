import RequestProject.Deligne.Degree
import RequestProject.Deligne.Var2Structure

/-!
# Deligne's graded symmetry on two-chart curves; the signed forms of `mDetMul`, `pairDetDiff`
(worker K)

The ungraded swap `pairDetComm` is replaced by its graded version
`pairDetCommDeg = (−1)^{deg L · deg M} · pairDetComm`, where `deg B := χ(B) − χ(𝒪)` (`degRel`,
Euler characteristics of the window models, H3a). On a `P1Cover`, with `O = L_1`, `L = L_a`,
`M = L_b`, `pairDetCommDeg` **is** H3b's `prSymmDeg a b` (definitionally, `SymmCanonP1`), i.e.
Deligne's symmetry (`prSymmDeg_isDeligneSymm`). On general two-chart curves it is the graded swap
with the `χ`-degrees; its identification with Deligne's symmetry is proved only on `P1Cover`s.

* `mDetMulDeg` ((7.6.1), determinant side) and `mDetMulDeg_eq`:
  `mDetMulDeg = mDetMul ≫ (−1)^{deg L deg N}`.
* `pairDetDiffDeg` (D3b-1, `⟨M, 𝒪(D − E)⟩`) and `pairDetDiffDeg_eq`:
  `= pairDetDiff ≫ (−1)^{deg M deg 𝒪(D) + deg M deg 𝒪(E)}`.

The line algebra (`smulOfUnit_trans_swap`, `congr_trans_smul_*`, `arrowCongr_trans_smul`,
`trans_arrowCongr_smul`) holds over any commutative ring. No heartbeat options.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

section Gen
variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- `deg B` relative to `O`: `χ(B) − χ(O)` (window-model Euler characteristics). On a `P1Cover`,
`(C.L 1).degRel (C.L u) = C.degL u` by definition. -/
def CBun.degRel (O B : CBun R A0 A1) : ℤ := B.eulerChar - O.eulerChar

/-- **The graded symmetry** `⟨L, M⟩ ≃ ⟨M, L⟩`: `(−1)^{deg L · deg M} · pairDetComm`. -/
def pairDetCommDeg (O L M LM ML : CBun R A0 A1) (e : LM.lam ≃ₗ[R] ML.lam) :
    pairDet O L M LM ≃ₗ[R] pairDet O M L ML :=
  (pairDetComm O L M LM ML e).trans
    (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (O.degRel L * O.degRel M)))

/-- A unit scalar commutes with a linear equivalence. -/
lemma smulOfUnit_trans_swap {X Y : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] (f : X ≃ₗ[R] Y) (c : Rˣ) :
    f.trans (LinearEquiv.smulOfUnit c) = (LinearEquiv.smulOfUnit c).trans f :=
  LinearEquiv.ext fun x => by simp [LinearEquiv.smulOfUnit, Units.smul_def]

lemma congr_trans_smul_right {X Y Z W : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]
    (f : X ≃ₗ[R] Y) (g : Z ≃ₗ[R] W) (c : Rˣ) :
    TensorProduct.congr f (g.trans (LinearEquiv.smulOfUnit c)) =
      (TensorProduct.congr f g).trans (LinearEquiv.smulOfUnit c) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  simp [LinearEquiv.smulOfUnit, Units.smul_def, TensorProduct.tmul_smul]

lemma congr_trans_smul_left {X Y Z W : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]
    (f : X ≃ₗ[R] Y) (g : Z ≃ₗ[R] W) (c : Rˣ) :
    TensorProduct.congr (f.trans (LinearEquiv.smulOfUnit c)) g =
      (TensorProduct.congr f g).trans (LinearEquiv.smulOfUnit c) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  simp [LinearEquiv.smulOfUnit, Units.smul_def, TensorProduct.smul_tmul']

lemma arrowCongr_trans_smul {X Y Z W : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]
    (f : X ≃ₗ[R] Y) (g : Z ≃ₗ[R] W) (c d : Rˣ) :
    (LinearEquiv.arrowCongr (f.trans (LinearEquiv.smulOfUnit c)) (g.trans (LinearEquiv.smulOfUnit d))
      : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)) =
      (LinearEquiv.arrowCongr f g : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)).trans
        (LinearEquiv.smulOfUnit (d * c⁻¹)) := by
  refine LinearEquiv.ext fun φ => LinearMap.ext fun y => ?_
  simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.trans_apply, LinearEquiv.trans_symm]
  simp [LinearEquiv.smulOfUnit, Units.smul_def]
  rw [smul_smul, mul_comm]

lemma negOne_zpow_inv (k : ℤ) : ((-1 : Rˣ) ^ k)⁻¹ = (-1 : Rˣ) ^ k := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

lemma negOne_zpow_mul_neg_self (k : ℤ) : (-1 : Rˣ) ^ (k * -k) = (-1 : Rˣ) ^ k := by
  simp only [neg_one_zpow_eq_ite, Int.even_mul, even_neg, or_self]

lemma negOne_mul_inv (a b : ℤ) :
    (-1 : Rˣ) ^ (b + a) = (-1 : Rˣ) ^ b * ((-1 : Rˣ) ^ a)⁻¹ := by
  rw [negOne_zpow_inv, ← zpow_add]

/-- A composite `S ≫ (e₁ ⇒ e₂)` whose two arrows each pass through a scalar `c`, `d`, is the
unscaled composite followed by `d c⁻¹`. -/
lemma trans_arrowCongr_smul {A X X1 Y Z Z1 W : Type u} [AddCommMonoid A] [Module R A]
    [AddCommMonoid X] [Module R X] [AddCommMonoid X1] [Module R X1] [AddCommMonoid Y] [Module R Y]
    [AddCommMonoid Z] [Module R Z] [AddCommMonoid Z1] [Module R Z1] [AddCommMonoid W] [Module R W]
    (S : A ≃ₗ[R] (X →ₗ[R] Z)) (P1 : X ≃ₗ[R] X1) (D1 : X1 ≃ₗ[R] Y) (P2 : Z ≃ₗ[R] Z1)
    (D2 : Z1 ≃ₗ[R] W) (c d : Rˣ) :
    S.trans (LinearEquiv.arrowCongr ((P1.trans (LinearEquiv.smulOfUnit c)).trans D1)
      ((P2.trans (LinearEquiv.smulOfUnit d)).trans D2)) =
    (S.trans (LinearEquiv.arrowCongr (P1.trans D1) (P2.trans D2))).trans
      (LinearEquiv.smulOfUnit (d * c⁻¹)) := by
  rw [LinearEquiv.trans_assoc P1, LinearEquiv.trans_assoc P2, ← smulOfUnit_trans_swap D1,
    ← smulOfUnit_trans_swap D2, ← LinearEquiv.trans_assoc P1, ← LinearEquiv.trans_assoc P2,
    arrowCongr_trans_smul, LinearEquiv.trans_assoc]

end Gen

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- **(7.6.1), determinant side, with the graded symmetry** in the cross term. -/
def mDetMulDeg (O L N LN NL : CBun R A0 A1) (e : LN.lam ≃ₗ[R] NL.lam) :
    mDet O LN ≃ₗ[R] (mDet O L ⊗[R] mDet O N) ⊗[R] (pairDet O L N LN ⊗[R] pairDet O N L NL) :=
  (TensorProduct.congr (mulLine O.lam L.lam N.lam LN.lam)
      (mulLine O.lam L.lam N.lam LN.lam)).trans
    ((TensorProduct.tensorTensorTensorComm R _ _ _ _).trans
      (TensorProduct.congr (TensorProduct.tensorTensorTensorComm R _ _ _ _)
        (TensorProduct.congr (LinearEquiv.refl R _) (pairDetCommDeg O L N LN NL e))))

omit [Nontrivial R] in
/-- `mDetMulDeg = mDetMul ≫ (−1)^{deg L · deg N}`. -/
theorem mDetMulDeg_eq (O L N LN NL : CBun R A0 A1) (e : LN.lam ≃ₗ[R] NL.lam) :
    mDetMulDeg O L N LN NL e = (mDetMul O L N LN NL e).trans
      (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (O.degRel L * O.degRel N))) := by
  rw [mDetMulDeg, mDetMul, pairDetCommDeg, congr_trans_smul_right, congr_trans_smul_right,
    ← LinearEquiv.trans_assoc (TensorProduct.tensorTensorTensorComm R _ _ _ _),
    ← LinearEquiv.trans_assoc (TensorProduct.congr (mulLine O.lam L.lam N.lam LN.lam)
      (mulLine O.lam L.lam N.lam LN.lam))]

/-- **D3b-1's `⟨M, 𝒪(D − E)⟩ ≅ N_D(M) ⊗ N_E(M)^{-1}` with the graded symmetry** in both swaps. -/
def pairDetDiffDeg (D E : EffDiv R A0) (O M L ML OD OE MD ME : CBun R A0 A1)
    (hDO : IsTwist D OD O) (hDM : IsTwist D MD M) (hEO : IsTwist E OE O) (hEM : IsTwist E ME M)
    (hEL : IsTwist E OD L) (hEML : IsTwist E MD ML)
    (ιD : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) (ιE : ME.M0 ≃ₗ[A0] M.M0 ⊗[A0] OE.M0)
    (ι : MD.M0 ⊗[A0] OE.M0 ≃ₗ[A0] ME.M0 ⊗[A0] OD.M0) :
    pairDet O M L ML ≃ₗ[R] (E.pairing M.M0 →ₗ[R] D.pairing M.M0) :=
  (splitOff (pairDetAdd E O M L ML OE ME OD MD hEO hEM hEL hEML ι)).trans
    (LinearEquiv.arrowCongr
      ((pairDetCommDeg O M OE ME ME (LinearEquiv.refl R _)).trans
        (pairDetDivisor E O OE M ME hEO hEM ιE))
      ((pairDetCommDeg O M OD MD MD (LinearEquiv.refl R _)).trans
        (pairDetDivisor D O OD M MD hDO hDM ιD)))

/-- `pairDetDiffDeg = pairDetDiff ≫ (−1)^{deg M deg 𝒪(D) + deg M deg 𝒪(E)}`. -/
theorem pairDetDiffDeg_eq (D E : EffDiv R A0) (O M L ML OD OE MD ME : CBun R A0 A1)
    (hDO : IsTwist D OD O) (hDM : IsTwist D MD M) (hEO : IsTwist E OE O) (hEM : IsTwist E ME M)
    (hEL : IsTwist E OD L) (hEML : IsTwist E MD ML)
    (ιD : MD.M0 ≃ₗ[A0] M.M0 ⊗[A0] OD.M0) (ιE : ME.M0 ≃ₗ[A0] M.M0 ⊗[A0] OE.M0)
    (ι : MD.M0 ⊗[A0] OE.M0 ≃ₗ[A0] ME.M0 ⊗[A0] OD.M0) :
    pairDetDiffDeg D E O M L ML OD OE MD ME hDO hDM hEO hEM hEL hEML ιD ιE ι =
      (pairDetDiff D E O M L ML OD OE MD ME hDO hDM hEO hEM hEL hEML ιD ιE ι).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (O.degRel M * O.degRel OD + O.degRel M * O.degRel OE))) := by
  rw [negOne_mul_inv (R := R) (O.degRel M * O.degRel OE) (O.degRel M * O.degRel OD)]
  exact trans_arrowCongr_smul _ _ _ _ _ _ _

end ArithCoh.Deligne
