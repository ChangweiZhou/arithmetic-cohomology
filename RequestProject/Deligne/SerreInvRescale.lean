import RequestProject.Deligne.SymmCanonGen
import RequestProject.Deligne.Sec76Pair

/-!
# G's rescaling lemma; `Resp761`/`Resp762` fail for independent Serre inputs (worker K, K3)

* `prSerre_trans_smul`, **`var2Pr_trans_smul`**: rescaling the Serre input of `L` by `c ∈ Rˣ`
  rescales (7.5.1) by `c⁻¹`: `var2Pr (sL ≫ c) sO = var2Pr sL sO ≫ c⁻¹` (S76a's informal claim).
* `mDetDual_trans_smul`: `mDetDual (s ≫ c) = mDetDual s ≫ c²`.
* **`resp762_rescale`**, **`resp761_rescale`**: if `Resp762` (resp. `Resp761`) holds for `sL` and
  for `sL ≫ c` (resp. `sA`, `sA ≫ c`) with the other inputs fixed, then `c² = 1`. So neither
  statement holds for arbitrary independent inputs over a ring with a unit `c`, `c² ≠ 1`; the
  inputs must be tied together (involutivity / multiplicativity of Serre duality, open).

General: every `P1Cover` over a connected base; the line lemmas over any commutative ring.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

section Gen
variable {R : Type u} [CommRing R]

/-- Composition of unit scalars. -/
lemma smulOfUnit_trans_smulOfUnit {X : Type u} [AddCommMonoid X] [Module R X] (a b : Rˣ) :
    (LinearEquiv.smulOfUnit a : X ≃ₗ[R] X).trans (LinearEquiv.smulOfUnit b) =
      LinearEquiv.smulOfUnit (b * a) :=
  LinearEquiv.ext fun x => by
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfUnit]
    exact (mul_smul _ _ _).symm

/-- Scaling the source equivalence of `arrowCongr` by `c` scales the result by `c⁻¹`. -/
lemma arrowCongr_trans_smul_left {X Y Z W : Type u} [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]
    (f : X ≃ₗ[R] Y) (g : Z ≃ₗ[R] W) (c : Rˣ) :
    (LinearEquiv.arrowCongr (f.trans (LinearEquiv.smulOfUnit c)) g
      : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)) =
      (LinearEquiv.arrowCongr f g : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)).trans
        (LinearEquiv.smulOfUnit c⁻¹) := by
  refine LinearEquiv.ext fun φ => LinearMap.ext fun y => ?_
  simp [LinearEquiv.smulOfUnit, Units.smul_def]

/-- Scaling the target equivalence of `arrowCongr` by `c` scales the result by `c`. -/
lemma arrowCongr_trans_smul_right {X Y Z W : Type u} [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]
    (f : X ≃ₗ[R] Y) (g : Z ≃ₗ[R] W) (c : Rˣ) :
    (LinearEquiv.arrowCongr f (g.trans (LinearEquiv.smulOfUnit c))
      : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)) =
      (LinearEquiv.arrowCongr f g : (X →ₗ[R] Z) ≃ₗ[R] (Y →ₗ[R] W)).trans
        (LinearEquiv.smulOfUnit c) := by
  refine LinearEquiv.ext fun φ => LinearMap.ext fun y => ?_
  simp [LinearEquiv.smulOfUnit, Units.smul_def]

lemma smulOfUnit_val_smul {X : Type u} [AddCommMonoid X] [Module R X] (a : Rˣ) (y : X) :
    LinearEquiv.smulOfUnit a y = (a : R) • y := rfl

/-- A unit is determined by its action after an equivalence onto an invertible module. -/
lemma unit_eq_of_trans_smul {X Y : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [FaithfulSMul R Y] (F : X ≃ₗ[R] Y) {a b : Rˣ}
    (h : F.trans (LinearEquiv.smulOfUnit a) = F.trans (LinearEquiv.smulOfUnit b)) : a = b :=
  Units.ext (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := Y) fun y => by
    have := LinearEquiv.congr_fun h (F.symm y)
    simpa [LinearEquiv.smulOfUnit, Units.smul_def] using this)

/-- If `(M ≫ V) ≫ ε = (M ≫ (V ≫ a)) ≫ b` with faithful target, then `ε = b a`. -/
lemma unit_eq_of_comp {X Y Z : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [AddCommMonoid Z] [Module R Z] [FaithfulSMul R Z] (M : X ≃ₗ[R] Y)
    (V : Y ≃ₗ[R] Z) {ε a b : Rˣ}
    (h : (M.trans V).trans (LinearEquiv.smulOfUnit ε) =
      (M.trans (V.trans (LinearEquiv.smulOfUnit a))).trans (LinearEquiv.smulOfUnit b)) :
    ε = b * a := by
  refine Units.ext (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := Z) fun z => ?_)
  have := LinearEquiv.congr_fun h (M.symm (V.symm z))
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, smulOfUnit_val_smul,
    LinearEquiv.map_smul] at this
  rw [this, smul_smul, Units.val_mul, mul_comm]

end Gen

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] in
/-- `mDetDual (s ≫ c) = mDetDual s ≫ c²`. -/
lemma mDetDual_trans_smul (O L ωL : CBun R A0 A1) (s1 : ωL.lam ≃ₗ[R] L.lam) (c : Rˣ) :
    mDetDual O L ωL (s1.trans (LinearEquiv.smulOfUnit c)) =
      (mDetDual O L ωL s1).trans (LinearEquiv.smulOfUnit (c * c)) := by
  rw [mDetDual, mDetDual, arrowCongr_trans_smul_right, congr_trans_smul_left,
    congr_trans_smul_right, LinearEquiv.trans_assoc, smulOfUnit_trans_smulOfUnit]

namespace RR.P1C
variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)] {t w : C.A01ˣ}

/-- `prSerre (sL ≫ c) = prSerre sL ≫ c⁻¹`. -/
lemma prSerre_trans_smul (sL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) (c : Rˣ) :
    prSerre C (sL.trans (LinearEquiv.smulOfUnit c)) sO =
      (prSerre C sL sO).trans (LinearEquiv.smulOfUnit c⁻¹) := by
  rw [prSerre, prSerre, congr_trans_smul_right, arrowCongr_trans_smul_left]

/-- **G's rescaling lemma**: `var2Pr (sL ≫ c) = var2Pr sL ≫ c⁻¹`. -/
theorem var2Pr_trans_smul (sL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) (c : Rˣ) :
    var2Pr C (sL.trans (LinearEquiv.smulOfUnit c)) sO =
      (var2Pr C sL sO).trans (LinearEquiv.smulOfUnit c⁻¹) := by
  refine LinearEquiv.ext fun x => ?_
  simp only [var2Pr, LinearEquiv.trans_apply, prSerre_trans_smul]
  have h : ∀ y, ((prSerre C sL sO).trans (LinearEquiv.smulOfUnit c⁻¹)).dualMap y =
      ((c⁻¹ : Rˣ) : R) • (prSerre C sL sO).dualMap y := fun y => LinearMap.ext fun z => by
    simp [LinearEquiv.dualMap_apply, LinearEquiv.smulOfUnit, Units.smul_def]
  rw [h, LinearEquiv.map_smul]
  rfl

/-- **`Resp762` cannot hold for all Serre inputs**: if it holds for `sL` and for `sL ≫ c`, with
the same `sD`, `sO`, then `c² = 1`. -/
theorem resp762_rescale (t : C.A01ˣ) (sL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam)
    (sD : (C.L (w * (w * t⁻¹)⁻¹)).lam ≃ₗ[R] (C.L (w * t⁻¹)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) (c : Rˣ) (h : Resp762 C t sL sD sO)
    (h' : Resp762 C t (sL.trans (LinearEquiv.smulOfUnit c)) sD sO) : c ^ 2 = 1 := by
  obtain ⟨ε, hε, he⟩ := h
  obtain ⟨ε', hε', he'⟩ := h'
  rw [mDetDual_trans_smul, var2Pr_trans_smul, he] at he'
  have key : ε = ε' * c := by
    refine unit_eq_of_trans_smul ((mDetDual (C.L 1) (C.L t) (C.L (w * t⁻¹)) sL).trans
      (var2Pr C sL sO)) (he'.trans (LinearEquiv.ext fun x => ?_))
    simp only [LinearEquiv.trans_apply, smulOfUnit_val_smul, LinearEquiv.map_smul, smul_smul]
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right, mul_comm c ε']
  have hc : c = ε * ε'⁻¹ := by rw [key, mul_comm ε', mul_assoc, mul_inv_cancel, mul_one]
  rw [hc, mul_pow, inv_pow, hε, hε', inv_one, one_mul]

/-- **`Resp761` cannot hold for all Serre inputs**: if it holds for `sA` and for `sA ≫ c`, with
the same `sB`, `sAB`, `sO`, then `c² = 1`. -/
theorem resp761_rescale (a b : C.A01ˣ) (sA : (C.L (w * a⁻¹)).lam ≃ₗ[R] (C.L a).lam)
    (sB : (C.L (w * b⁻¹)).lam ≃ₗ[R] (C.L b).lam)
    (sAB : (C.L (w * (a * b)⁻¹)).lam ≃ₗ[R] (C.L (a * b)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) (c : Rˣ) (h : Resp761 C a b sA sB sAB sO)
    (h' : Resp761 C a b (sA.trans (LinearEquiv.smulOfUnit c)) sB sAB sO) : c ^ 2 = 1 := by
  obtain ⟨ε, hε, he⟩ := h
  obtain ⟨ε', hε', he'⟩ := h'
  rw [var2Pr_trans_smul, congr_trans_smul_left, congr_trans_smul_left, he] at he'
  haveI i1 : Module.Invertible R (C.pr a (a * w⁻¹) ⊗[R] C.pr b (b * w⁻¹)) :=
    Module.Invertible.instTensorProduct (R := R) (M := C.pr a (a * w⁻¹)) (N := C.pr b (b * w⁻¹))
  haveI i2 : Module.Invertible R (C.pr a b ⊗[R] C.pr b a) :=
    Module.Invertible.instTensorProduct (R := R) (M := C.pr a b) (N := C.pr b a)
  haveI : Module.Invertible R ((C.pr a (a * w⁻¹) ⊗[R] C.pr b (b * w⁻¹)) ⊗[R]
      (C.pr a b ⊗[R] C.pr b a)) :=
    Module.Invertible.instTensorProduct (R := R) (M := C.pr a (a * w⁻¹) ⊗[R] C.pr b (b * w⁻¹))
      (N := C.pr a b ⊗[R] C.pr b a)
  have key : ε = ε' * c⁻¹ := by
    exact unit_eq_of_comp _ _ he'
  have hc : c = ε⁻¹ * ε' := by rw [key, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rw [hc, mul_pow, inv_pow, hε, hε', inv_one, one_mul]

end RR.P1C
end ArithCoh.Deligne
