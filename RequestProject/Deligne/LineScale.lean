import RequestProject.Deligne.Var2Lines

/-!
# Rescaling and naturality of line assemblies (D3d-4)

Abstract line algebra over any commutative ring `R`:
* `arrowCongr_smul`: rescaling the equivalences of `arrowCongr` rescales it;
* `homCancel_natural`, `homCancel_symm_natural`: `homCancel` is natural in the cancelled line;
* `congr_refl_smul`, `congr_refl_smul'`: rescaling a factor of `TensorProduct.congr`;
* `assembly_smul`, `assembly_natural`: the same for assemblies `T ∘ arrowCongr α β`;
* `var2Lines_smul`, `var2LinesN`, `var2LinesN_eq`, `var2LinesN_eq_trans`, `var2LinesN_eq_self`:
  rescaling the two steps of D4c-1's VAR2
  assembly by `c`, `d` rescales it by `c d⁻¹`.
-/

noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R]

section Scal
variable {A B A' B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']

/-- `arrowCongr` with rescaled equivalences. -/
lemma arrowCongr_smul (α α' : A ≃ₗ[R] A') (β β' : B ≃ₗ[R] B') (c d : Rˣ)
    (hα : ∀ x, α' x = (d : R) • α x) (hβ : ∀ y, β' y = (c : R) • β y) (F : A →ₗ[R] B) :
    LinearEquiv.arrowCongr α' β' F = ((c * d⁻¹ : Rˣ) : R) • LinearEquiv.arrowCongr α β F := by
  ext x
  have hs : α'.symm x = ((d⁻¹ : Rˣ) : R) • α.symm x := by
    apply α'.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hα, LinearEquiv.apply_symm_apply, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simp only [LinearEquiv.arrowCongr_apply, LinearMap.smul_apply, hs, map_smul, hβ, smul_smul,
    Units.val_mul]

end Scal

section Nat
variable {Λ Λ' A B : Type u} [AddCommGroup Λ] [Module R Λ] [AddCommGroup Λ'] [Module R Λ']
  [Module.Invertible R Λ] [Module.Invertible R Λ'] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- `homCancel f (l ⊗ a) = l ⊗ f a` (same as `Reciprocity`'s `homCancel_tmul`, kept local so
that this module sits below the moving lemma). -/
lemma homCancel_tmul' (f : A →ₗ[R] B) (l : Λ) (a : A) :
    homCancel (Λ := Λ) A B f (l ⊗ₜ a) = l ⊗ₜ f a := by
  simp [homCancel, TensorProduct.liftAux_tmul]

/-- **`homCancel` is natural in the cancelled line.** -/
lemma homCancel_natural (ψ : Λ ≃ₗ[R] Λ') (G : A →ₗ[R] B) :
    homCancel (Λ := Λ') A B G = LinearEquiv.arrowCongr (TensorProduct.congr ψ (LinearEquiv.refl R A))
      (TensorProduct.congr ψ (LinearEquiv.refl R B)) (homCancel (Λ := Λ) A B G) := by
  refine TensorProduct.ext' fun x a => ?_
  rw [homCancel_tmul', LinearEquiv.arrowCongr_apply, TensorProduct.congr_symm_tmul, homCancel_tmul',
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
  rfl

lemma homCancel_symm_natural (ψ : Λ ≃ₗ[R] Λ') (K : Λ ⊗[R] A →ₗ[R] Λ ⊗[R] B) :
    (homCancel (Λ := Λ') A B).symm (LinearEquiv.arrowCongr
      (TensorProduct.congr ψ (LinearEquiv.refl R A)) (TensorProduct.congr ψ (LinearEquiv.refl R B)) K) =
      (homCancel (Λ := Λ) A B).symm K := by
  rw [LinearEquiv.symm_apply_eq, homCancel_natural ψ, LinearEquiv.apply_symm_apply]

end Nat

section Generic
lemma congr_refl_smul {A A' B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup A']
    [Module R A'] [AddCommGroup B] [Module R B] (a a' : A ≃ₗ[R] A') (c : R)
    (h : ∀ y, a' y = c • a y) (z : A ⊗[R] B) :
    TensorProduct.congr a' (LinearEquiv.refl R B) z = c • TensorProduct.congr a (LinearEquiv.refl R B) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]
  | tmul y b => rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, h, TensorProduct.smul_tmul']

variable {A B A' B' C C' Z : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C] [Module R C]
  [AddCommGroup C'] [Module R C'] [AddCommGroup Z] [Module R Z]

/-- **Rescaling an assembly** `T ∘ arrowCongr α β`. -/
theorem assembly_smul (α α' : A ≃ₗ[R] A') (β β' : B ≃ₗ[R] B') (T : (A' →ₗ[R] B') ≃ₗ[R] Z)
    (c d : Rˣ) (hα : ∀ x, α' x = (d : R) • α x) (hβ : ∀ y, β' y = (c : R) • β y) (F : A →ₗ[R] B) :
    ((LinearEquiv.arrowCongr α' β').trans T) F =
      ((c * d⁻¹ : Rˣ) : R) • ((LinearEquiv.arrowCongr α β).trans T) F := by
  rw [LinearEquiv.trans_apply, arrowCongr_smul α α' β β' c d hα hβ, map_smul]; rfl

/-- **Naturality of an assembly** `T ∘ arrowCongr α β`. -/
theorem assembly_natural {A0 B0 A0' B0' : Type u} [AddCommGroup A0] [Module R A0]
    [AddCommGroup B0] [Module R B0] [AddCommGroup A0'] [Module R A0'] [AddCommGroup B0']
    [Module R B0'] (φA : A0 ≃ₗ[R] A0') (φB : B0 ≃ₗ[R] B0')
    (α : A0 ≃ₗ[R] A) (β : B0 ≃ₗ[R] B) (α' : A0' ≃ₗ[R] A') (β' : B0' ≃ₗ[R] B')
    (ψA : A ≃ₗ[R] A') (ψB : B ≃ₗ[R] B') (T : (A →ₗ[R] B) ≃ₗ[R] Z) (T' : (A' →ₗ[R] B') ≃ₗ[R] Z)
    (hα : φA.trans α' = α.trans ψA) (hβ : φB.trans β' = β.trans ψB)
    (hT : ∀ K, T' (LinearEquiv.arrowCongr ψA ψB K) = T K) (F : A0 →ₗ[R] B0) :
    ((LinearEquiv.arrowCongr α' β').trans T') (LinearEquiv.arrowCongr φA φB F) =
      ((LinearEquiv.arrowCongr α β).trans T) F := by
  have : LinearEquiv.arrowCongr α' β' (LinearEquiv.arrowCongr φA φB F) =
      LinearEquiv.arrowCongr ψA ψB (LinearEquiv.arrowCongr α β F) := by
    calc _ = LinearEquiv.arrowCongr (φA.trans α') (φB.trans β') F := rfl
      _ = LinearEquiv.arrowCongr (α.trans ψA) (β.trans ψB) F := by rw [hα, hβ]
      _ = _ := rfl
  rw [LinearEquiv.trans_apply, this, hT]; rfl

lemma congr_refl_smul' {A A' B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup A']
    [Module R A'] [AddCommGroup B] [Module R B] (a a' : A ≃ₗ[R] A') (c : R)
    (h : ∀ y, a' y = c • a y) (z : B ⊗[R] A) :
    TensorProduct.congr (LinearEquiv.refl R B) a' z = c • TensorProduct.congr (LinearEquiv.refl R B) a z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]
  | tmul b y => rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, h, TensorProduct.tmul_smul]



end Generic

section Signs

/-- `(−1)^{ak} ((−1)^{bk})⁻¹ = (−1)^{(a+b)k}` in `Rˣ`. -/
lemma neg_one_units_ratio' (a b k : ℕ) :
    (-1 : Rˣ) ^ (a * k) * ((-1 : Rˣ) ^ (b * k))⁻¹ = (-1 : Rˣ) ^ ((a + b) * k) := by
  rw [← inv_pow, inv_neg_one, ← pow_add, ← add_mul]

lemma neg_one_units_ratio_one (a b k : ℕ) (h : Even ((a + b) * k)) :
    (-1 : Rˣ) ^ (a * k) * ((-1 : Rˣ) ^ (b * k))⁻¹ = 1 := by
  rw [neg_one_units_ratio', h.neg_one_pow]

end Signs

section Var2
variable {LO LL Lw LwL X NL Nω : Type u} [AddCommGroup LO] [Module R LO] [AddCommGroup LL]
  [Module R LL] [AddCommGroup Lw] [Module R Lw] [AddCommGroup LwL] [Module R LwL]
  [AddCommGroup X] [Module R X] [AddCommGroup NL] [Module R NL] [AddCommGroup Nω] [Module R Nω]
  [Module.Invertible R LO] [Module.Invertible R LwL] [Module.Invertible R X]
  [Module.Invertible R Nω]

/-- **Rescaling the two steps of the VAR2 assembly** by `c` (for `L`) and `d` (for `ω`) rescales
it by `c d⁻¹`. -/
theorem var2Lines_smul (aL aL' : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL))
    (aω aω' : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω)) (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) (c d : Rˣ)
    (hL : ∀ y, aL' y = (c : R) • aL y) (hω : ∀ y, aω' y = (d : R) • aω y)
    (z : (LO →ₗ[R] LL) ⊗[R] (LO →ₗ[R] LL)) :
    var2Lines aL' aω' s1 s0 z = ((c * d⁻¹ : Rˣ) : R) • var2Lines aL aω s1 s0 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]
  | tmul F G =>
    have h1 : LinearEquiv.arrowCongr (LinearEquiv.refl R LO) aL' F =
        ((c * (1 : Rˣ)⁻¹ : Rˣ) : R) • LinearEquiv.arrowCongr (LinearEquiv.refl R LO) aL F :=
      arrowCongr_smul _ _ _ _ c 1 (fun x => by simp) hL F
    have h2 : ∀ K : Lw →ₗ[R] LwL, LinearEquiv.arrowCongr aω' (LinearEquiv.refl R LwL) K =
        (((1 : Rˣ) * d⁻¹ : Rˣ) : R) • LinearEquiv.arrowCongr aω (LinearEquiv.refl R LwL) K :=
      fun K => arrowCongr_smul _ _ _ _ 1 d hω (fun y => by simp) K
    simp only [var2Lines, LinearEquiv.trans_apply, TensorProduct.congr_tmul, h1, h2, map_smul,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [← TensorProduct.smul_tmul', LinearEquiv.map_smul, LinearEquiv.map_smul]
    congr 1
    simp [mul_comm]

/-- The VAR2 assembly with its two steps rescaled by units `c`, `d`. -/
def var2LinesN (aL : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL)) (aω : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω))
    (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) (c d : Rˣ) :
    (LO →ₗ[R] LL) ⊗[R] (LO →ₗ[R] LL) ≃ₗ[R] (Nω →ₗ[R] NL) :=
  var2Lines (aL.trans (LinearEquiv.smulOfUnit c)) (aω.trans (LinearEquiv.smulOfUnit d)) s1 s0

theorem var2LinesN_eq (aL : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL)) (aω : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω))
    (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) (c d : Rˣ) (z : (LO →ₗ[R] LL) ⊗[R] (LO →ₗ[R] LL)) :
    var2LinesN aL aω s1 s0 c d z = ((c * d⁻¹ : Rˣ) : R) • var2Lines aL aω s1 s0 z :=
  var2Lines_smul _ _ _ _ _ _ c d (fun _ => rfl) (fun _ => rfl) z

/-- `var2LinesN` as a `LinearEquiv`: `var2Lines` followed by the scalar `u = c d⁻¹`. Stated at the
level of equivalences, so that instances only have to be matched once (in the declared types). -/
theorem var2LinesN_eq_trans (aL : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL))
    (aω : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω)) (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) (c d u : Rˣ)
    (h : c * d⁻¹ = u) :
    var2LinesN aL aω s1 s0 c d = (var2Lines aL aω s1 s0).trans (LinearEquiv.smulOfUnit u) :=
  LinearEquiv.ext fun z => by
    rw [var2LinesN_eq, ← h]; rfl

theorem var2LinesN_eq_self (aL : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL))
    (aω : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω)) (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) (c d : Rˣ)
    (h : c * d⁻¹ = 1) : var2LinesN aL aω s1 s0 c d = var2Lines aL aω s1 s0 :=
  LinearEquiv.ext fun z => by
    rw [var2LinesN_eq, h, Units.val_one, one_smul]

end Var2

end ArithCoh.Deligne
