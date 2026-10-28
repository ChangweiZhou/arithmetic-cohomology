import RequestProject.Deligne.Reciprocity

/-!
# The canonical biadditivity isomorphism of `⟨ , ⟩` (D3d-3)

On a curve finite and locally free over `ℙ¹_R` (`P1Cover`, connected base), a **presentation**
`P` of a chart-trivial line bundle `L_t` (`Pres t`) is a moving section `ξ` of `L_{t xⁿ}` together
with the denominator section `eₙ = (x₀ⁿ, 1)` of `L_{xⁿ}`. Going down along `ξ` and up along `eₙ`
(D3d-2c's frame steps) gives `Φ_P(x) : λ(L_x) ⊗ det(div ξ) ≃ λ(L_{xt}) ⊗ det(div eₙ)` for every
`x`. Pairing `Φ_P(x)` with `Φ_P(1)` and cancelling `det(div eₙ)` (`pairOf`) gives a generator
`presElt P x` of `⟨L_x, L_t⟩`, and `presBiadd P a b` sends `presElt P (ab)` to
`presElt P a ⊗ presElt P b`.

* `presElt_same_n`: two presentations with the same `n` change all `presElt P x` by a
  **character** `χ(x)` (D3d-2c's `reciprocity`);
* `presElt_mulE`: refining `P` by `eₘ` does not change `presElt P x`;
* **`presBiadd_indep`**: `presBiadd P a b` does not depend on `P`. Hence `canonBiadd`, the
  canonical biadditivity isomorphism `⟨L_a ⊗ L_b, L_t⟩ ≃ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩`
  (`canonBiadd_eq`, `canonBiadd_elt`).

The single generators `presElt P x` are **not** canonical: they move by the character `χ`. Only
the biadditivity isomorphism built from them is canonical.

The abstract part (`cancelEquiv`, `pairOf`, `pairOf_compare`, `lineOfIso`, `biaddOf`,
`biaddOf_indep`) is plain line algebra over any commutative ring.
-/

noncomputable section

open TensorProduct Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Cancelling an invertible factor; the pairing element of two presentations -/

section PairOf

variable {R : Type u} [CommRing R]

lemma homCancel_inj' {Λ A B : Type u} [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f g : A →ₗ[R] B)
    (h : ∀ (l : Λ) (a : A), l ⊗ₜ[R] f a = l ⊗ₜ[R] g a) : f = g :=
  (homCancel (Λ := Λ) A B).injective
    (TensorProduct.ext' fun l a => by rw [homCancel_tmul, homCancel_tmul, h])

/-- Cancel an invertible factor: `Λ ⊗ X ≃ Λ ⊗ Y` gives `X ≃ Y`. -/
def cancelEquiv {Λ X Y : Type u} [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (E : Λ ⊗[R] X ≃ₗ[R] Λ ⊗[R] Y) :
    X ≃ₗ[R] Y :=
  LinearEquiv.ofLinear ((homCancel (Λ := Λ) X Y).symm E.toLinearMap)
    ((homCancel (Λ := Λ) Y X).symm E.symm.toLinearMap)
    (homCancel_inj' (Λ := Λ) _ _ fun l y => by
      have h1 := LinearMap.congr_fun ((homCancel (Λ := Λ) X Y).apply_symm_apply E.toLinearMap)
        (l ⊗ₜ ((homCancel (Λ := Λ) Y X).symm E.symm.toLinearMap y))
      have h2 := LinearMap.congr_fun ((homCancel (Λ := Λ) Y X).apply_symm_apply
        E.symm.toLinearMap) (l ⊗ₜ y)
      rw [homCancel_tmul] at h1 h2
      rw [LinearMap.comp_apply, h1, LinearMap.id_apply, h2]
      exact E.apply_symm_apply _)
    (homCancel_inj' (Λ := Λ) _ _ fun l x => by
      have h1 := LinearMap.congr_fun ((homCancel (Λ := Λ) Y X).apply_symm_apply
        E.symm.toLinearMap) (l ⊗ₜ ((homCancel (Λ := Λ) X Y).symm E.toLinearMap x))
      have h2 := LinearMap.congr_fun ((homCancel (Λ := Λ) X Y).apply_symm_apply E.toLinearMap)
        (l ⊗ₜ x)
      rw [homCancel_tmul] at h1 h2
      rw [LinearMap.comp_apply, h1, LinearMap.id_apply, h2]
      exact E.symm_apply_apply _)

lemma cancelEquiv_spec {Λ X Y : Type u} [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (E : Λ ⊗[R] X ≃ₗ[R] Λ ⊗[R] Y)
    (l : Λ) (x : X) : l ⊗ₜ cancelEquiv E x = E (l ⊗ₜ x) := by
  have h := LinearMap.congr_fun ((homCancel (Λ := Λ) X Y).apply_symm_apply E.toLinearMap) (l ⊗ₜ x)
  rw [homCancel_tmul] at h
  exact h

variable {L1 M1 L2 M2 A B : Type u} [AddCommGroup L1] [Module R L1] [AddCommGroup M1]
  [Module R M1] [AddCommGroup L2] [Module R L2] [AddCommGroup M2] [Module R M2]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- `B ⊗ (L₁ ⊗ M₂) ≃ L₁ ⊗ (M₂ ⊗ B)`. -/
def shL : B ⊗[R] (L1 ⊗[R] M2) ≃ₗ[R] L1 ⊗[R] (M2 ⊗[R] B) :=
  (TensorProduct.comm R B (L1 ⊗[R] M2)).trans (TensorProduct.assoc R L1 M2 B)

/-- `L₂ ⊗ (M₁ ⊗ B) ≃ B ⊗ (M₁ ⊗ L₂)`. -/
def shR : L2 ⊗[R] (M1 ⊗[R] B) ≃ₗ[R] B ⊗[R] (M1 ⊗[R] L2) :=
  (TensorProduct.assoc R L2 M1 B).symm.trans ((TensorProduct.comm R (L2 ⊗[R] M1) B).trans
    (TensorProduct.congr (LinearEquiv.refl R B) (TensorProduct.comm R L2 M1)))

@[simp] lemma shL_tmul (β : B) (l : L1) (m : M2) :
    shL (R := R) (β ⊗ₜ (l ⊗ₜ m)) = l ⊗ₜ (m ⊗ₜ β) := rfl

@[simp] lemma shR_tmul (l : L2) (m : M1) (β : B) :
    shR (R := R) (l ⊗ₜ (m ⊗ₜ β)) = β ⊗ₜ (m ⊗ₜ l) := rfl

/-- `E(f, g) : B ⊗ (L₁ ⊗ M₂) ≃ B ⊗ (M₁ ⊗ L₂)` for `f : L₁ ⊗ A ≃ M₁ ⊗ B`, `g : L₂ ⊗ A ≃ M₂ ⊗ B`. -/
def pairE (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B) :
    B ⊗[R] (L1 ⊗[R] M2) ≃ₗ[R] B ⊗[R] (M1 ⊗[R] L2) :=
  shL.trans ((TensorProduct.congr (LinearEquiv.refl R L1) g.symm).trans
    ((TensorProduct.leftComm R L1 L2 A).trans
      ((TensorProduct.congr (LinearEquiv.refl R L2) f).trans shR)))

lemma pairE_tmul (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B) (β : B)
    (l : L1) (m : M2) :
    pairE f g (β ⊗ₜ (l ⊗ₜ m)) = shR (TensorProduct.map LinearMap.id f.toLinearMap
      (TensorProduct.leftComm R L1 L2 A (l ⊗ₜ g.symm (m ⊗ₜ β)))) := rfl

variable [Module.Invertible R B]

/-- **The pairing element** `L₁ ⊗ M₂ ≃ M₁ ⊗ L₂` of `f : L₁ ⊗ A ≃ M₁ ⊗ B` and
`g : L₂ ⊗ A ≃ M₂ ⊗ B`: `g⁻¹` then `f`, with `B` cancelled. -/
def pairOf (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B) :
    L1 ⊗[R] M2 ≃ₗ[R] M1 ⊗[R] L2 :=
  cancelEquiv (pairE f g)

lemma pairOf_spec (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B) (β : B)
    (x : L1 ⊗[R] M2) : β ⊗ₜ pairOf f g x = pairE f g (β ⊗ₜ x) :=
  cancelEquiv_spec _ β x

variable {A' B' C : Type u} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [Module.Invertible R B'] [AddCommGroup C] [Module R C]

/-- **Comparison of pairing elements.** If `f'`, `g'` are obtained from `f`, `g` by a change
`j_A : A ⊗ C → A'`, `j_B : B ⊗ C → B'` (`j_B` onto) of the auxiliary lines, with a scalar `c` on
`f` only, then `c · pairOf f' g' = pairOf f g`. -/
theorem pairOf_compare (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B)
    (f' : L1 ⊗[R] A' ≃ₗ[R] M1 ⊗[R] B') (g' : L2 ⊗[R] A' ≃ₗ[R] M2 ⊗[R] B')
    (jA : A ⊗[R] C →ₗ[R] A') (jB : B ⊗[R] C →ₗ[R] B') (hjB : Function.Surjective jB) (c : R)
    (hf : ∀ l α γ, c • f' (l ⊗ₜ jA (α ⊗ₜ γ)) =
      jB.lTensor M1 (TensorProduct.assoc R M1 B C (f (l ⊗ₜ α) ⊗ₜ γ)))
    (hg : ∀ m α γ, g' (m ⊗ₜ jA (α ⊗ₜ γ)) =
      jB.lTensor M2 (TensorProduct.assoc R M2 B C (g (m ⊗ₜ α) ⊗ₜ γ)))
    (x : L1 ⊗[R] M2) : c • pairOf f' g' x = pairOf f g x := by
  -- `g'` on general elements
  have hg1 : ∀ (Y : L2 ⊗[R] A) (γ : C), g' (jA.lTensor L2 (TensorProduct.assoc R L2 A C (Y ⊗ₜ γ))) =
      jB.lTensor M2 (TensorProduct.assoc R M2 B C (g Y ⊗ₜ γ)) := by
    intro Y γ
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul m α => exact hg m α γ
  have hgs : ∀ (m : M2) (β : B) (γ : C), g'.symm (m ⊗ₜ jB (β ⊗ₜ γ)) =
      jA.lTensor L2 (TensorProduct.assoc R L2 A C (g.symm (m ⊗ₜ β) ⊗ₜ γ)) := by
    intro m β γ
    rw [LinearEquiv.symm_apply_eq, hg1, LinearEquiv.apply_symm_apply]
    rfl
  -- the key identity for `E`
  let Ψ : C → B ⊗[R] (M1 ⊗[R] L2) →ₗ[R] B' ⊗[R] (M1 ⊗[R] L2) := fun γ =>
    (jB ∘ₗ (TensorProduct.mk R B C).flip γ).rTensor _
  have hE : ∀ (β : B) (γ : C) (z : L1 ⊗[R] M2),
      c • pairE f' g' (jB (β ⊗ₜ γ) ⊗ₜ z) = Ψ γ (pairE f g (β ⊗ₜ z)) := by
    intro β γ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, smul_add, ha, hb]
    | tmul l m =>
      rw [pairE_tmul, pairE_tmul, hgs]
      generalize g.symm (m ⊗ₜ β) = Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [add_tmul, tmul_add, map_add, smul_add, ha, hb]
      | tmul l2 α =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.leftComm_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
        rw [← map_smul, ← tmul_smul, hf]
        generalize f (l ⊗ₜ α) = F
        induction F using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
        | tmul m1 β1 => rfl
  have key : (c • (pairOf f' g').toLinearMap) = (pairOf f g).toLinearMap := by
    apply homCancel_inj' (Λ := B')
    intro β' z
    obtain ⟨w, rfl⟩ := hjB β'
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
    | tmul β γ =>
      rw [LinearMap.smul_apply, LinearEquiv.coe_coe, tmul_smul, pairOf_spec, hE,
        LinearEquiv.coe_coe, ← pairOf_spec]
      rfl
  exact LinearMap.congr_fun key x

omit [Module.Invertible R B] [Module.Invertible R B'] in
lemma lTensor_rid_assoc {M : Type u} [AddCommGroup M] [Module R M] (jB : B →ₗ[R] B')
    (F : M ⊗[R] B) (γ : R) :
    (jB ∘ₗ (TensorProduct.rid R B).toLinearMap).lTensor M (TensorProduct.assoc R M B R (F ⊗ₜ γ)) =
      γ • jB.lTensor M F := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, smul_add, ha, hb]
  | tmul m β => simp [tmul_smul]

/-- `pairOf_compare` without the auxiliary factor (`C = R`). -/
theorem pairOf_compare_lin (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B)
    (f' : L1 ⊗[R] A' ≃ₗ[R] M1 ⊗[R] B') (g' : L2 ⊗[R] A' ≃ₗ[R] M2 ⊗[R] B')
    (jA : A →ₗ[R] A') (jB : B →ₗ[R] B') (hjB : Function.Surjective jB) (c : R)
    (hf : ∀ l α, c • f' (l ⊗ₜ jA α) = jB.lTensor M1 (f (l ⊗ₜ α)))
    (hg : ∀ m α, g' (m ⊗ₜ jA α) = jB.lTensor M2 (g (m ⊗ₜ α)))
    (x : L1 ⊗[R] M2) : c • pairOf f' g' x = pairOf f g x := by
  refine pairOf_compare f g f' g' (C := R) (jA ∘ₗ (TensorProduct.rid R A).toLinearMap)
    (jB ∘ₗ (TensorProduct.rid R B).toLinearMap)
    (hjB.comp (TensorProduct.rid R B).surjective) c (fun l α γ => ?_) (fun m α γ => ?_) x
  · rw [lTensor_rid_assoc, ← hf, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, map_smul, tmul_smul, map_smul, smul_comm]
  · rw [lTensor_rid_assoc, ← hg, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, map_smul, tmul_smul, map_smul]

omit [Module.Invertible R B'] in
/-- `pairOf_compare_lin` with the same `B`. -/
theorem pairOf_compare_same (f : L1 ⊗[R] A ≃ₗ[R] M1 ⊗[R] B) (g : L2 ⊗[R] A ≃ₗ[R] M2 ⊗[R] B)
    (f' : L1 ⊗[R] A' ≃ₗ[R] M1 ⊗[R] B) (g' : L2 ⊗[R] A' ≃ₗ[R] M2 ⊗[R] B)
    (jA : A →ₗ[R] A') (c : R) (hf : ∀ l α, c • f' (l ⊗ₜ jA α) = f (l ⊗ₜ α))
    (hg : ∀ m α, g' (m ⊗ₜ jA α) = g (m ⊗ₜ α)) (x : L1 ⊗[R] M2) :
    c • pairOf f' g' x = pairOf f g x :=
  pairOf_compare_lin f g f' g' jA LinearMap.id Function.surjective_id c
    (fun l α => by rw [hf, LinearMap.lTensor_id, LinearMap.id_apply])
    (fun m α => by rw [hg, LinearMap.lTensor_id, LinearMap.id_apply]) x

end PairOf

/-! ### Lines generated by an isomorphism; biadditivity from pairing elements -/

section LineOfIso

variable {R : Type u} [CommRing R]

/-- `R ≃ Hom(L, M)`, `r ↦ r · e`, for an isomorphism `e : L ≃ M` of invertible modules. -/
def lineOfIso {L M : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
    [AddCommGroup M] [Module R M] (e : L ≃ₗ[R] M) : R ≃ₗ[R] (L →ₗ[R] M) :=
  (endLineEquiv L).trans (LinearEquiv.arrowCongr (LinearEquiv.refl R L) e)

lemma lineOfIso_apply {L M : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
    [AddCommGroup M] [Module R M] (e : L ≃ₗ[R] M) (r : R) :
    lineOfIso e r = r • e.toLinearMap :=
  LinearMap.ext fun x => by
    simp [lineOfIso, endLineEquiv, LinearEquiv.arrowCongr_apply]

variable {La Ma Lb Mb Lab Mab : Type u} [AddCommGroup La] [Module R La] [Module.Invertible R La]
  [AddCommGroup Ma] [Module R Ma] [AddCommGroup Lb] [Module R Lb] [Module.Invertible R Lb]
  [AddCommGroup Mb] [Module R Mb] [AddCommGroup Lab] [Module R Lab] [Module.Invertible R Lab]
  [AddCommGroup Mab] [Module R Mab]

/-- **Biadditivity from pairing elements**: `Hom(L_{ab}, M_{ab}) ≃ Hom(L_a, M_a) ⊗ Hom(L_b, M_b)`
sending `e_{ab}` to `e_a ⊗ e_b`. -/
def biaddOf (eab : Lab ≃ₗ[R] Mab) (ea : La ≃ₗ[R] Ma) (eb : Lb ≃ₗ[R] Mb) :
    (Lab →ₗ[R] Mab) ≃ₗ[R] (La →ₗ[R] Ma) ⊗[R] (Lb →ₗ[R] Mb) :=
  (lineOfIso eab).symm.trans ((TensorProduct.lid R R).symm.trans
    (TensorProduct.congr (lineOfIso ea) (lineOfIso eb)))

lemma biaddOf_lineOfIso (eab : Lab ≃ₗ[R] Mab) (ea : La ≃ₗ[R] Ma) (eb : Lb ≃ₗ[R] Mb) (s : R) :
    biaddOf eab ea eb (lineOfIso eab s) = lineOfIso ea 1 ⊗ₜ lineOfIso eb s := by
  simp [biaddOf]

lemma biaddOf_self (eab : Lab ≃ₗ[R] Mab) (ea : La ≃ₗ[R] Ma) (eb : Lb ≃ₗ[R] Mb) :
    biaddOf eab ea eb eab.toLinearMap = ea.toLinearMap ⊗ₜ eb.toLinearMap := by
  have h := biaddOf_lineOfIso eab ea eb 1
  simp only [lineOfIso_apply, one_smul] at h
  exact h

/-- **Independence**: rescaling the pairing elements by a multiplicative family of units does not
change `biaddOf`. -/
theorem biaddOf_indep (eab eab' : Lab ≃ₗ[R] Mab) (ea ea' : La ≃ₗ[R] Ma) (eb eb' : Lb ≃ₗ[R] Mb)
    (κab κa κb : Rˣ) (hab : (κab : R) • eab'.toLinearMap = eab.toLinearMap)
    (ha : (κa : R) • ea'.toLinearMap = ea.toLinearMap)
    (hb : (κb : R) • eb'.toLinearMap = eb.toLinearMap) (hκ : κab = κa * κb) :
    biaddOf eab' ea' eb' = biaddOf eab ea eb := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨s, rfl⟩ := (lineOfIso eab).surjective z
  have hz : lineOfIso eab s = lineOfIso eab' (s * κab) := by
    rw [lineOfIso_apply, lineOfIso_apply, ← hab, smul_smul]
  rw [biaddOf_lineOfIso, hz, biaddOf_lineOfIso, lineOfIso_apply, lineOfIso_apply,
    lineOfIso_apply, lineOfIso_apply, ← ha, ← hb, one_smul, TensorProduct.smul_tmul, smul_smul,
    smul_smul, hκ, Units.val_mul, show s * (↑κa * ↑κb) = ↑κa * (s * ↑κb) by ring]
  rw [one_mul, TensorProduct.smul_tmul, smul_smul]

end LineOfIso


/-! ### The canonical biadditivity on curves finite over `ℙ¹_R` -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

set_option maxRecDepth 8000 in
variable {C} in
/-- `reciprocity` at any `v = y u`. -/
lemma reciprocity' {u : C.A01ˣ} (ξ ξ' : C.MovSec u) (y v : C.A01ˣ) (hv : (v : C.A01) = y * u)
    (φ : (C.L y).lam) (α : ξ.Δ) :
    fstep ξ' y v hv ((fstep ξ y v hv).symm (φ ⊗ₜ α)) = chi ξ ξ' y • (φ ⊗ₜ ratio ξ ξ' 1 α) := by
  obtain rfl : v = y * u := Units.ext (hv.trans (Units.val_mul _ _).symm)
  exact reciprocity ξ ξ' y φ α

set_option maxRecDepth 8000 in
variable {C} in
/-- `reciprocity` at `y = 1`, where `χ(1) = 1`. -/
lemma reciprocity1 {u : C.A01ˣ} (ξ ξ' : C.MovSec u) (v : C.A01ˣ) (hv : (v : C.A01) = ↑(1 : C.A01ˣ) * u)
    (φ : (C.L 1).lam) (α : ξ.Δ) :
    fstep ξ' 1 v hv ((fstep ξ 1 v hv).symm (φ ⊗ₜ α)) = φ ⊗ₜ ratio ξ ξ' 1 α := by
  rw [reciprocity', chi_one, one_smul]

variable {C} in
/-- `χ` as a unit-valued character. -/
def chiU {u : C.A01ˣ} (ξ ξ' : C.MovSec u) (y : C.A01ˣ) : Rˣ :=
  ⟨chi ξ ξ' y, chi ξ ξ' y⁻¹, by rw [← chi_mul, mul_inv_cancel, chi_one],
    by rw [← chi_mul, inv_mul_cancel, chi_one]⟩

/-- **A presentation of `L_t`**: a moving section `ξ` of `L_W`, `W = t xⁿ`; the denominator is the
section `eₙ = (x₀ⁿ, 1)` of `L_{xⁿ}` (`L_t ≅ 𝒪(div ξ − n·[x₀ = 0])`). -/
structure Pres (t : C.A01ˣ) where
  n : ℕ
  W : C.A01ˣ
  hW : (W : C.A01) = ↑t * ↑(C.xU ^ n)
  ξ : C.MovSec W

variable {C}

lemma presV {t : C.A01ˣ} (P : C.Pres t) (x X : C.A01ˣ) (hX : (X : C.A01) = ↑x * ↑t) :
    ((X * C.xU ^ P.n : C.A01ˣ) : C.A01) = ↑x * ↑P.W := by
  rw [Units.val_mul, hX, P.hW]; ring

/-- `Φ_P(x) : λ(L_x) ⊗ det(div ξ) ≃ λ(L_{xt}) ⊗ det(div eₙ)`: down along `ξ`, up along `eₙ`. -/
def presΦ {t : C.A01ˣ} (P : C.Pres t) (x X : C.A01ˣ) (hX : (X : C.A01) = ↑x * ↑t) :
    (C.L x).lam ⊗[R] P.ξ.Δ ≃ₗ[R] (C.L X).lam ⊗[R] (C.eSec P.n).Δ :=
  (fstep P.ξ x (X * C.xU ^ P.n) (presV P x X hX)).symm.trans
    (fstep (C.eSec P.n) X (X * C.xU ^ P.n) (Units.val_mul _ _))

lemma presΦ_apply {t : C.A01ˣ} (P : C.Pres t) (x X : C.A01ˣ) (hX : (X : C.A01) = ↑x * ↑t)
    (z : (C.L x).lam ⊗[R] P.ξ.Δ) :
    presΦ P x X hX z = fstep (C.eSec P.n) X (X * C.xU ^ P.n) (Units.val_mul _ _)
      ((fstep P.ξ x (X * C.xU ^ P.n) (presV P x X hX)).symm z) := rfl

/-- **The pairing element** of a presentation: `λ(L_x) ⊗ λ(L_t) ≃ λ(L_{xt}) ⊗ λ(𝒪)`, i.e. a
generator of `⟨L_x, L_t⟩`. -/
def presElt {t : C.A01ˣ} (P : C.Pres t) (x : C.A01ˣ) :
    (C.L x).lam ⊗[R] (C.L t).lam ≃ₗ[R] (C.L (x * t)).lam ⊗[R] (C.L 1).lam :=
  pairOf (presΦ P x (x * t) (Units.val_mul _ _)) (presΦ P 1 t (by rw [Units.val_one, one_mul]))

/-- **The biadditivity isomorphism of a presentation**
`⟨L_a ⊗ L_b, L_t⟩ ≃ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩`, sending the pairing element of `ab` to the
product of those of `a` and `b`. -/
def presBiadd {t : C.A01ˣ} (P : C.Pres t) (a b : C.A01ˣ) :
    pairDet (C.L 1) (C.L (a * b)) (C.L t) (C.L (a * b * t)) ≃ₗ[R]
      pairDet (C.L 1) (C.L a) (C.L t) (C.L (a * t)) ⊗[R]
        pairDet (C.L 1) (C.L b) (C.L t) (C.L (b * t)) :=
  biaddOf (presElt P (a * b)) (presElt P a) (presElt P b)

lemma presBiadd_elt {t : C.A01ˣ} (P : C.Pres t) (a b : C.A01ˣ) :
    presBiadd P a b (presElt P (a * b)).toLinearMap =
      (presElt P a).toLinearMap ⊗ₜ (presElt P b).toLinearMap :=
  biaddOf_self _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **Two presentations with the same `n`**: the pairing elements differ by a character. -/
theorem presElt_same_n {t : C.A01ˣ} (P P' : C.Pres t) (hn : P.n = P'.n) :
    ∃ κ : C.A01ˣ → Rˣ, (∀ a b, κ (a * b) = κ a * κ b) ∧
      ∀ x, ((κ x : Rˣ) : R) • (presElt P' x).toLinearMap = (presElt P x).toLinearMap := by
  obtain ⟨n, W, hW, ξ⟩ := P
  obtain ⟨n', W', hW', ξ'⟩ := P'
  dsimp only at hn
  subst hn
  have hWW : W' = W := Units.ext (hW'.trans hW.symm)
  subst W'
  have key : ∀ (x X : C.A01ˣ) (hX : (X : C.A01) = ↑x * ↑t) (l : (C.L x).lam) (α : ξ.Δ),
      chi ξ ξ' x • presΦ ⟨n, W, hW', ξ'⟩ x X hX (l ⊗ₜ ratio ξ ξ' 1 α) =
        presΦ ⟨n, W, hW, ξ⟩ x X hX (l ⊗ₜ α) := by
    intro x X hX l α
    rw [presΦ_apply, presΦ_apply, ← map_smul, ← map_smul]
    congr 1
    rw [← reciprocity' ξ ξ' x (X * C.xU ^ n) (presV ⟨n, W, hW, ξ⟩ x X hX) l α,
      LinearEquiv.symm_apply_apply]
  have key1 : ∀ (X : C.A01ˣ) (hX : (X : C.A01) = ↑(1 : C.A01ˣ) * ↑t) (l : (C.L 1).lam)
      (α : ξ.Δ), presΦ ⟨n, W, hW', ξ'⟩ 1 X hX (l ⊗ₜ ratio ξ ξ' 1 α) =
        presΦ ⟨n, W, hW, ξ⟩ 1 X hX (l ⊗ₜ α) := by
    intro X hX l α
    rw [presΦ_apply, presΦ_apply]
    congr 1
    rw [← reciprocity1 ξ ξ' (X * C.xU ^ n) (presV ⟨n, W, hW, ξ⟩ 1 X hX) l α,
      LinearEquiv.symm_apply_apply]
  refine ⟨chiU ξ ξ', fun a b => Units.ext (chi_mul ξ ξ' a b), fun x => LinearMap.ext fun z => ?_⟩
  exact pairOf_compare_same _ _ _ _ (ratio ξ ξ' 1) _
    (fun l α => key x (x * t) (Units.val_mul _ _) l α)
    (fun m α => key1 t (by rw [Units.val_one, one_mul]) m α) z

/-- Refining a presentation by `eₘ`: `ξ ↦ ξ eₘ`, `n ↦ n + m`. -/
def Pres.mulE {t : C.A01ˣ} (P : C.Pres t) (m : ℕ) : C.Pres t where
  n := P.n + m
  W := P.W * C.xU ^ m
  hW := by rw [Units.val_mul, P.hW, pow_add, Units.val_mul]; ring
  ξ := P.ξ.mul (C.eSec m)

lemma eSec_s0 (n : ℕ) : (C.eSec n).s0 = C.x0 ^ n := rfl

lemma eSec_c (n : ℕ) : (C.eSec n).c = 0 := rfl

lemma eSec_add_d (n m : ℕ) : ((C.eSec n).mul (C.eSec m)).d = (C.eSec (n + m)).d := by
  have h := ((C.eSec n).mul (C.eSec m)).hd
  have hs : ((C.eSec n).mul (C.eSec m)).s0 = (C.eSec (n + m)).s0 := by
    show C.x0 ^ m * C.x0 ^ n = C.x0 ^ (n + m)
    rw [pow_add, mul_comm]
  rw [hs] at h
  exact HasRank.unique h (C.eSec (n + m)).hd

/-- `det(div eₙ) ⊗ det(div eₘ) ≃ det(div eₙ₊ₘ)`. -/
def eMul (n m : ℕ) : (C.eSec n).Δ ⊗[R] (C.eSec m).Δ ≃ₗ[R] (C.eSec (n + m)).Δ :=
  (mulΔ (C.eSec n) (C.eSec m)).trans (movCast ((C.eSec n).mul (C.eSec m)) (C.eSec (n + m))
    (show C.x0 ^ (n + m) = C.x0 ^ m * C.x0 ^ n by rw [pow_add, mul_comm]) (C.eSec_add_d n m))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma presΦ_mulE {t : C.A01ˣ} (P : C.Pres t) (m : ℕ) (x X : C.A01ˣ)
    (hX : (X : C.A01) = ↑x * ↑t) (l : (C.L x).lam) (α : P.ξ.Δ) (γ : (C.eSec m).Δ) :
    presΦ (P.mulE m) x X hX (l ⊗ₜ (mulΔ P.ξ (C.eSec m)).toLinearMap (α ⊗ₜ γ)) =
      (C.eMul P.n m).toLinearMap.lTensor _
        (TensorProduct.assoc R _ _ _ (presΦ P x X hX (l ⊗ₜ α) ⊗ₜ γ)) := by
  have h2 : ((X * C.xU ^ (P.n + m) : C.A01ˣ) : C.A01) = ↑(X * C.xU ^ P.n) * ↑(C.xU ^ m) := by
    rw [Units.val_mul, Units.val_mul, pow_add, Units.val_mul, mul_assoc]
  have h3 : ((X * C.xU ^ (P.n + m) : C.A01ˣ) : C.A01) = ↑X * ↑(C.xU ^ P.n * C.xU ^ m) := by
    rw [Units.val_mul, pow_add]
  have aux : ∀ Z : (C.L X).lam ⊗[R] (C.eSec P.n).Δ,
      fstep (C.eSec (P.n + m)) X (X * C.xU ^ (P.n + m)) (Units.val_mul _ _)
        ((fstep (C.eSec m) (X * C.xU ^ P.n) (X * C.xU ^ (P.n + m)) h2).symm
          ((fstep (C.eSec P.n) X (X * C.xU ^ P.n) (Units.val_mul _ _)).symm Z ⊗ₜ γ)) =
      (C.eMul P.n m).toLinearMap.lTensor _ (TensorProduct.assoc R _ _ _ (Z ⊗ₜ γ)) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
    | tmul l' γ1 =>
      have eA := (fstep_comp (C.eSec P.n) (C.eSec m) X (X * C.xU ^ P.n) (X * C.xU ^ (P.n + m))
        (Units.val_mul _ _) h2 h3 l' γ1 γ).symm
      have eB := (fstep_congr ((C.eSec P.n).mul (C.eSec m)) (C.eSec (P.n + m)) (pow_add C.xU P.n m)
        (show C.x0 ^ (P.n + m) = C.x0 ^ m * C.x0 ^ P.n by rw [pow_add, mul_comm])
        (show (0 : C.A1) = 0 + 0 + C.y1 * 0 * 0 by ring) (C.eSec_add_d P.n m) X
        (X * C.xU ^ (P.n + m)) h3 (Units.val_mul _ _) l'
        (mulΔ (C.eSec P.n) (C.eSec m) (γ1 ⊗ₜ γ))).symm
      rw [eA, eB, LinearEquiv.apply_symm_apply]
      rfl
  have e0 : (fstep P.ξ x (X * C.xU ^ P.n) (presV P x X hX)).symm (l ⊗ₜ α) =
      (fstep (C.eSec P.n) X (X * C.xU ^ P.n) (Units.val_mul _ _)).symm (presΦ P x X hX (l ⊗ₜ α)) := by
    rw [presΦ_apply, LinearEquiv.symm_apply_apply]
  have eC := fstep_comp P.ξ (C.eSec m) x (X * C.xU ^ P.n) (X * C.xU ^ (P.n + m)) (presV P x X hX) h2
    (presV (P.mulE m) x X hX) l α γ
  rw [presΦ_apply]
  dsimp only [Pres.mulE]
  refine (congrArg (fstep (C.eSec (P.n + m)) X (X * C.xU ^ (P.n + m)) (Units.val_mul _ _))
    eC).trans ?_
  rw [e0]
  exact aux _

set_option maxRecDepth 8000 in
/-- **Refining a presentation does not change its pairing elements.** -/
theorem presElt_mulE {t : C.A01ˣ} (P : C.Pres t) (m : ℕ) (x : C.A01ˣ) :
    presElt (P.mulE m) x = presElt P x := by
  apply LinearEquiv.ext
  intro z
  have h1 : ((t : C.A01ˣ) : C.A01) = ↑(1 : C.A01ˣ) * ↑t := by rw [Units.val_one, one_mul]
  have hg : ∀ (l : (C.L 1).lam) (α : P.ξ.Δ) (γ : (C.eSec m).Δ),
      presΦ (P.mulE m) 1 t h1 (l ⊗ₜ (mulΔ P.ξ (C.eSec m)).toLinearMap (α ⊗ₜ γ)) =
        (C.eMul P.n m).toLinearMap.lTensor _
          (TensorProduct.assoc R _ _ _ (presΦ P 1 t h1 (l ⊗ₜ α) ⊗ₜ γ)) :=
    fun l α γ => presΦ_mulE P m 1 t h1 l α γ
  have hf : ∀ (l : (C.L x).lam) (α : P.ξ.Δ) (γ : (C.eSec m).Δ),
      (1 : R) • presΦ (P.mulE m) x (x * t) (Units.val_mul _ _)
        (l ⊗ₜ (mulΔ P.ξ (C.eSec m)).toLinearMap (α ⊗ₜ γ)) =
        (C.eMul P.n m).toLinearMap.lTensor _
          (TensorProduct.assoc R _ _ _ (presΦ P x (x * t) (Units.val_mul _ _) (l ⊗ₜ α) ⊗ₜ γ)) :=
    fun l α γ => (one_smul R _).trans (presΦ_mulE P m x (x * t) _ l α γ)
  have := pairOf_compare (A' := (P.mulE m).ξ.Δ) (B' := (C.eSec (P.mulE m).n).Δ)
    (presΦ P x (x * t) (Units.val_mul _ _)) (presΦ P 1 t h1)
    (presΦ (P.mulE m) x (x * t) (Units.val_mul _ _)) (presΦ (P.mulE m) 1 t h1)
    (mulΔ P.ξ (C.eSec m)).toLinearMap (C.eMul P.n m).toLinearMap (C.eMul P.n m).surjective 1
    hf hg z
  exact (one_smul R ((presElt (P.mulE m) x) z)).symm.trans this

/-- **Canonicity (D3d-3)**: the biadditivity isomorphism `⟨L_a ⊗ L_b, L_t⟩ ≃ ⟨L_a, L_t⟩ ⊗
⟨L_b, L_t⟩` does not depend on the presentation of `L_t` (the moving section and `n`). -/
theorem presBiadd_indep {t : C.A01ˣ} (P P' : C.Pres t) (a b : C.A01ˣ) :
    presBiadd P a b = presBiadd P' a b := by
  have e1 : ∀ (Q : C.Pres t) (m : ℕ), presBiadd (Q.mulE m) a b = presBiadd Q a b := by
    intro Q m
    unfold presBiadd
    rw [presElt_mulE Q m (a * b), presElt_mulE Q m a, presElt_mulE Q m b]
  obtain ⟨κ, hκ, hκx⟩ := presElt_same_n (P.mulE P'.n) (P'.mulE P.n)
    (show P.n + P'.n = P'.n + P.n from add_comm _ _)
  rw [← e1 P P'.n, ← e1 P' P.n]
  exact (biaddOf_indep _ _ _ _ _ _ (κ (a * b)) (κ a) (κ b) (hκx _) (hκx _) (hκx _)
    (hκ a b)).symm

variable (C) in
/-- Every `L_t` has a presentation (the uniform moving lemma, D3c-1). -/
theorem exists_pres (t : C.A01ˣ) : Nonempty (C.Pres t) := by
  obtain ⟨N, hN⟩ := C.exists_section t
  obtain ⟨s0, c, hs⟩ := hN (N + 1) (by omega)
  have hw : C.ρ0 s0 = ↑(t * C.xU ^ (N + 1)) * C.ρ1 (1 + C.y1 * c) := by
    rw [hs, Units.val_mul, Units.val_pow_eq_pow_val]; rfl
  exact ⟨⟨N + 1, t * C.xU ^ (N + 1), Units.val_mul _ _, MovSec.ofEq C _ hw⟩⟩

variable (C) in
/-- **The canonical biadditivity isomorphism** `⟨L_a ⊗ L_b, L_t⟩ ≃ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩` on a
curve finite and locally free over `ℙ¹_R` (connected base), for all chart-trivial line bundles.
It is `presBiadd P` for any presentation `P` of `L_t` (`canonBiadd_eq`). -/
def canonBiadd (a b t : C.A01ˣ) :
    pairDet (C.L 1) (C.L (a * b)) (C.L t) (C.L (a * b * t)) ≃ₗ[R]
      pairDet (C.L 1) (C.L a) (C.L t) (C.L (a * t)) ⊗[R]
        pairDet (C.L 1) (C.L b) (C.L t) (C.L (b * t)) :=
  presBiadd (C.exists_pres t).some a b

/-- `canonBiadd` is computed by any presentation. -/
theorem canonBiadd_eq {t : C.A01ˣ} (P : C.Pres t) (a b : C.A01ˣ) :
    C.canonBiadd a b t = presBiadd P a b :=
  presBiadd_indep _ _ a b

/-- `canonBiadd` sends the pairing element of any presentation for `ab` to the product of those for
`a` and `b`. -/
theorem canonBiadd_elt {t : C.A01ˣ} (P : C.Pres t) (a b : C.A01ˣ) :
    C.canonBiadd a b t (presElt P (a * b)).toLinearMap =
      (presElt P a).toLinearMap ⊗ₜ (presElt P b).toLinearMap := by
  rw [canonBiadd_eq P]
  exact presBiadd_elt P a b

end P1Cover

end ArithCoh.Deligne
