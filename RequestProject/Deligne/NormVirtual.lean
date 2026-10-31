import RequestProject.Deligne.Norm
import RequestProject.Deligne.DetFunctor
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Norms of virtual bundles: Deligne (7.1.1) (D4a)

Over any commutative ring `R`. Let `A` be a finite free `R`-algebra of rank `n`, the structure
ring of a divisor `S' → S` finite flat over the base. Let `F₀`, `F₁` be free `A`-modules of the
same rank `r`.

* **Transitivity of determinants** (`detEnd_restrictScalars`): for `v ∈ End_A(F)`,
  `det_R(v) = Nm_{A/R}(det_A v)`. This is D1's `detEnd` on both sides, and the proof goes through
  Mathlib's `LinearMap.det_restrictScalars`.
* **(7.1.1)** (`ner`): the canonical isomorphism
  `det(g_*F₀ − g_*F₁) = Hom_R(det_R F₁, det_R F₀) ≃ Hom_R(N(det_A F₁), N(det_A F₀))`,
  which is `N_{S'/S}(det F₀ ⊗ (det F₁)^{-1})` in the Hom form, with `N = N_{A/R}`.
  - `ner_apply`: for **every** `A`-isomorphism `u : F₁ ≃ F₀`, it sends `⋀_R u ↦ N(⋀_A u)`. This
    is Deligne's characterization: compatibility with the trivializations induced by an
    isomorphism `F₁ ≃ F₀`.
  - `ner_indep`: hence it does not depend on the isomorphism `u₀` used to build it.
* `homFrame`: `Hom(L₁, L₀)` is free of rank one on any isomorphism of lines.

**Reuse.** D1's `detEnd`, `detEnd_eq_det` and `extEquiv`; D3's `Nm`, `normMap` and
`normLine_invertible`. From Mathlib: `LinearMap.det_restrictScalars` and
`Module.Basis.exteriorPower`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-- A module with a basis indexed by `Fin m` has constant rank `m`. -/
lemma hasRank_of_basis {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ} (b : Basis (Fin m) R M) :
    HasRank (R := R) M m := by
  intro p
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  rw [congrFun (rankAtStalk_eq_finrank_of_free (R := R) (M := M)) p, Pi.natCast_apply,
    Module.finrank_eq_card_basis b, Fintype.card_fin, Nat.cast_id]

/-! ### `Hom` between lines -/

section HomFrame

variable {L0 L1 : Type*} [AddCommGroup L0] [Module R L0] [AddCommGroup L1] [Module R L1]
  [Module.Invertible R L1]

/-- `Hom(L₁, L₀)` is free of rank one on an isomorphism `e`. -/
def homFrame (e : L1 ≃ₗ[R] L0) : R ≃ₗ[R] (L1 →ₗ[R] L0) :=
  (endLineEquiv L1).trans (LinearEquiv.arrowCongr (LinearEquiv.refl R L1) e)

theorem homFrame_apply (e : L1 ≃ₗ[R] L0) (c : R) : homFrame e c = c • e.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  change e (c • x) = c • e x
  exact map_smul _ _ _

end HomFrame

/-! ### Transitivity of determinants -/

section Trans

variable {A : Type*} [CommRing A] [Algebra R A] {F : Type*} [AddCommGroup F] [Module A F]
  [Module R F] [IsScalarTower R A F] {n r : ℕ}

/-- The `R`-basis of `F` from bases of `A/R` and `F/A`. -/
def bRF (bA : Basis (Fin n) R A) (bF : Basis (Fin r) A F) : Basis (Fin (n * r)) R F :=
  (bA.smulTower bF).reindex finProdFinEquiv

variable [Module.Finite R A] [Module.Projective R A] [Module.Finite R F] [Module.Projective R F]
  [Module.Finite A F] [Module.Projective A F]

/-- **Transitivity**: `det_R(v) = Nm_{A/R}(det_A v)` for `v ∈ End_A(F)`. -/
theorem detEnd_restrictScalars (bA : Basis (Fin n) R A) (bF : Basis (Fin r) A F)
    (v : F →ₗ[A] F) :
    detEnd (hasRank_of_basis (bRF bA bF)) (v.restrictScalars R) =
      Nm (hasRank_of_basis bA) (detEnd (hasRank_of_basis bF) v) := by
  haveI := Module.Free.of_basis bA
  haveI := Module.Free.of_basis bF
  rw [detEnd_eq_det _ (bRF bA bF), detEnd_eq_det _ bF, Nm_eq_algebraNorm _ bA]
  exact LinearMap.det_restrictScalars

end Trans

/-! ### (7.1.1) -/

section Ner

variable {A : Type*} [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  {n r : ℕ} (bA : Basis (Fin n) R A)
  {F0 F1 : Type*} [AddCommGroup F0] [Module A F0] [Module R F0] [IsScalarTower R A F0]
  [AddCommGroup F1] [Module A F1] [Module R F1] [IsScalarTower R A F1]
  [Module.Finite R F0] [Module.Projective R F0] [Module.Finite R F1] [Module.Projective R F1]
  [Module.Finite A F0] [Module.Projective A F0] [Module.Finite A F1] [Module.Projective A F1]
  (b1 : Basis (Fin r) A F1)

lemma card_powersetCard_self : Fintype.card (Set.powersetCard (Fin r) r) = 1 := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.choose_self]

/-- The `A`-basis of the `A`-line `det_A F₁ = ⋀ʳ_A F₁`. -/
def bDet : Basis (Fin 1) A (⋀[A]^r F1) :=
  (b1.exteriorPower r).reindex (Fintype.equivFinOfCardEq card_powersetCard_self)

/-- `⋀_R` of an `A`-linear isomorphism. -/
abbrev extR (m : ℕ) {M M' : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup M'] [Module A M'] [Module R M'] [IsScalarTower R A M']
    (u : M ≃ₗ[A] M') : ⋀[R]^m M ≃ₗ[R] ⋀[R]^m M' :=
  LinearEquiv.ofLinear (exteriorPower.map m (u.toLinearMap.restrictScalars R))
    (exteriorPower.map m (u.symm.toLinearMap.restrictScalars R))
    (by rw [← exteriorPower.map_comp]; convert exteriorPower.map_id (R := R) (M := M') (n := m);
        ext; simp)
    (by rw [← exteriorPower.map_comp]; convert exteriorPower.map_id (R := R) (M := M) (n := m);
        ext; simp)

/-- `⋀_A` of an `A`-linear isomorphism, as an `A`-linear isomorphism of `A`-lines. -/
abbrev extA (u : F1 ≃ₗ[A] F0) : ⋀[A]^r F1 ≃ₗ[A] ⋀[A]^r F0 :=
  LinearEquiv.ofLinear (exteriorPower.map r u.toLinearMap) (exteriorPower.map r u.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- The `R`-basis of `det_A F₁`, indexed by `Fin n`. -/
def bDetR : Basis (Fin n) R (⋀[A]^r F1) :=
  (bRF bA (bDet b1)).reindex (finCongr (Nat.mul_one n))

include bA b1 in
lemma finite_detA : Module.Finite R (⋀[A]^r F1) := Module.Finite.of_basis (bDetR bA b1)

include bA b1 in
lemma projective_detA : Module.Projective R (⋀[A]^r F1) :=
  haveI := Module.Free.of_basis (bDetR bA b1); inferInstance

include bA b1 in
lemma hasRank_detA : HasRank (R := R) (⋀[A]^r F1) n := hasRank_of_basis (bDetR bA b1)

set_option maxHeartbeats 2000000 in
include bA b1 in
/-- `normMap` of `φ ∘ (a •)` is `Nm(a) •` `normMap φ`. -/
theorem normMap_comp_smul (φ : ⋀[A]^r F1 →ₗ[A] ⋀[A]^r F0) (a : A)
    (ψ : normLine (R := R) A (⋀[A]^r F1) n) :
    normMap (R := R) (n := n) (φ ∘ₗ (a • LinearMap.id)) ψ =
      Nm (hasRank_of_basis bA) a • normMap (R := R) (n := n) φ ψ := by
  haveI := finite_detA bA b1; haveI := projective_detA bA b1
  haveI := Module.Free.of_basis bA
  haveI := Module.Free.of_basis (bDet b1)
  have key : detEnd (hasRank_detA bA b1)
      ((a • LinearMap.id : ⋀[A]^r F1 →ₗ[A] ⋀[A]^r F1).restrictScalars R) =
        Nm (hasRank_of_basis bA) a := by
    rw [detEnd_eq_det _ (bDetR bA b1), LinearMap.det_restrictScalars,
      ← LinearMap.det_toMatrix (bDet b1), map_smul, LinearMap.toMatrix_id, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin, pow_one, mul_one, ← Nm_eq_algebraNorm _ bA]
  refine LinearMap.ext fun x => ?_
  change exteriorPower.map n ((φ ∘ₗ (a • LinearMap.id)).restrictScalars R) (ψ x) =
    Nm (hasRank_of_basis bA) a • exteriorPower.map n (φ.restrictScalars R) (ψ x)
  have hcomp : (φ ∘ₗ (a • LinearMap.id)).restrictScalars R =
      φ.restrictScalars R ∘ₗ ((a • LinearMap.id : ⋀[A]^r F1 →ₗ[A] _).restrictScalars R) := rfl
  rw [hcomp, exteriorPower.map_comp, LinearMap.comp_apply, ← key,
    ← detEnd_spec (hasRank_detA bA b1), LinearMap.map_smul_of_tower]

include bA b1 in
/-- **Deligne (7.1.1)**: `Hom_R(det_R F₁, det_R F₀) ≃ Hom_R(N(det_A F₁), N(det_A F₀))`, built from
an isomorphism `u₀ : F₁ ≃ F₀`. -/
def ner (u0 : F1 ≃ₗ[A] F0) :
    (⋀[R]^(n * r) F1 →ₗ[R] ⋀[R]^(n * r) F0) ≃ₗ[R]
      (normLine (R := R) A (⋀[A]^r F1) n →ₗ[R] normLine (R := R) A (⋀[A]^r F0) n) :=
  haveI := invertible_of_hasRank_one (hasRank_det F1 (hasRank_of_basis (bRF bA b1)))
  haveI := finite_detA bA b1; haveI := projective_detA bA b1
  haveI := normLine_invertible (R := R) (M := ⋀[A]^r F1) (hasRank_of_basis bA)
    (hasRank_detA bA b1)
  let eN : normLine (R := R) A (⋀[A]^r F1) n ≃ₗ[R] normLine (R := R) A (⋀[A]^r F0) n :=
    LinearEquiv.arrowCongr (LinearEquiv.refl R (⋀[R]^n A)) (extR (R := R) n (extA (r := r) u0))
  (homFrame (extR (R := R) (n * r) u0)).symm.trans
    (homFrame (L1 := normLine (R := R) A (⋀[A]^r F1) n) (L0 := normLine (R := R) A (⋀[A]^r F0) n)
      eN)

set_option maxHeartbeats 2000000 in
include bA b1 in
theorem ner_apply (u0 u : F1 ≃ₗ[A] F0) :
    ner bA b1 u0 (extR (R := R) (n * r) u).toLinearMap =
      normMap (R := R) (n := n) (extA (r := r) u).toLinearMap := by
  haveI := invertible_of_hasRank_one (hasRank_det F1 (hasRank_of_basis (bRF bA b1)))
  haveI := finite_detA bA b1; haveI := projective_detA bA b1
  haveI := normLine_invertible (R := R) (M := ⋀[A]^r F1) (hasRank_of_basis bA)
    (hasRank_detA bA b1)
  -- `v = u₀⁻¹ ∘ u`
  set v : F1 →ₗ[A] F1 := u0.symm.toLinearMap ∘ₗ u.toLinearMap
  set d := detEnd (hasRank_of_basis b1) v
  have hRu : (extR (R := R) (n * r) u).toLinearMap =
      detEnd (hasRank_of_basis (bRF bA b1)) (v.restrictScalars R) •
        (extR (R := R) (n * r) u0).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, ← LinearMap.map_smul_of_tower, detEnd_spec]
    change exteriorPower.map _ (u.toLinearMap.restrictScalars R) x =
      exteriorPower.map _ (u0.toLinearMap.restrictScalars R)
        (exteriorPower.map _ (v.restrictScalars R) x)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    congr 2
    ext y
    simp [v]
  have hAu : (extA (r := r) u).toLinearMap = (extA (r := r) u0).toLinearMap ∘ₗ (d • LinearMap.id) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, detEnd_spec]
    change exteriorPower.map r u.toLinearMap x =
      exteriorPower.map r u0.toLinearMap (exteriorPower.map r v x)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    congr 2
    ext y
    simp [v]
  rw [hRu, ner, LinearEquiv.trans_apply, ← homFrame_apply, LinearEquiv.symm_apply_apply,
    homFrame_apply, detEnd_restrictScalars bA b1 v, hAu]
  refine LinearMap.ext fun ψ => ?_
  rw [normMap_comp_smul bA b1]
  rfl

set_option maxHeartbeats 2000000 in
include bA b1 in
/-- **(7.1.1) does not depend on the isomorphism used to build it.** -/
theorem ner_indep (u0 u1 : F1 ≃ₗ[A] F0) : ner bA b1 u0 = ner bA b1 u1 := by
  haveI := invertible_of_hasRank_one (hasRank_det F1 (hasRank_of_basis (bRF bA b1)))
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext fun φ => ?_
  obtain ⟨c, rfl⟩ := (homFrame (extR (R := R) (n * r) u1)).surjective φ
  have e0 := ner_apply bA b1 u0 u1
  have e1 := ner_apply bA b1 u1 u1
  have hc := homFrame_apply (extR (R := R) (n * r) u1) c
  change ner bA b1 u0 (homFrame _ c) = ner bA b1 u1 (homFrame _ c)
  rw [hc, LinearEquiv.map_smul, LinearEquiv.map_smul]
  exact congrArg (c • ·) (e0.trans e1.symm)

end Ner

end ArithCoh.Deligne
