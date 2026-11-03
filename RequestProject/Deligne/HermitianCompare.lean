import RequestProject.Deligne.TwoTermComp
import RequestProject.FiniteHermitian.AcyclicNaturality

/-!
# Comparison with the finite Hermitian determinant lines

`RequestProject/FiniteHermitian/` (on `main`, unchanged here) works over `ℂ` with
`DetLine n m V W = ⋀ⁿ V ⊗ (⋀ᵐ W)ᵛ`, the transport `detLineMap` along isomorphisms of cochain
spaces, and the acyclic contraction `acyclicContraction d`. This file identifies these with the
ring-level constructions of `Deligne/TwoTermDet.lean` and `Deligne/TwoTermComp.lean`, so that
the metric results proved there apply to the general determinant lines.
* `toDetCx : DetLine ≃ detCx = Hom(⋀ᵐ W, ⋀ⁿ V)`, `x ⊗ φ ↦ (w ↦ φ w • x)`.
* `toDetCx_detLineMap`: `detLineMap e₀ e₁` corresponds to `detQ` of the isomorphism of
  complexes `(e₀, e₁)`.
* `acyclicDet d` (over any commutative ring): for an isomorphism `d : P⁰ ≃ P¹`, the scalar `c`
  with `⋀d ∘ ψ = c • id`. `acyclicContraction_eq` shows that it is `acyclicContraction d`.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

/-! ### The acyclic trivialization over a general ring -/

section Acyclic

variable {R : Type*} [CommRing R] {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1] {n : ℕ}

/-- `End L ≃ R` for a line `L`. -/
def endLineEquiv (L : Type*) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    R ≃ₗ[R] (L →ₗ[R] L) :=
  LinearEquiv.ofBijective (LinearMap.lsmul R L) (by
    have h := Module.Invertible.toModuleEnd_bijective R L
    convert h using 1)

/-- **The acyclic trivialization** of `detCx` for an isomorphism `d : P⁰ ≃ P¹`:
`ψ ↦ c` with `⋀d ∘ ψ = c • id`. -/
def acyclicDet (hP1 : HasRank (R := R) P1 n) (d : P0 ≃ₗ[R] P1) :
    detCx (R := R) P0 P1 n n →ₗ[R] R :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  (endLineEquiv (det (R := R) P1 n)).symm.toLinearMap ∘ₗ
    LinearMap.llcomp R _ _ _ (exteriorPower.map n d.toLinearMap)

lemma acyclicDet_spec (hP1 : HasRank (R := R) P1 n) (d : P0 ≃ₗ[R] P1)
    (ψ : detCx (R := R) P0 P1 n n) (w : ⋀[R]^n P1) :
    acyclicDet hP1 d ψ • w = exteriorPower.map n d.toLinearMap (ψ w) := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  exact LinearMap.congr_fun ((endLineEquiv (det (R := R) P1 n)).apply_symm_apply
    (exteriorPower.map n d.toLinearMap ∘ₗ ψ)) w

end Acyclic

/-! ### Comparison over `ℂ` -/

section Complex

open ArithCoh.FiniteHermitian

variable {V0 V1 W0 W1 : Type*} [AddCommGroup V0] [Module ℂ V0] [FiniteDimensional ℂ V0]
  [AddCommGroup V1] [Module ℂ V1] [FiniteDimensional ℂ V1]
  [AddCommGroup W0] [Module ℂ W0] [FiniteDimensional ℂ W0]
  [AddCommGroup W1] [Module ℂ W1] [FiniteDimensional ℂ W1]

/-- Over a field, every finite-dimensional space has constant rank equal to its dimension. -/
lemma hasRank_finrank (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    HasRank (R := ℂ) V (finrank ℂ V) := fun p => by
  rw [rankAtStalk_eq_finrank_of_free]; rfl

/-- **The identification** `DetLine n m V⁰ V¹ ≃ detCx`, `x ⊗ φ ↦ (w ↦ φ w • x)`. -/
def toDetCx (n m : ℕ) : DetLine n m V0 V1 ≃ₗ[ℂ] detCx (R := ℂ) V0 V1 n m :=
  TensorProduct.comm ℂ _ _ ≪≫ₗ dualTensorHomEquiv ℂ (⋀[ℂ]^m V1) (⋀[ℂ]^n V0)

@[simp] lemma toDetCx_tmul {n m : ℕ} (x : ⋀[ℂ]^n V0) (φ : Module.Dual ℂ (⋀[ℂ]^m V1))
    (w : ⋀[ℂ]^m V1) : toDetCx n m (x ⊗ₜ φ) w = φ w • x := by
  simp [toDetCx, dualTensorHomEquiv]

/-- **`detLineMap` is `detQ` of the isomorphism of complexes.** -/
theorem toDetCx_detLineMap {d : V0 →ₗ[ℂ] V1} {d' : W0 →ₗ[ℂ] W1} {n m : ℕ}
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) (hc : e1.toLinearMap ∘ₗ d = d' ∘ₗ e0.toLinearMap)
    (hV0 : HasRank (R := ℂ) V0 n) (hV1 : HasRank (R := ℂ) V1 m) (hW0 : HasRank (R := ℂ) W0 n)
    (hW1 : HasRank (R := ℂ) W1 m) (t : DetLine n m V0 V1) :
    toDetCx n m (detLineMap e0 e1 t) =
      detQ (isQIso_of_iso e0 e1 hc) hV0 hV1 hW0 hW1 (toDetCx n m t) := by
  rw [detQ_iso e0 e1 hc hV0 hV1 hW0 hW1]
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | tmul x φ =>
    refine LinearMap.ext fun w => ?_
    rw [detLineMap_apply_tmul, toDetCx_tmul]
    simp only [LinearMap.comp_apply, toDetCx_tmul, map_smul, exteriorMapEquiv_apply,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rfl
  | add t t' ht ht' =>
    rw [LinearEquiv.map_add, LinearEquiv.map_add, ht, ht', LinearEquiv.map_add, LinearMap.add_comp,
      LinearMap.comp_add]

/-- **`acyclicContraction` is the acyclic trivialization `acyclicDet`.** -/
theorem acyclicContraction_eq {n : ℕ} (hV1 : HasRank (R := ℂ) V1 n) (d : V0 ≃ₗ[ℂ] V1)
    (t : DetLine n n V0 V1) : acyclicContraction d t = acyclicDet hV1 d (toDetCx n n t) := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hV1)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearEquiv.map_zero, map_zero]
  | tmul x φ =>
    rw [acyclicContraction_tmul]
    apply (endLineEquiv (R := ℂ) (det (R := ℂ) V1 n)).injective
    refine LinearMap.ext fun w => ?_
    have h1 := acyclicDet_spec hV1 d (toDetCx n n (x ⊗ₜ φ)) w
    simp only [endLineEquiv, LinearEquiv.ofBijective_apply, LinearMap.lsmul_apply]
    rw [h1, toDetCx_tmul, map_smul]
    exact smul_comm_of_rank_one (hasRank_det _ hV1) φ _ w
  | add t t' ht ht' => rw [map_add, LinearEquiv.map_add, map_add, ht, ht']

end Complex

end ArithCoh.Deligne
