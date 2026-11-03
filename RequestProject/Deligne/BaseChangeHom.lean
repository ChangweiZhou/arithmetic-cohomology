import RequestProject.Deligne.BaseChangeMumford

/-!
# Base change of `Hom` from projective modules; `bcDet` is a base change (worker C, MT6a)

**General** (any commutative rings `R → S`).

* `isBaseChange_of_retract`: a retract (compatibly with base change) of a base change is a base
  change.
* **`homMap_isBaseChange`**: for `M` finite projective, `S ⊗ Hom(M, N) ≃ Hom_S(M_S, N_S)` through
  `homMap`. Mathlib (`IsBaseChange.linearMapLeftRight`) has only the free case; `M` is a retract
  of `Rⁿ`. This covers all lines (invertible modules).
* `extBCR_isBaseChange`: `⋀ⁿ M → ⋀ⁿ_S (S ⊗ M)` is a base change (`extBCEquiv`).
* `bcDetL`, `bcDetL_apply`: B's `bcDet` (`TwoTermBaseChange`) as a linear map, equal to `homMap`
  along `extBCR`; **`bcDetL_isBaseChange`**: `S ⊗ λ ≃ λ_S` through `bcDet`, for every two-term
  perfect complex.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

section Retract

variable {H G : Type u} [AddCommGroup H] [Module R H] [AddCommGroup G] [Module R G]
  {H' G' : Type u} [AddCommGroup H'] [Module R H'] [Module S H'] [IsScalarTower R S H']
  [AddCommGroup G'] [Module R G'] [Module S G'] [IsScalarTower R S G']

/-- **Retracts of base changes are base changes.** -/
theorem isBaseChange_of_retract {h : H →ₗ[R] H'} {g : G →ₗ[R] G'} (hg : IsBaseChange S g)
    (i : H →ₗ[R] G) (q : G →ₗ[R] H) (hqi : q ∘ₗ i = LinearMap.id)
    (i' : H' →ₗ[S] G') (q' : G' →ₗ[S] H') (hqi' : q' ∘ₗ i' = LinearMap.id)
    (h1 : ∀ x, i' (h x) = g (i x)) (h2 : ∀ y, h (q y) = q' (g y)) : IsBaseChange S h := by
  have c2 : (h.liftBaseChange S) ∘ₗ (q.baseChange S) = q' ∘ₗ hg.equiv.toLinearMap := by
    ext y; simp [h2, hg.equiv_tmul]
  have c1 : i' ∘ₗ (h.liftBaseChange S) = hg.equiv.toLinearMap ∘ₗ (i.baseChange S) := by
    ext x; simp [h1, hg.equiv_tmul]
  refine IsBaseChange.of_equiv (LinearEquiv.ofLinear (h.liftBaseChange S)
    ((q.baseChange S) ∘ₗ hg.equiv.symm.toLinearMap ∘ₗ i') ?_ ?_) fun x => by
      show h.liftBaseChange S (1 ⊗ₜ x) = h x
      rw [LinearMap.liftBaseChange_tmul, one_smul]
  · refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun c2 (hg.equiv.symm (i' z))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    rw [this, ← LinearMap.comp_apply q' i', hqi', LinearMap.id_apply]
  · refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun c1 z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
    rw [this, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply (q.baseChange S),
      ← LinearMap.baseChange_comp, hqi, LinearMap.baseChange_id, LinearMap.id_apply]

end Retract

section Hom

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Finite R M] [Module.Projective R M]
  {M' N' : Type u} [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

/-- **Base change of `Hom(M, N)` for `M` finite projective**: `S ⊗ Hom(M, N) ≃ Hom_S(M_S, N_S)`
through `homMap`. (Mathlib has the free case; a projective `M` is a retract of `Rⁿ`.) -/
theorem homMap_isBaseChange {α : M →ₗ[R] M'} (hα : IsBaseChange S α) {β : N →ₗ[R] N'}
    (hβ : IsBaseChange S β) : IsBaseChange S (homMap hα β) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hn : IsBaseChange S ((Algebra.linearMap R S).compLeft (Fin n)) :=
    IsBaseChange.finitePow (Fin n) (IsBaseChange.linearMap R S)
  set αn := (Algebra.linearMap R S).compLeft (Fin n)
  -- base changes of `f` and `s`
  set fS : (Fin n → S) →ₗ[S] M' := hn.lift (α ∘ₗ f)
  set sS : M' →ₗ[S] (Fin n → S) := hα.lift (αn ∘ₗ s)
  have hfS : ∀ v, fS (αn v) = α (f v) := hn.lift_eq _
  have hsS : ∀ m, sS (α m) = αn (s m) := hα.lift_eq _
  have hfs : fS ∘ₗ sS = LinearMap.id := hα.algHom_ext _ _ fun m => by
    simp only [LinearMap.comp_apply, hsS, hfS, LinearMap.id_apply]
    rw [← LinearMap.comp_apply f s, hs, LinearMap.id_apply]
  have hG := IsBaseChange.linearMapLeftRight hn hβ
  refine isBaseChange_of_retract hG (LinearMap.lcomp R N f) (LinearMap.lcomp R N s) ?_
    (LinearMap.lcomp S N' fS) (LinearMap.lcomp S N' sS) ?_ ?_ ?_
  · refine LinearMap.ext fun φ => ?_
    show (φ ∘ₗ f) ∘ₗ s = φ
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]
  · refine LinearMap.ext fun φ => ?_
    show (φ ∘ₗ fS) ∘ₗ sS = φ
    rw [LinearMap.comp_assoc, hfs, LinearMap.comp_id]
  · intro φ
    refine hn.algHom_ext _ _ fun v => ?_
    simp only [LinearMap.lcomp_apply, hfS, homMap_apply]
  · intro ψ
    refine hα.algHom_ext _ _ fun m => ?_
    simp only [LinearMap.lcomp_apply, hsS, homMap_apply]

end Hom

section Det

variable [Nontrivial R] {P0 P1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] {p0 p1 : ℕ}

omit [Nontrivial R] in
/-- `⋀ⁿ M → ⋀ⁿ_S (S ⊗ M)` is a base change (`extBCEquiv`). -/
lemma extBCR_isBaseChange {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (n : ℕ) : IsBaseChange S (extBCR (R := R) (M := M) S n) :=
  IsBaseChange.of_equiv (extBCEquiv (R := R) S n (M := M)) fun y => extBC_one_tmul S n y

/-- B's `bcDet` as a linear map: it is `homMap` along the base change of `⋀`. -/
def bcDetL : detCx (R := R) P0 P1 p0 p1 →ₗ[R] detCx (R := S) (S ⊗[R] P0) (S ⊗[R] P1) p0 p1 :=
  homMap (extBCR_isBaseChange (M := P1) p1) (extBCR (R := R) (M := P0) S p0)

omit [Nontrivial R] in
lemma bcDetL_apply (φ : detCx (R := R) P0 P1 p0 p1) : bcDetL (S := S) φ = bcDet S φ :=
  (extBCR_isBaseChange (S := S) (M := P1) p1).algHom_ext _ _ fun γ => by
    rw [bcDetL, homMap_apply, bcDet_extBCR]

omit [Nontrivial R] in
/-- **`bcDet` is a base change** of determinant lines: `S ⊗ det → det_S`. -/
theorem bcDetL_isBaseChange :
    IsBaseChange S (bcDetL (R := R) (S := S) (P0 := P0) (P1 := P1) (p0 := p0) (p1 := p1)) :=
  homMap_isBaseChange (extBCR_isBaseChange (S := S) (M := P1) p1)
    (extBCR_isBaseChange (S := S) (M := P0) p0)

end Det

end ArithCoh.Deligne.BC
