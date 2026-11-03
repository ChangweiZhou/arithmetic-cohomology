import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Steinitz decomposition, weak form (FRR row X03, higher rank)

* `isPrincipalIdealRing_localization`: `R_m` is a PID for every maximal `m` of a Dedekind domain.
* **`projective_of_isTorsionFree`**: a finitely generated torsion-free module over a Dedekind domain is
  projective. It is locally free over the DVRs `R_m`, and finitely presented since `R` is Noetherian.
* `equivKerProdOfProjective`: `M ≃ ker g × J` for a surjection `g` onto a projective `J`.
* **`exists_equiv_pi_ideals`**: such a module is isomorphic to `Π_{i : ι} J_i` for a finite family of
  nonzero ideals. Split off the image of a coordinate functional of a projective splitting, then
  induct on `finrank`.
-/

open Module

namespace ArithCoh.Deligne.FRR

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- `R_m` is a principal ideal ring for every maximal `m` of a Dedekind domain. -/
theorem isPrincipalIdealRing_localization (m : Ideal R) [m.IsMaximal] :
    IsPrincipalIdealRing (Localization.AtPrime m) := by
  by_cases hm : m = ⊥
  · subst hm
    have hF : IsField (Localization.AtPrime (⊥ : Ideal R)) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
        Ideal.map_bot]
    exact hF.isPrincipalIdealRing
  · haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hm
      (Localization.AtPrime m)
    infer_instance


/-- **Finitely generated torsion-free modules over a Dedekind domain are projective.**
Locally they are free over the DVRs `R_m`; finite presentation comes from Noetherianity. -/
theorem projective_of_isTorsionFree (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsTorsionFree R M] : Module.Projective R M := by
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  apply Module.projective_of_localization_maximal
  intro m hm
  haveI := isPrincipalIdealRing_localization m
  infer_instance


/-- `M ≃ ker g × J` for a surjection `g : M → J` onto a projective `J`. -/
noncomputable def equivKerProdOfProjective {M J : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup J] [Module R J] [Module.Projective R J] (g : M →ₗ[R] J)
    (hg : Function.Surjective g) : M ≃ₗ[R] (LinearMap.ker g × J) :=
  let σ : J →ₗ[R] M := Classical.choose (Module.projective_lifting_property g LinearMap.id hg)
  have hσx : ∀ y, g (σ y) = y := fun y => LinearMap.congr_fun (Classical.choose_spec
    (Module.projective_lifting_property g LinearMap.id hg)) y
  let p : M →ₗ[R] M := LinearMap.id - σ ∘ₗ g
  have hker : ∀ x, p x ∈ LinearMap.ker g := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hσx,
      LinearMap.id_apply, sub_self]
  LinearEquiv.ofLinear
    ((p.codRestrict (LinearMap.ker g) hker).prod g)
    ((LinearMap.ker g).subtype.coprod σ)
    (LinearMap.ext fun ⟨⟨k, hk⟩, y⟩ => by
      have hk' : g k = 0 := hk
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [p, hk', hσx]
      · simp [hk', hσx])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply,
        Submodule.coe_subtype, LinearMap.id_apply, p]
      exact sub_add_cancel x _)

open scoped Classical in
universe u in
/-- **Steinitz decomposition (weak form).** A finitely generated torsion-free module over a
Dedekind domain is isomorphic to a finite product of nonzero ideals. -/
theorem exists_equiv_pi_ideals : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsTorsionFree R M], ∃ (ι : Type) (_ : Fintype ι) (J : ι → Ideal R), (∀ i, J i ≠ ⊥) ∧
      Nonempty (M ≃ₗ[R] ((i : ι) → J i)) := by
  intro M _ _ _ _
  induction hn : finrank R M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  haveI := projective_of_isTorsionFree (R := R) M
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R M)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hsx : s x ≠ 0 := fun h => hx (by
    have := LinearMap.congr_fun hs x; simpa [h] using this.symm)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hsx
  let g : M →ₗ[R] R := (Finsupp.lapply i : (M →₀ R) →ₗ[R] R) ∘ₗ s
  let J : Ideal R := LinearMap.range g
  have hJ : J ≠ ⊥ := fun h => hi (by
    have : g x ∈ J := LinearMap.mem_range_self g x
    rw [h, Submodule.mem_bot] at this; simpa [g] using this)
  haveI := projective_of_isTorsionFree (R := R) J
  let e := equivKerProdOfProjective g.rangeRestrict g.surjective_rangeRestrict
  have hrank : finrank R M = finrank R J + finrank R (LinearMap.ker g.rangeRestrict) := by
    rw [← Submodule.finrank_quotient_add_finrank (LinearMap.ker g.rangeRestrict),
      (g.rangeRestrict.quotKerEquivOfSurjective g.surjective_rangeRestrict).finrank_eq]
  have hJpos : finrank R J ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hax⟩ := (Module.finrank_eq_zero_iff.mp h0) ⟨g x, LinearMap.mem_range_self g x⟩
    have : a * g x = 0 := congrArg Subtype.val hax
    exact hi (by simpa [g, ha] using this)
  obtain ⟨ι, hι, Jk, hJk, ⟨eK⟩⟩ := ih (finrank R (LinearMap.ker g.rangeRestrict)) (by omega)
    (LinearMap.ker g.rangeRestrict) rfl
  refine ⟨Option ι, inferInstance, fun o => o.elim J Jk, fun o => ?_, ⟨?_⟩⟩
  · cases o with
    | none => exact hJ
    | some j => exact hJk j
  · let eO : (J × ((j : ι) → Jk j)) ≃ₗ[R] ((o : Option ι) → ↥((o.elim J Jk : Ideal R))) :=
      { (Equiv.piOptionEquivProd (β := fun o => ↥((o.elim J Jk : Ideal R)))).symm with
        map_add' := fun a b => by funext o; cases o <;> rfl
        map_smul' := fun r a => by funext o; cases o <;> rfl }
    exact e.trans ((LinearEquiv.prodComm R (LinearMap.ker g.rangeRestrict) J).trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl R J) eK).trans eO))

end ArithCoh.Deligne.FRR
