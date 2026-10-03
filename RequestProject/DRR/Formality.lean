module

public import RequestProject.BaseLinear.OKModel

/-!
# Chain maps of finite projective two-term complexes from cohomology isomorphisms

Over a Dedekind domain a two-term complex of finite projective modules maps to any
two-term complex by an actual chain map inducing any prescribed pair of isomorphisms on
`H⁰ = ker` and on `H¹ = coker`. The degree-one component lifts through
`Q¹ → coker dQ`; the degree-zero component lifts through `dQ`, and is then
corrected on the direct summand `ker dP` so that it induces the prescribed map on `H⁰`.

This is a purely algebraic statement. It is the bridge by which module-level
duality isomorphisms become actual chain-level quasi-isomorphisms. No claim is made that
the chain map is canonical: only its maps on cohomology are prescribed.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR

open ArithCoh

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0] [AddCommGroup Q1]
  [Module R P0] [Module R P1] [Module R Q0] [Module R Q1]

/-- The kernel of a differential between finite projective modules over a Dedekind
domain is a direct summand: there is a retraction onto it. -/
theorem exists_retraction_ker [Module.Finite R P0] [Module.Projective R P1]
    (dP : P0 →ₗ[R] P1) :
    ∃ r : P0 →ₗ[R] LinearMap.ker dP, ∀ k : LinearMap.ker dP, r (k : P0) = k := by
  haveI : Module.Flat R P1 := inferInstance
  haveI : Module.IsTorsionFree R P1 := isTorsionFree_of_flat_dedekind
  haveI : Module.IsTorsionFree R (LinearMap.range dP) :=
    isTorsionFree_of_injective (LinearMap.range dP).subtype Subtype.val_injective
  haveI : Module.Finite R (LinearMap.range dP) := Module.Finite.range dP
  haveI : Module.Projective R (LinearMap.range dP) :=
    projective_of_finite_torsionFree_dedekind (R := R) (LinearMap.range dP)
  obtain ⟨s, hs⟩ := dP.rangeRestrict.exists_rightInverse_of_surjective dP.range_rangeRestrict
  have key : ∀ y : LinearMap.range dP, dP (s y) = (y : P1) := fun y => by
    have := congrArg (fun g => (g y : P1)) hs
    simpa using this
  let r0 : P0 →ₗ[R] P0 := LinearMap.id - s ∘ₗ dP.rangeRestrict
  have hmem : ∀ x : P0, r0 x ∈ LinearMap.ker dP := fun x => by
    rw [LinearMap.mem_ker]
    simp only [r0, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp,
      Function.comp_apply, map_sub]
    rw [key]
    simp
  refine ⟨r0.codRestrict (LinearMap.ker dP) hmem, fun k => ?_⟩
  apply Subtype.ext
  have hk : dP.rangeRestrict (k : P0) = 0 := Subtype.ext k.2
  simp [r0, hk]

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Projective R P1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- **Formality of finite projective two-term complexes.** Any two isomorphisms
`H⁰(P) ≃ H⁰(Q)` and `H¹(P) ≃ H¹(Q)` are induced by an actual chain map `P → Q`. -/
theorem exists_twoTermHom_of_cohomology_equiv
    (e0 : TwoTermH0 dP ≃ₗ[R] TwoTermH0 dQ) (e1 : TwoTermH1 dP ≃ₗ[R] TwoTermH1 dQ) :
    ∃ u : TwoTermHom dP dQ, u.H0map = e0.toLinearMap ∧ u.H1map = e1.toLinearMap := by
  -- the degree-one component lifts `e1 ∘ (P¹ → coker dP)` through `Q¹ → coker dQ`
  obtain ⟨u1, hu1⟩ := Module.projective_lifting_property (LinearMap.range dQ).mkQ
    (e1.toLinearMap ∘ₗ (LinearMap.range dP).mkQ) (Submodule.mkQ_surjective _)
  have hu1' : ∀ x, (Submodule.Quotient.mk (u1 x) : Q1 ⧸ LinearMap.range dQ) =
      e1 (Submodule.Quotient.mk x) := fun x => congrArg (fun k => k x) hu1
  -- a first degree-zero component
  obtain ⟨u0, hu0⟩ := exists_lift_range dQ (u1 ∘ₗ dP) (fun x => by
    apply mem_range_of_mk_eq_zero
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [hu1']
    have h0 : (Submodule.Quotient.mk (dP x) : P1 ⧸ LinearMap.range dP) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [h0, map_zero])
  -- correct on the summand `ker dP`
  obtain ⟨r, hr⟩ := exists_retraction_ker dP
  let f0 : P0 →ₗ[R] Q0 :=
    u0 + (LinearMap.ker dQ).subtype ∘ₗ e0.toLinearMap ∘ₗ r -
      u0 ∘ₗ (LinearMap.ker dP).subtype ∘ₗ r
  have hcomm : dQ ∘ₗ f0 = u1 ∘ₗ dP := by
    refine LinearMap.ext fun x => ?_
    have h1 : dQ (u0 x) = u1 (dP x) := congrArg (fun k => k x) hu0
    have h2 : dQ (u0 ((r x : LinearMap.ker dP) : P0)) = u1 (dP ((r x : LinearMap.ker dP) : P0)) :=
      congrArg (fun k => k ((r x : LinearMap.ker dP) : P0)) hu0
    have h3 : dP ((r x : LinearMap.ker dP) : P0) = 0 := (r x).2
    have h4 : dQ ((e0 (r x) : LinearMap.ker dQ) : Q0) = 0 := (e0 (r x)).2
    simp only [f0, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      LinearMap.sub_apply, map_add, map_sub, Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [h1, h2, h3, h4, map_zero]
    simp
  refine ⟨{ f0 := f0, f1 := u1, comm := hcomm }, ?_, ?_⟩
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have hrx : r (x : P0) = x := hr x
    simp [TwoTermHom.H0map_coe, f0, hrx]
  · refine LinearMap.ext fun y => ?_
    induction y using Submodule.Quotient.induction_on with | _ y =>
    simp [hu1']

/-- The chain map of `exists_twoTermHom_of_cohomology_equiv` is a quasi-isomorphism. -/
theorem exists_quasiIso_of_cohomology_equiv
    (e0 : TwoTermH0 dP ≃ₗ[R] TwoTermH0 dQ) (e1 : TwoTermH1 dP ≃ₗ[R] TwoTermH1 dQ) :
    ∃ u : TwoTermHom dP dQ, IsQuasiIso u := by
  obtain ⟨u, hu0, hu1⟩ := exists_twoTermHom_of_cohomology_equiv e0 e1
  refine ⟨u, ?_, ?_⟩
  · rw [hu0]
    exact e0.bijective
  · rw [hu1]
    exact e1.bijective

end ArithCoh.DRR
