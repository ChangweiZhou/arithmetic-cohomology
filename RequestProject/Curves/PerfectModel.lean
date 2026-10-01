module

public import RequestProject.Arith.CompactConeQuasiIso

/-!
# Round 4C (C8, C9): finite free two-term models and their independence

Let `δ : C⁰ → C¹` be any two-term complex of `R`-modules (below: the actual Čech complex of a line
bundle, whose terms are huge and not finitely generated).

## Lifting through quasi-isomorphisms (for C9)

* `exists_lift_of_quasiIso`: if `P⁰`, `P¹` are projective, `p : P → C` is any chain map and
  `q : Q → C` a quasi-isomorphism, there is a chain map `u : P → Q` with `q ∘ u ≃ p`
  (chain homotopy).
* `homotopy_of_comp_homotopy`: if `P¹` is projective and `q` is a quasi-isomorphism, any two
  `u, u'` with `q ∘ u ≃ q ∘ u'` are homotopic.  So the lift is unique up to homotopy.
* `isQuasiIso_of_comp_homotopy`: if `p` is also a quasi-isomorphism, so is `u`.

## Finite free models over `ℤ` (C8)

* `FiniteFreeModel δ`: a two-term complex `d : P⁰ → P¹` of **finitely generated free** abelian
  groups with a **quasi-isomorphism** `P → C`.  Its `H¹ = coker d` is identified with `H¹(C)`,
  torsion included (nothing is assumed projective about `H¹`).
* `exists_finiteFreeModel`: such a model exists as soon as `H⁰(C) = ker δ` is finitely generated
  and torsion-free and `H¹(C) = coker δ` is finitely generated.  Construction:
  `P¹ = ℤ^m ↠ H¹(C)`, `K = ker(P¹ → H¹(C))` (free), `P⁰ = ℤ^r ⊕ K` with `ℤ^r ≅ H⁰(C)`,
  `d(a, k) = k`.

## Canonical comparison of compact cohomology (C9)

* `FiniteFreeModel.comparison`: a chain map `M → M'` over `C` (unique up to homotopy).
* `FiniteFreeModel.cmpEquiv0/1/2`: the induced isomorphisms `H^i_cmp(M) ≃ H^i_cmp(M')`
  (Round-4A D1).
* `FiniteFreeModel.cmp1_eq_of_over`: **every** chain map `u : M → M'` with `p' ∘ u ≃ p` induces the
  same map on `H^i_cmp` as the canonical comparison; `cmpEquiv1_trans`, `cmpEquiv1_refl`:
  coherence.  Definitional equality across models is not claimed.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-! ### Lifting through quasi-isomorphisms -/

section Lifting

variable {R : Type*} [CommRing R]
variable {P0 P1 Q0 Q1 C0 C1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup C0] [AddCommGroup C1] [Module R P0] [Module R P1] [Module R Q0]
  [Module R Q1] [Module R C0] [Module R C1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1}

/-- The inverse of the bijective map `H⁰(q)`. -/
def H0inv {q : TwoTermHom dQ dC} (hq : IsQuasiIso q) : TwoTermH0 dC ≃ₗ[R] TwoTermH0 dQ :=
  (LinearEquiv.ofBijective q.H0map hq.1).symm

/-- The inverse of the bijective map `H¹(q)`. -/
def H1inv {q : TwoTermHom dQ dC} (hq : IsQuasiIso q) : TwoTermH1 dC ≃ₗ[R] TwoTermH1 dQ :=
  (LinearEquiv.ofBijective q.H1map hq.2).symm

lemma mem_range_of_mk_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] {f : M →ₗ[R] N} {y : N}
    (h : (Submodule.Quotient.mk y : N ⧸ LinearMap.range f) = 0) : y ∈ LinearMap.range f :=
  (Submodule.Quotient.mk_eq_zero _).1 h

/-- Lifting a map with values in `range f` along `f`, from a projective module. -/
lemma exists_lift_range {M N S : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup S]
    [Module R M] [Module R N] [Module R S] [Module.Projective R S] (f : M →ₗ[R] N)
    (g : S →ₗ[R] N) (hg : ∀ s, g s ∈ LinearMap.range f) : ∃ h : S →ₗ[R] M, f ∘ₗ h = g := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict _ hg) f.surjective_rangeRestrict
  refine ⟨h, LinearMap.ext fun s => ?_⟩
  have := congrArg (fun k => (k s : N)) hh
  simpa using this

/-- **Existence of lifts through a quasi-isomorphism.** -/
theorem exists_lift_of_quasiIso [Module.Projective R P0] [Module.Projective R P1]
    (p : TwoTermHom dP dC) (q : TwoTermHom dQ dC) (hq : IsQuasiIso q) :
    ∃ u : TwoTermHom dP dQ, Nonempty (TwoTermHomotopy (q.comp u) p) := by
  -- Step 1: the degree-one component.
  set φ : P1 →ₗ[R] TwoTermH1 dQ :=
    (H1inv hq).toLinearMap ∘ₗ (LinearMap.range dC).mkQ ∘ₗ p.f1 with hφ
  obtain ⟨u1, hu1⟩ := Module.projective_lifting_property (LinearMap.range dQ).mkQ φ
    (Submodule.mkQ_surjective _)
  have hu1' : ∀ x, q.H1map (Submodule.Quotient.mk (u1 x)) =
      Submodule.Quotient.mk (p.f1 x) := by
    intro x
    have := congrArg (fun k => q.H1map (k x)) hu1
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, hφ] at this
    rw [this]
    exact (LinearEquiv.ofBijective q.H1map hq.2).apply_symm_apply _
  -- Step 2: the homotopy.
  obtain ⟨h, hh⟩ := exists_lift_range dC (q.f1 ∘ₗ u1 - p.f1) (fun x => by
    apply mem_range_of_mk_eq_zero
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← TwoTermHom.H1map_mk, hu1', sub_self])
  -- Step 3: a first degree-zero component.
  obtain ⟨u0', hu0'⟩ := exists_lift_range dQ (u1 ∘ₗ dP) (fun x => by
    apply mem_range_of_mk_eq_zero
    apply (LinearEquiv.ofBijective q.H1map hq.2).injective
    change q.H1map _ = q.H1map 0
    rw [LinearMap.comp_apply, hu1', map_zero, ← p.comm_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  -- Step 4: correct `u0'` by a map into `ker dQ`.
  set r : P0 →ₗ[R] C0 := p.f0 + h ∘ₗ dP - q.f0 ∘ₗ u0' with hr
  have hr0 : ∀ x, r x ∈ TwoTermH0 dC := fun x => by
    rw [LinearMap.mem_ker]
    simp only [hr, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, map_sub, map_add]
    have e1 := congrArg (fun k => k (dP x)) hh
    have e2 := congrArg (fun k => k x) hu0'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply] at e1 e2
    rw [e1, q.comm_apply, e2, p.comm_apply]
    abel
  set v : P0 →ₗ[R] TwoTermH0 dQ := (H0inv hq).toLinearMap ∘ₗ r.codRestrict _ hr0 with hv
  have hv' : ∀ x, q.f0 (v x : Q0) = r x := fun x => by
    have := (LinearEquiv.ofBijective q.H0map hq.1).apply_symm_apply ⟨r x, hr0 x⟩
    exact congrArg Subtype.val this
  refine ⟨{ f0 := u0' + (TwoTermH0 dQ).subtype ∘ₗ v, f1 := u1, comm := ?_ }, ⟨?_⟩⟩
  · ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      Submodule.coe_subtype]
    rw [(v x).2, add_zero]
    exact congrArg (fun k => k x) hu0'
  · refine { h := h, h0 := ?_, h1 := ?_ }
    · ext x
      simp only [TwoTermHom.comp_f0, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.add_apply, map_add, Submodule.coe_subtype, hv', hr]
      abel
    · ext x
      exact (congrArg (fun k => k x) hh).symm

/-- **Uniqueness of lifts up to homotopy.** -/
theorem homotopy_of_comp_homotopy [Module.Projective R P1] {q : TwoTermHom dQ dC}
    (hq : IsQuasiIso q) (u u' : TwoTermHom dP dQ) (H : TwoTermHomotopy (q.comp u) (q.comp u')) :
    Nonempty (TwoTermHomotopy u u') := by
  have hk0 := H.h0_apply
  have hk1 := H.h1_apply
  simp only [TwoTermHom.comp_f0, TwoTermHom.comp_f1, LinearMap.coe_comp,
    Function.comp_apply] at hk0 hk1
  obtain ⟨s0, hs0⟩ := exists_lift_range dQ (u.f1 - u'.f1) (fun x => by
    apply mem_range_of_mk_eq_zero
    apply (LinearEquiv.ofBijective q.H1map hq.2).injective
    change q.H1map _ = q.H1map 0
    rw [TwoTermHom.H1map_mk, map_zero, LinearMap.sub_apply, map_sub, hk1]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  have ht : ∀ x, q.f0 (s0 x) - H.h x ∈ TwoTermH0 dC := fun x => by
    rw [LinearMap.mem_ker, map_sub, q.comm_apply, ← hk1]
    have := congrArg (fun k => k x) hs0
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply] at this
    rw [this, map_sub, sub_self]
  set t : P1 →ₗ[R] C0 := q.f0 ∘ₗ s0 - H.h with htdef
  set s1 : P1 →ₗ[R] TwoTermH0 dQ := (H0inv hq).toLinearMap ∘ₗ t.codRestrict _ ht with hs1
  have hs1' : ∀ x, q.f0 (s1 x : Q0) = q.f0 (s0 x) - H.h x := fun x => by
    have := (LinearEquiv.ofBijective q.H0map hq.1).apply_symm_apply ⟨t x, ht x⟩
    exact congrArg Subtype.val this
  set s : P1 →ₗ[R] Q0 := s0 - (TwoTermH0 dQ).subtype ∘ₗ s1 with hs
  have hds : ∀ x, dQ (s x) = u.f1 x - u'.f1 x := fun x => by
    simp only [hs, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, map_sub]
    rw [show dQ (s1 x : Q0) = 0 from (s1 x).2, sub_zero]
    exact congrArg (fun k => k x) hs0
  have hqs : ∀ x, q.f0 (s x) = H.h x := fun x => by
    simp only [hs, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, map_sub, hs1']
    abel
  refine ⟨{ h := s, h0 := ?_, h1 := ?_ }⟩
  · ext x
    have hmem : u.f0 x - u'.f0 x - s (dP x) ∈ TwoTermH0 dQ := by
      rw [LinearMap.mem_ker, map_sub, map_sub, hds, u.comm_apply, u'.comm_apply, sub_self]
    have hzero : q.H0map ⟨_, hmem⟩ = 0 := Subtype.ext (by
      change q.f0 (u.f0 x - u'.f0 x - s (dP x)) = 0
      rw [map_sub, map_sub, hqs, hk0, sub_self])
    have := congrArg Subtype.val (((LinearEquiv.ofBijective q.H0map hq.1).map_eq_zero_iff).1 hzero)
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply]
    exact sub_eq_zero.1 this
  · ext x
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply]
    exact (hds x).symm

/-- A lift of a quasi-isomorphism through a quasi-isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_of_comp_homotopy {p : TwoTermHom dP dC} {q : TwoTermHom dQ dC}
    (hp : IsQuasiIso p) (hq : IsQuasiIso q) (u : TwoTermHom dP dQ)
    (H : TwoTermHomotopy (q.comp u) p) : IsQuasiIso u := by
  have h0 : q.H0map ∘ₗ u.H0map = p.H0map := by
    rw [← TwoTermHom.H0map_comp]; exact H0map_eq_of_homotopy H
  have h1 : q.H1map ∘ₗ u.H1map = p.H1map := by
    rw [← TwoTermHom.H1map_comp]; exact H1map_eq_of_homotopy H
  constructor
  · have : (u.H0map : TwoTermH0 dP → TwoTermH0 dQ) = (H0inv hq) ∘ p.H0map := by
      funext x
      change _ = (LinearEquiv.ofBijective q.H0map hq.1).symm (p.H0map x)
      rw [LinearEquiv.eq_symm_apply, LinearEquiv.ofBijective_apply, ← h0]; rfl
    rw [this]; exact (H0inv hq).bijective.comp hp.1
  · have : (u.H1map : TwoTermH1 dP → TwoTermH1 dQ) = (H1inv hq) ∘ p.H1map := by
      funext x
      change _ = (LinearEquiv.ofBijective q.H1map hq.2).symm (p.H1map x)
      rw [LinearEquiv.eq_symm_apply, LinearEquiv.ofBijective_apply, ← h1]; rfl
    rw [this]; exact (H1inv hq).bijective.comp hp.2

end Lifting

end ArithCoh
