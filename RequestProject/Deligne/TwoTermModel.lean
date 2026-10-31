import RequestProject.Deligne.TwoTermComp

/-!
# Perfect models of a two-term complex and independence of the model

Deligne §1.1 (D1), over an arbitrary commutative ring `R`. Let `C = (C⁰ → C¹)` be any two-term
complex of `R`-modules (for instance a Čech complex computing `Rf_*F`). A **perfect model** of `C`
is a two-term complex `K = (P⁰ → P¹)` of finite projective modules of constant ranks with a
quasi-isomorphism `u : K → C`.

* `IsQIso.of_homotopy`: being a quasi-isomorphism is homotopy invariant.
* `IsQIso.of_comp`: two out of three (if `v` and `v ∘ g` are quasi-isomorphisms, so is `g`).
* `exists_lift`: for models `u : K → C` and `u' : K' → C` there is a chain map `g : K → K'` with
  `u' ∘ g ≃ u` (`P¹` projective suffices). It is a quasi-isomorphism (`lift_isQIso`).
* `lift_homotopic`: two such lifts are homotopic.
* Hence `detQ g` does not depend on the lift (`detQ_lift_indep`). `modelIso` is the resulting
  canonical isomorphism `detCx K ≃ detCx K'`, with `modelIso_self` and `modelIso_trans`. So
  the determinant of `C` is well defined **independently of the model**.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

section Htpy

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1}

/-- **Homotopy invariance of quasi-isomorphisms.** -/
theorem IsQIso.of_homotopy {f0 g0 : P0 →ₗ[R] Q0} {f1 g1 : P1 →ₗ[R] Q1}
    (hf : IsQIso d d' f0 f1) (h : P1 →ₗ[R] Q0) (h0 : f0 = g0 + h ∘ₗ d)
    (h1 : f1 = g1 + d' ∘ₗ h) : IsQIso d d' g0 g1 := by
  let θ : (P1 × Q0) ≃ₗ[R] (P1 × Q0) :=
    { toFun := fun w => (w.1, w.2 - h w.1)
      invFun := fun w => (w.1, w.2 + h w.1)
      map_add' := fun a b => by ext <;> simp; abel
      map_smul' := fun c a => by ext <;> simp [smul_sub]
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  have hin : ∀ x, coneIn d g0 x = θ (coneIn d f0 x) := fun x => by
    ext <;> simp [θ, h0]
  have hout : ∀ w, coneOut d' f1 w = coneOut d' g1 (θ w) := fun w => by
    simp [θ, h1]; abel
  refine ⟨fun x y hxy => hf.inj (θ.injective (by rw [← hin, ← hin, hxy])), ?_, fun z => ?_⟩
  · intro w
    constructor
    · intro hw
      have : coneOut d' f1 (θ.symm w) = 0 := by rw [hout, LinearEquiv.apply_symm_apply, hw]
      obtain ⟨x, hx⟩ := (hf.exact _).mp this
      exact ⟨x, by rw [hin, hx, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      rw [hin, ← hout]
      exact hf.exact.apply_apply_eq_zero x
  · obtain ⟨w, hw⟩ := hf.surj z
    exact ⟨θ w, by rw [← hout, hw]⟩

end Htpy

section Lift

variable {P0 P1 Q0 Q1 C0 C1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1}
  {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}

/-- For a quasi-isomorphism `v : K' → C`, `Q⁰` is the kernel of the cone map. -/
def coneKerEquiv (hv : IsQIso d' dC v0 v1) : Q0 ≃ₗ[R] LinearMap.ker (coneOut dC v1) :=
  LinearEquiv.ofBijective ((coneIn d' v0).codRestrict _ fun y => hv.exact.apply_apply_eq_zero y)
    ⟨fun a b hab => hv.inj (congrArg Subtype.val hab), fun ⟨w, hw⟩ => by
      obtain ⟨y, hy⟩ := (hv.exact w).mp hw
      exact ⟨y, Subtype.ext hy⟩⟩

lemma coneIn_coneKerEquiv_symm (hv : IsQIso d' dC v0 v1) (w : LinearMap.ker (coneOut dC v1)) :
    coneIn d' v0 ((coneKerEquiv hv).symm w) = w := by
  have := congrArg Subtype.val ((coneKerEquiv hv).apply_symm_apply w)
  exact this

/-- **Two out of three**: if `v` and `v ∘ g` are quasi-isomorphisms, so is `g`. -/
theorem IsQIso.of_comp {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hg : g1 ∘ₗ d = d' ∘ₗ g0) (hv : IsQIso d' dC v0 v1)
    (hvg : IsQIso d dC (v0 ∘ₗ g0) (v1 ∘ₗ g1)) : IsQIso d d' g0 g1 where
  inj x y hxy := hvg.inj (by
    simp only [coneIn_apply, Prod.mk.injEq] at hxy ⊢
    exact ⟨hxy.1, by simp [hxy.2]⟩)
  exact := by
    intro w
    constructor
    · intro hw
      simp only [coneOut_apply, sub_eq_zero] at hw
      have h1 : coneOut dC (v1 ∘ₗ g1) (w.1, v0 w.2) = 0 := by
        simp [hw, hv.comm]
      obtain ⟨x, hx⟩ := (hvg.exact _).mp h1
      simp only [coneIn_apply, LinearMap.comp_apply, Prod.mk.injEq] at hx
      refine ⟨x, ?_⟩
      have h2 : coneIn d' v0 (w.2 - g0 x) = 0 := by
        have hd : d' (g0 x) = g1 (d x) := (LinearMap.congr_fun hg x).symm
        simp only [coneIn_apply, map_sub, hd, hx.1, hw, hx.2, sub_self, Prod.mk_zero_zero]
      have := hv.inj (h2.trans (map_zero _).symm)
      ext
      · simp [hx.1]
      · simp [sub_eq_zero.mp this]
    · rintro ⟨x, rfl⟩
      simp [← LinearMap.comp_apply g1 d, hg]
  surj z := by
    obtain ⟨⟨y, c⟩, hyc⟩ := hvg.surj (v1 z)
    simp only [coneOut_apply, LinearMap.comp_apply] at hyc
    have h1 : coneOut dC v1 (z - g1 y, -c) = 0 := by simp [← hyc]
    obtain ⟨q, hq⟩ := (hv.exact _).mp h1
    simp only [coneIn_apply, Prod.mk.injEq] at hq
    refine ⟨(y, -q), ?_⟩
    simp [hq.1]

variable [Module.Projective R P1]

/-- **Lifting along a quasi-isomorphism** (`P¹` projective): for a chain map `u : K → C` and a
quasi-isomorphism `v : K' → C` there are `g : K → K'` and a homotopy `u ≃ v ∘ g`. -/
theorem exists_lift (hv : IsQIso d' dC v0 v1) (u0 : P0 →ₗ[R] C0) (u1 : P1 →ₗ[R] C1)
    (hu : u1 ∘ₗ d = dC ∘ₗ u0) :
    ∃ (g0 : P0 →ₗ[R] Q0) (g1 : P1 →ₗ[R] Q1) (h : P1 →ₗ[R] C0),
      g1 ∘ₗ d = d' ∘ₗ g0 ∧ u0 = v0 ∘ₗ g0 + h ∘ₗ d ∧ u1 = v1 ∘ₗ g1 + dC ∘ₗ h := by
  obtain ⟨L, hL⟩ := Module.projective_lifting_property (coneOut dC v1) u1 hv.surj
  let g1 := LinearMap.fst R Q1 C0 ∘ₗ L
  let h := -(LinearMap.snd R Q1 C0 ∘ₗ L)
  have hu1 : u1 = v1 ∘ₗ g1 + dC ∘ₗ h := by
    rw [← hL]; ext y; simp [g1, h, sub_eq_add_neg]
  have hker : ∀ x, coneOut dC v1 (g1 (d x), u0 x - h (d x)) = 0 := by
    intro x
    have e1 := LinearMap.congr_fun hu1 (d x)
    have e2 := LinearMap.congr_fun hu x
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at e1 e2
    simp only [coneOut_apply, map_sub]
    rw [← e2, e1]; abel
  let g0 : P0 →ₗ[R] Q0 := (coneKerEquiv hv).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (LinearMap.prod (g1 ∘ₗ d) (u0 - h ∘ₗ d)) (fun x => hker x)
  have hg0 : ∀ x, coneIn d' v0 (g0 x) = (g1 (d x), u0 x - h (d x)) := fun x =>
    coneIn_coneKerEquiv_symm hv _
  refine ⟨g0, g1, h, ?_, ?_, hu1⟩
  · ext x; exact (congrArg Prod.fst (hg0 x)).symm
  · ext x
    have := congrArg Prod.snd (hg0 x)
    simp only [coneIn_apply] at this
    simp [this]

/-- **Uniqueness of lifts up to homotopy.** -/
theorem lift_homotopic (hv : IsQIso d' dC v0 v1) {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1}
    {g0 g0' : P0 →ₗ[R] Q0} {g1 g1' : P1 →ₗ[R] Q1} {h h' : P1 →ₗ[R] C0}
    (hg : g1 ∘ₗ d = d' ∘ₗ g0) (hg' : g1' ∘ₗ d = d' ∘ₗ g0')
    (h0 : u0 = v0 ∘ₗ g0 + h ∘ₗ d) (h1 : u1 = v1 ∘ₗ g1 + dC ∘ₗ h)
    (h0' : u0 = v0 ∘ₗ g0' + h' ∘ₗ d) (h1' : u1 = v1 ∘ₗ g1' + dC ∘ₗ h') :
    ∃ k : P1 →ₗ[R] Q0, g0 = g0' + k ∘ₗ d ∧ g1 = g1' + d' ∘ₗ k := by
  have hker : ∀ y, coneOut dC v1 (g1 y - g1' y, h' y - h y) = 0 := by
    intro y
    have e1 := LinearMap.congr_fun h1 y
    have e2 := LinearMap.congr_fun h1' y
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at e1 e2
    simp only [coneOut_apply, map_sub]
    have : v1 (g1 y) + dC (h y) = v1 (g1' y) + dC (h' y) := e1.symm.trans e2
    linear_combination (norm := abel) this
  let k : P1 →ₗ[R] Q0 := (coneKerEquiv hv).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (LinearMap.prod (g1 - g1') (h' - h)) (fun y => hker y)
  have hk : ∀ y, coneIn d' v0 (k y) = (g1 y - g1' y, h' y - h y) := fun y =>
    coneIn_coneKerEquiv_symm hv _
  refine ⟨k, ?_, ?_⟩
  · ext x
    have hx : coneIn d' v0 (k (d x)) = coneIn d' v0 (g0 x - g0' x) := by
      rw [hk]
      have e1 := LinearMap.congr_fun hg x
      have e2 := LinearMap.congr_fun hg' x
      have e3 := LinearMap.congr_fun h0 x
      have e4 := LinearMap.congr_fun h0' x
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at e1 e2 e3 e4
      ext
      · simp [e1, e2]
      · show h' (d x) - h (d x) = v0 (g0 x - g0' x)
        rw [map_sub, sub_eq_sub_iff_add_eq_add]
        have := e3.symm.trans e4
        rw [add_comm (h' (d x)), ← this, add_comm]
    have := hv.inj hx
    simp [this]
  · ext y
    have := congrArg Prod.fst (hk y)
    simp only [coneIn_apply] at this
    simp [this]

end Lift

/-! ### The canonical isomorphism between the determinants of two models -/

section ModelIso

variable {P0 P1 Q0 Q1 S0 S1 C0 C1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {d'' : S0 →ₗ[R] S1} {dC : C0 →ₗ[R] C1}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}
  {w0 : S0 →ₗ[R] C0} {w1 : S1 →ₗ[R] C1}

lemma IsQIso.comm' {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1} (hq : IsQIso d d' f0 f1) :
    f1 ∘ₗ d = d' ∘ₗ f0 := LinearMap.ext hq.comm

/-- A **lift** of the model `u` along the model `v`: a chain map `g` with a homotopy `u ≃ v ∘ g`. -/
structure IsLift (d : P0 →ₗ[R] P1) (d' : Q0 →ₗ[R] Q1) (dC : C0 →ₗ[R] C1)
    (u0 : P0 →ₗ[R] C0) (u1 : P1 →ₗ[R] C1) (v0 : Q0 →ₗ[R] C0) (v1 : Q1 →ₗ[R] C1)
    (g0 : P0 →ₗ[R] Q0) (g1 : P1 →ₗ[R] Q1) : Prop where
  comm : g1 ∘ₗ d = d' ∘ₗ g0
  htpy : ∃ h : P1 →ₗ[R] C0, u0 = v0 ∘ₗ g0 + h ∘ₗ d ∧ u1 = v1 ∘ₗ g1 + dC ∘ₗ h

/-- A lift between models is a quasi-isomorphism. -/
theorem IsLift.isQIso {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1} (hu : IsQIso d dC u0 u1)
    (hv : IsQIso d' dC v0 v1) (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1) : IsQIso d d' g0 g1 := by
  obtain ⟨h, h0, h1⟩ := hl.htpy
  exact IsQIso.of_comp hl.comm hv (hu.of_homotopy h h0 h1)

/-- Lifts exist when `P¹` is projective. -/
theorem IsLift.exists [Module.Projective R P1] (hu : IsQIso d dC u0 u1)
    (hv : IsQIso d' dC v0 v1) : ∃ g0 g1, IsLift d d' dC u0 u1 v0 v1 g0 g1 := by
  obtain ⟨g0, g1, h, hc, h0, h1⟩ := exists_lift hv u0 u1 hu.comm'
  exact ⟨g0, g1, hc, h, h0, h1⟩

/-- The identity is a lift of a model along itself. -/
theorem IsLift.refl : IsLift d d dC u0 u1 u0 u1 LinearMap.id LinearMap.id :=
  ⟨by simp, 0, by simp, by simp⟩

/-- Lifts compose. -/
theorem IsLift.trans {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1} {g0' : Q0 →ₗ[R] S0}
    {g1' : Q1 →ₗ[R] S1} (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1)
    (hl' : IsLift d' d'' dC v0 v1 w0 w1 g0' g1') :
    IsLift d d'' dC u0 u1 w0 w1 (g0' ∘ₗ g0) (g1' ∘ₗ g1) := by
  obtain ⟨h, h0, h1⟩ := hl.htpy
  obtain ⟨h', h0', h1'⟩ := hl'.htpy
  refine ⟨?_, h' ∘ₗ g1 + h, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, hl.comm, ← LinearMap.comp_assoc, hl'.comm, LinearMap.comp_assoc]
  · rw [h0, h0', LinearMap.add_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← hl.comm, LinearMap.comp_assoc, add_assoc]
  · rw [h1, h1', LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc,
      LinearMap.comp_assoc, add_assoc]

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S0] [Module.Projective R S0] [Module.Finite R S1] [Module.Projective R S1]
  {p0 p1 q0 q1 s0 s1 : ℕ} [Nontrivial R]

/-- **Independence of the lift**: all lifts induce the same isomorphism of determinants. -/
theorem detQ_lift_indep (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    {g0 g0' : P0 →ₗ[R] Q0} {g1 g1' : P1 →ₗ[R] Q1} (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1)
    (hl' : IsLift d d' dC u0 u1 v0 v1 g0' g1')
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ (hl.isQIso hu hv) hP0 hP1 hQ0 hQ1 φ = detQ (hl'.isQIso hu hv) hP0 hP1 hQ0 hQ1 φ := by
  obtain ⟨h, h0, h1⟩ := hl.htpy
  obtain ⟨h', h0', h1'⟩ := hl'.htpy
  obtain ⟨k, hk0, hk1⟩ := lift_homotopic hv hl.comm hl'.comm h0 h1 h0' h1'
  exact detQ_homotopy _ _ k hk0 hk1 hP0 hP1 hQ0 hQ1 φ

/-- **The canonical isomorphism between the determinants of two perfect models** of `C`. -/
def modelIso (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R] detCx (R := R) Q0 Q1 q0 q1 :=
  detQ ((IsLift.exists hu hv).choose_spec.choose_spec.isQIso hu hv) hP0 hP1 hQ0 hQ1

/-- `modelIso` is computed by **any** lift. -/
theorem modelIso_eq (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1} (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hv hP0 hP1 hQ0 hQ1 φ = detQ (hl.isQIso hu hv) hP0 hP1 hQ0 hQ1 φ :=
  detQ_lift_indep hu hv (IsLift.exists hu hv).choose_spec.choose_spec hl hP0 hP1 hQ0 hQ1 φ

/-- **`modelIso` of a model with itself is the identity.** -/
theorem modelIso_self (hu : IsQIso d dC u0 u1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (φ : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hu hP0 hP1 hP0 hP1 φ = φ := by
  rw [modelIso_eq hu hu IsLift.refl]
  exact detQ_id hP0 hP1 φ

/-- **Cocycle condition**: `modelIso K' K'' ∘ modelIso K K' = modelIso K K''`. -/
theorem modelIso_trans (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (hw : IsQIso d'' dC w0 w1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (hS0 : HasRank (R := R) S0 s0) (hS1 : HasRank (R := R) S1 s1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    modelIso hv hw hQ0 hQ1 hS0 hS1 (modelIso hu hv hP0 hP1 hQ0 hQ1 φ) =
      modelIso hu hw hP0 hP1 hS0 hS1 φ := by
  obtain ⟨g0, g1, hl⟩ := IsLift.exists hu hv
  obtain ⟨g0', g1', hl'⟩ := IsLift.exists hv hw
  rw [modelIso_eq hu hv hl, modelIso_eq hv hw hl', modelIso_eq hu hw (hl.trans hl'),
    ← detQ_comp (hl.isQIso hu hv) (hl'.isQIso hv hw)]

end ModelIso

end ArithCoh.Deligne
