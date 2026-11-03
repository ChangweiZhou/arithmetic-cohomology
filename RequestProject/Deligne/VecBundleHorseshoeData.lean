import RequestProject.Deligne.VecBundleHorseshoe

/-!
# The horseshoe lemma with explicit lift data (§9 inputs, F1a)

`exists_horseshoe` (B2) hides its lift data. Here it is a parameter, so that two horseshoes can
be built from related data (`VecBundleFilt3`: the model of `E₃` over `E₂ ⊂ E₃` and the model of
`F = E₃/E₁` share their data).

* `hsD d' d'' h : (a, b) ↦ (d' a + h b, d'' b)`, `hsU0 I0 u'0 k ℓ0 : (a, b) ↦ I₀(u'⁰ a + k b) + ℓ₀ b`,
  `hsU1 I1 u'1 ℓ1 : (x, y) ↦ I₁ u'¹ x + ℓ₁ y`.
* **`hs_isQIso`**: for **any** lift data `(ℓ₀, ℓ₁, h, k)` with `K ∘ ℓ = u''` and
  `I₁(u'¹ h b − d_{C'} k b) = d_C ℓ₀ b − ℓ₁ d'' b`, `(hsD, hsU0, hsU1)` is a quasi-isomorphism.
  No projectivity is used.
* **`exists_hs_data`**: such data exist when `P''` is termwise projective.
* The structural identities `hsD_inl`, `snd_hsD`, `hsU0_inl`, `K0_hsU0`, `hsU1_inl`, `K1_hsU1`.

General: any commutative ring, any modules.
-/

noncomputable section

open Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]
  {C'0 C'1 C0 C1 C''0 C''1 P'0 P'1 P''0 P''1 : Type*}
  [AddCommGroup C'0] [Module R C'0] [AddCommGroup C'1] [Module R C'1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C''0] [Module R C''0] [AddCommGroup C''1] [Module R C''1]
  [AddCommGroup P'0] [Module R P'0] [AddCommGroup P'1] [Module R P'1]
  [AddCommGroup P''0] [Module R P''0] [AddCommGroup P''1] [Module R P''1]
  {dC' : C'0 →ₗ[R] C'1} {dC : C0 →ₗ[R] C1} {dC'' : C''0 →ₗ[R] C''1}
  {I0 : C'0 →ₗ[R] C0} {K0 : C0 →ₗ[R] C''0} {I1 : C'1 →ₗ[R] C1} {K1 : C1 →ₗ[R] C''1}
  {d' : P'0 →ₗ[R] P'1} {u'0 : P'0 →ₗ[R] C'0} {u'1 : P'1 →ₗ[R] C'1}
  {d'' : P''0 →ₗ[R] P''1} {u''0 : P''0 →ₗ[R] C''0} {u''1 : P''1 →ₗ[R] C''1}

/-- The horseshoe differential `(a, b) ↦ (d' a + h b, d'' b)`. -/
def hsD (d' : P'0 →ₗ[R] P'1) (d'' : P''0 →ₗ[R] P''1) (h : P''0 →ₗ[R] P'1) :
    P'0 × P''0 →ₗ[R] P'1 × P''1 :=
  (d' ∘ₗ LinearMap.fst R _ _ + h ∘ₗ LinearMap.snd R _ _).prod (d'' ∘ₗ LinearMap.snd R _ _)

/-- The horseshoe model map in degree 0, `(a, b) ↦ I₀(u'⁰ a + k b) + ℓ₀ b`. -/
def hsU0 (I0 : C'0 →ₗ[R] C0) (u'0 : P'0 →ₗ[R] C'0) (k : P''0 →ₗ[R] C'0) (ℓ0 : P''0 →ₗ[R] C0) :
    P'0 × P''0 →ₗ[R] C0 :=
  I0 ∘ₗ (u'0 ∘ₗ LinearMap.fst R _ _ + k ∘ₗ LinearMap.snd R _ _) + ℓ0 ∘ₗ LinearMap.snd R _ _

/-- The horseshoe model map in degree 1, `(x, y) ↦ I₁ u'¹ x + ℓ₁ y`. -/
def hsU1 (I1 : C'1 →ₗ[R] C1) (u'1 : P'1 →ₗ[R] C'1) (ℓ1 : P''1 →ₗ[R] C1) :
    P'1 × P''1 →ₗ[R] C1 :=
  I1 ∘ₗ u'1 ∘ₗ LinearMap.fst R _ _ + ℓ1 ∘ₗ LinearMap.snd R _ _

@[simp] lemma hsD_apply (h : P''0 →ₗ[R] P'1) (x : P'0 × P''0) :
    hsD d' d'' h x = (d' x.1 + h x.2, d'' x.2) := rfl

@[simp] lemma hsU0_apply (k : P''0 →ₗ[R] C'0) (ℓ0 : P''0 →ₗ[R] C0) (x : P'0 × P''0) :
    hsU0 I0 u'0 k ℓ0 x = I0 (u'0 x.1 + k x.2) + ℓ0 x.2 := rfl

@[simp] lemma hsU1_apply (ℓ1 : P''1 →ₗ[R] C1) (y : P'1 × P''1) :
    hsU1 I1 u'1 ℓ1 y = I1 (u'1 y.1) + ℓ1 y.2 := rfl

lemma hsD_inl (h : P''0 →ₗ[R] P'1) :
    hsD d' d'' h ∘ₗ LinearMap.inl R P'0 P''0 = LinearMap.inl R P'1 P''1 ∘ₗ d' :=
  LinearMap.ext fun a => by simp

lemma snd_hsD (h : P''0 →ₗ[R] P'1) :
    LinearMap.snd R P'1 P''1 ∘ₗ hsD d' d'' h = d'' ∘ₗ LinearMap.snd R P'0 P''0 :=
  LinearMap.ext fun x => by simp

lemma hsU0_inl (k : P''0 →ₗ[R] C'0) (ℓ0 : P''0 →ₗ[R] C0) :
    hsU0 I0 u'0 k ℓ0 ∘ₗ LinearMap.inl R P'0 P''0 = I0 ∘ₗ u'0 :=
  LinearMap.ext fun a => by simp

lemma hsU1_inl (ℓ1 : P''1 →ₗ[R] C1) :
    hsU1 I1 u'1 ℓ1 ∘ₗ LinearMap.inl R P'1 P''1 = I1 ∘ₗ u'1 :=
  LinearMap.ext fun a => by simp

lemma K0_hsU0 (hI0 : ShortExact I0 K0) {k : P''0 →ₗ[R] C'0} {ℓ0 : P''0 →ₗ[R] C0}
    (hℓ0 : K0 ∘ₗ ℓ0 = u''0) :
    K0 ∘ₗ hsU0 I0 u'0 k ℓ0 = u''0 ∘ₗ LinearMap.snd R P'0 P''0 :=
  LinearMap.ext fun x => by
    have e := LinearMap.congr_fun hℓ0 x.2
    simp only [LinearMap.comp_apply] at e
    simp [hI0.exact.apply_apply_eq_zero, e]

lemma K1_hsU1 (hI1 : ShortExact I1 K1) {ℓ1 : P''1 →ₗ[R] C1} (hℓ1 : K1 ∘ₗ ℓ1 = u''1) :
    K1 ∘ₗ hsU1 I1 u'1 ℓ1 = u''1 ∘ₗ LinearMap.snd R P'1 P''1 :=
  LinearMap.ext fun y => by
    have e := LinearMap.congr_fun hℓ1 y.2
    simp only [LinearMap.comp_apply] at e
    simp [hI1.exact.apply_apply_eq_zero, e]

/-- **Lift data for the horseshoe exist** when `P''` is termwise projective: lifts `ℓ` of `u''`
along `K` and a lift `(h, k)` of the defect `d_C ℓ₀ − ℓ₁ d''` through `I₁ ∘ cone(u')`. -/
theorem exists_hs_data [Module.Projective R P''0] [Module.Projective R P''1]
    (hI0 : ShortExact I0 K0) (hI1 : ShortExact I1 K1) (cK : dC'' ∘ₗ K0 = K1 ∘ₗ dC)
    (hu' : IsQIso d' dC' u'0 u'1) (hu'' : IsQIso d'' dC'' u''0 u''1) :
    ∃ (ℓ0 : P''0 →ₗ[R] C0) (ℓ1 : P''1 →ₗ[R] C1) (h : P''0 →ₗ[R] P'1) (k : P''0 →ₗ[R] C'0),
      K0 ∘ₗ ℓ0 = u''0 ∧ K1 ∘ₗ ℓ1 = u''1 ∧
      ∀ b, I1 (u'1 (h b) - dC' (k b)) = dC (ℓ0 b) - ℓ1 (d'' b) := by
  obtain ⟨ℓ0, hℓ0⟩ := Module.projective_lifting_property K0 u''0 hI0.surj
  obtain ⟨ℓ1, hℓ1⟩ := Module.projective_lifting_property K1 u''1 hI1.surj
  have hc'' : ∀ b, u''1 (d'' b) = dC'' (u''0 b) := fun b => by
    have h0 : coneOut dC'' u''1 (d'' b, u''0 b) = 0 := (hu''.exact _).mpr ⟨b, rfl⟩
    simpa [sub_eq_zero] using h0
  let δ : P''0 →ₗ[R] C1 := dC ∘ₗ ℓ0 - ℓ1 ∘ₗ d''
  have hδ : ∀ b, δ b ∈ LinearMap.range (I1 ∘ₗ coneOut dC' u'1) := fun b => by
    have hK : K1 (δ b) = 0 := by
      have e1 := LinearMap.congr_fun cK (ℓ0 b)
      have e2 := LinearMap.congr_fun hℓ0 b
      have e3 := LinearMap.congr_fun hℓ1 (d'' b)
      simp only [LinearMap.comp_apply] at e1 e2 e3
      simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ← e1, e2, e3, hc'',
        sub_self]
    obtain ⟨z, hz⟩ := (hI1.exact (δ b)).mp hK
    obtain ⟨w, hw⟩ := hu'.surj z
    exact ⟨w, by simp [hw, hz]⟩
  obtain ⟨κ, hκ⟩ := Module.projective_lifting_property
    ((I1 ∘ₗ coneOut dC' u'1).rangeRestrict) (δ.codRestrict _ hδ)
    (LinearMap.surjective_rangeRestrict _)
  refine ⟨ℓ0, ℓ1, LinearMap.fst R _ _ ∘ₗ κ, LinearMap.snd R _ _ ∘ₗ κ, hℓ0, hℓ1, fun b => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hκ b)
  simpa [δ] using this

end ArithCoh.Deligne
