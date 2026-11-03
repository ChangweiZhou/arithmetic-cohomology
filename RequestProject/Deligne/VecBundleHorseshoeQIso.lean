import RequestProject.Deligne.VecBundleHorseshoeData

/-!
# The horseshoe on given lift data is a quasi-isomorphism (§9 inputs, F1a)

**`hs_isQIso`**: for a termwise short exact sequence `0 → C' → C → C'' → 0` of two-term
complexes, models `u'`, `u''` of `C'`, `C''`, and **any** lift data `(ℓ₀, ℓ₁, h, k)`
(`K ∘ ℓ = u''`, `I₁(u'¹ h b − d_{C'} k b) = d_C ℓ₀ b − ℓ₁ d'' b`), the horseshoe
`(hsD d' d'' h, hsU0 I0 u'0 k ℓ0, hsU1 I1 u'1 ℓ1)` is a quasi-isomorphism `P' ⊕ P'' → C`.
The proof is `exists_horseshoe`'s, with the data as parameters.

General: any commutative ring, any modules (no projectivity).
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

/-- **The horseshoe on any lift data is a quasi-isomorphism.** -/
theorem hs_isQIso (hI0 : ShortExact I0 K0) (hI1 : ShortExact I1 K1)
    (cI : dC ∘ₗ I0 = I1 ∘ₗ dC') (cK : dC'' ∘ₗ K0 = K1 ∘ₗ dC)
    (hu' : IsQIso d' dC' u'0 u'1) (hu'' : IsQIso d'' dC'' u''0 u''1)
    {ℓ0 : P''0 →ₗ[R] C0} {ℓ1 : P''1 →ₗ[R] C1} {h : P''0 →ₗ[R] P'1} {k : P''0 →ₗ[R] C'0}
    (hℓ0 : K0 ∘ₗ ℓ0 = u''0) (hℓ1 : K1 ∘ₗ ℓ1 = u''1)
    (hκ : ∀ b, I1 (u'1 (h b) - dC' (k b)) = dC (ℓ0 b) - ℓ1 (d'' b)) :
    IsQIso (hsD d' d'' h) dC (hsU0 I0 u'0 k ℓ0) (hsU1 I1 u'1 ℓ1) := by
  have hc' : ∀ a, u'1 (d' a) = dC' (u'0 a) := fun a => by
    have h0 : coneOut dC' u'1 (d' a, u'0 a) = 0 := (hu'.exact _).mpr ⟨a, rfl⟩
    simpa [sub_eq_zero] using h0
  set dH := hsD d' d'' h
  set uH0 := hsU0 I0 u'0 k ℓ0
  set uH1 := hsU1 I1 u'1 ℓ1
  have hdH : ∀ x, dH x = (d' x.1 + h x.2, d'' x.2) := fun _ => rfl
  have huH0 : ∀ x, uH0 x = I0 (u'0 x.1 + k x.2) + ℓ0 x.2 := fun _ => rfl
  have huH1 : ∀ y, uH1 y = I1 (u'1 y.1) + ℓ1 y.2 := fun _ => rfl
  have hcomm : ∀ x, uH1 (dH x) = dC (uH0 x) := fun x => by
    have e1 := LinearMap.congr_fun cI (u'0 x.1 + k x.2)
    simp only [LinearMap.comp_apply] at e1
    have e3 : dC (ℓ0 x.2) = I1 (u'1 (h x.2) - dC' (k x.2)) + ℓ1 (d'' x.2) := by
      rw [hκ]; abel
    rw [hdH, huH1, huH0, map_add dC, e1, e3]
    simp only [map_sub, map_add, hc']
    abel
  have hK0 : ∀ x, K0 (uH0 x) = u''0 x.2 := fun x =>
    LinearMap.congr_fun (K0_hsU0 (u'0 := u'0) (k := k) hI0 hℓ0) x
  have hK1 : ∀ y, K1 (uH1 y) = u''1 y.2 := fun y =>
    LinearMap.congr_fun (K1_hsU1 (u'1 := u'1) hI1 hℓ1) y
  refine ⟨?_, ?_, ?_⟩
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : dH x = 0 := congrArg Prod.fst hx
    have h2 : uH0 x = 0 := congrArg Prod.snd hx
    have hb : x.2 = 0 := by
      have : coneIn d'' u''0 x.2 = 0 := by
        ext
        · exact congrArg Prod.snd h1
        · simp [← hK0, h2]
      exact (injective_iff_map_eq_zero _).mp hu''.inj _ this
    have ha : x.1 = 0 := by
      have : coneIn d' u'0 x.1 = 0 := by
        ext
        · simpa [hdH, hb] using congrArg Prod.fst h1
        · apply hI0.inj
          simpa [huH0, hb] using h2
      exact (injective_iff_map_eq_zero _).mp hu'.inj _ this
    exact Prod.ext ha hb
  · -- exactness in the middle
    intro y
    constructor
    · intro hy
      have hy' : uH1 y.1 = dC y.2 := by simpa [sub_eq_zero] using hy
      have h1 : coneOut dC'' u''1 (y.1.2, K0 y.2) = 0 := by
        have := congrArg K1 hy'
        have e := LinearMap.congr_fun cK y.2
        simp only [LinearMap.comp_apply] at e
        rw [hK1, ← e] at this
        simp [this]
      obtain ⟨b, hb⟩ := (hu''.exact _).mp h1
      have hb1 : d'' b = y.1.2 := congrArg Prod.fst hb
      have hb2 : u''0 b = K0 y.2 := congrArg Prod.snd hb
      obtain ⟨c', hc'⟩ := (hI0.exact (y.2 - uH0 (0, b))).mp (by
        rw [map_sub, hK0, hb2, sub_self])
      have hub : uH0 (0, b) = I0 (k b) + ℓ0 b := by simp [huH0]
      have h2 : coneOut dC' u'1 (y.1.1 - h b, c') = 0 := by
        apply hI1.inj
        have e := LinearMap.congr_fun cI c'
        simp only [LinearMap.comp_apply] at e
        have e' := hcomm (0, b)
        have e'' : uH1 (dH (0, b)) = I1 (u'1 (h b)) + ℓ1 (d'' b) := by simp [hdH, huH1]
        rw [e''] at e'
        have hy'' : uH1 y.1 = I1 (u'1 y.1.1) + ℓ1 y.1.2 := huH1 _
        rw [hy''] at hy'
        simp only [coneOut_apply, map_zero, map_sub]
        rw [← e, hc', map_sub, ← e', ← hy', hb1]
        abel
      obtain ⟨a, ha⟩ := (hu'.exact _).mp h2
      refine ⟨(a, b), ?_⟩
      have ha1 : d' a = y.1.1 - h b := congrArg Prod.fst ha
      have ha2 : u'0 a = c' := congrArg Prod.snd ha
      have hua : uH0 (a, b) = I0 (u'0 a + k b) + ℓ0 b := rfl
      ext
      · simp [hdH, ha1]
      · simp [hdH, hb1]
      · show uH0 (a, b) = y.2
        rw [hua, map_add, ha2, hc', hub]
        abel
    · rintro ⟨x, rfl⟩
      simp [hcomm]
  · -- surjectivity
    intro z
    obtain ⟨⟨yy, c''⟩, hz''⟩ := hu''.surj (K1 z)
    obtain ⟨c, rfl⟩ := hI0.surj c''
    obtain ⟨z', hz'⟩ := (hI1.exact (z - (uH1 (0, yy) - dC c))).mp (by
      have e := LinearMap.congr_fun cK c
      simp only [LinearMap.comp_apply] at e
      rw [map_sub, map_sub, hK1, ← e, ← hz'', coneOut_apply, sub_self])
    obtain ⟨⟨x, c'⟩, hx⟩ := hu'.surj z'
    refine ⟨((x, yy), c + I0 c'), ?_⟩
    have e := LinearMap.congr_fun cI c'
    simp only [LinearMap.comp_apply] at e
    have hux : uH1 (x, yy) = I1 (u'1 x) + ℓ1 yy := rfl
    have hu0 : uH1 (0, yy) = ℓ1 yy := by simp [huH1]
    rw [hu0] at hz'
    have hx' : u'1 x - dC' c' = z' := hx
    rw [← hx', map_sub, eq_sub_iff_add_eq] at hz'
    show uH1 (x, yy) - dC (c + I0 c') = z
    rw [hux, map_add, e, ← hz']
    abel

end ArithCoh.Deligne
