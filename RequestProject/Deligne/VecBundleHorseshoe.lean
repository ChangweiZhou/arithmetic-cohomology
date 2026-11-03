import RequestProject.Deligne.TwoTermModel

/-!
# The horseshoe lemma for perfect models of two-term complexes (§9 inputs, B2)

Let `0 → C' → C → C'' → 0` be a termwise short exact sequence of two-term complexes
(`I₀, Π₀`, `I₁, Π₁`, chain maps), and let `u' : P' → C'`, `u'' : P'' → C''` be quasi-isomorphisms
from two-term complexes, with `P''` termwise projective. **`exists_horseshoe`**: there is a
differential `d_H` on `H = P' ⊕ P''` (termwise) and a quasi-isomorphism `u_H : H → C` such that
`0 → P' → H → P'' → 0` (`inl`, `snd`) is a short exact sequence of complexes lying over
`0 → C' → C → C'' → 0`.

Construction: lift `u''` along `K` to `ℓ₀, ℓ₁`; the defect `d_C ℓ₀ − ℓ₁ d''` lands in `I₁ C'¹`
and lifts through the (surjective) cone map of `u'` to `(h, k)`; then
`d_H(a, b) = (d' a + h b, d'' b)`, `u_H⁰(a, b) = I₀(u'⁰ a + k b) + ℓ₀ b`,
`u_H¹(x, y) = I₁ u'¹ x + ℓ₁ y`. The cone of `u_H` is exact by a diagram chase.

General: any commutative ring, any modules (projectivity of `P''⁰`, `P''¹` only).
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
  [Module.Projective R P''0] [Module.Projective R P''1]
  {dC' : C'0 →ₗ[R] C'1} {dC : C0 →ₗ[R] C1} {dC'' : C''0 →ₗ[R] C''1}
  {I0 : C'0 →ₗ[R] C0} {K0 : C0 →ₗ[R] C''0} {I1 : C'1 →ₗ[R] C1} {K1 : C1 →ₗ[R] C''1}
  {d' : P'0 →ₗ[R] P'1} {u'0 : P'0 →ₗ[R] C'0} {u'1 : P'1 →ₗ[R] C'1}
  {d'' : P''0 →ₗ[R] P''1} {u''0 : P''0 →ₗ[R] C''0} {u''1 : P''1 →ₗ[R] C''1}

/-- **The horseshoe lemma for models.** Given models `P'` of `C'` and `P''` of `C''`, the
termwise sum `P' ⊕ P''` carries a differential and a model of `C` making
`0 → P' → P' ⊕ P'' → P'' → 0` a short exact sequence of models over `0 → C' → C → C'' → 0`. -/
theorem exists_horseshoe (hI0 : ShortExact I0 K0) (hI1 : ShortExact I1 K1)
    (cI : dC ∘ₗ I0 = I1 ∘ₗ dC') (cK : dC'' ∘ₗ K0 = K1 ∘ₗ dC)
    (hu' : IsQIso d' dC' u'0 u'1) (hu'' : IsQIso d'' dC'' u''0 u''1) :
    ∃ (dH : P'0 × P''0 →ₗ[R] P'1 × P''1) (uH0 : P'0 × P''0 →ₗ[R] C0)
      (uH1 : P'1 × P''1 →ₗ[R] C1),
      IsQIso dH dC uH0 uH1 ∧
      dH ∘ₗ LinearMap.inl R P'0 P''0 = LinearMap.inl R P'1 P''1 ∘ₗ d' ∧
      LinearMap.snd R P'1 P''1 ∘ₗ dH = d'' ∘ₗ LinearMap.snd R P'0 P''0 ∧
      uH0 ∘ₗ LinearMap.inl R P'0 P''0 = I0 ∘ₗ u'0 ∧
      K0 ∘ₗ uH0 = u''0 ∘ₗ LinearMap.snd R P'0 P''0 ∧
      uH1 ∘ₗ LinearMap.inl R P'1 P''1 = I1 ∘ₗ u'1 ∧
      K1 ∘ₗ uH1 = u''1 ∘ₗ LinearMap.snd R P'1 P''1 := by
  -- lifts of `u''`
  obtain ⟨ℓ0, hℓ0⟩ := Module.projective_lifting_property K0 u''0 hI0.surj
  obtain ⟨ℓ1, hℓ1⟩ := Module.projective_lifting_property K1 u''1 hI1.surj
  have hc'' : ∀ b, u''1 (d'' b) = dC'' (u''0 b) := fun b => by
    have := hu''.exact (d'' b, u''0 b)
    have h0 : coneOut dC'' u''1 (d'' b, u''0 b) = 0 := this.mpr ⟨b, rfl⟩
    simpa [sub_eq_zero] using h0
  have hc' : ∀ a, u'1 (d' a) = dC' (u'0 a) := fun a => by
    have h0 : coneOut dC' u'1 (d' a, u'0 a) = 0 := (hu'.exact _).mpr ⟨a, rfl⟩
    simpa [sub_eq_zero] using h0
  -- the defect lies in `I₁ C'¹` and lifts through the cone map of `u'`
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
  have hκ' : ∀ b, I1 (u'1 (κ b).1 - dC' (κ b).2) = δ b := fun b => by
    have := congrArg Subtype.val (LinearMap.congr_fun hκ b)
    simpa using this
  let h : P''0 →ₗ[R] P'1 := LinearMap.fst R _ _ ∘ₗ κ
  let k : P''0 →ₗ[R] C'0 := LinearMap.snd R _ _ ∘ₗ κ
  let dH : P'0 × P''0 →ₗ[R] P'1 × P''1 :=
    (d' ∘ₗ LinearMap.fst R _ _ + h ∘ₗ LinearMap.snd R _ _).prod (d'' ∘ₗ LinearMap.snd R _ _)
  let uH0 : P'0 × P''0 →ₗ[R] C0 :=
    I0 ∘ₗ (u'0 ∘ₗ LinearMap.fst R _ _ + k ∘ₗ LinearMap.snd R _ _) + ℓ0 ∘ₗ LinearMap.snd R _ _
  let uH1 : P'1 × P''1 →ₗ[R] C1 :=
    I1 ∘ₗ u'1 ∘ₗ LinearMap.fst R _ _ + ℓ1 ∘ₗ LinearMap.snd R _ _
  have hdH : ∀ x, dH x = (d' x.1 + h x.2, d'' x.2) := fun _ => rfl
  have huH0 : ∀ x, uH0 x = I0 (u'0 x.1 + k x.2) + ℓ0 x.2 := fun _ => rfl
  have huH1 : ∀ y, uH1 y = I1 (u'1 y.1) + ℓ1 y.2 := fun _ => rfl
  -- `u_H` is a chain map
  have hcomm : ∀ x, uH1 (dH x) = dC (uH0 x) := fun x => by
    have e1 := LinearMap.congr_fun cI (u'0 x.1 + k x.2)
    have e2 := hκ' x.2
    simp only [LinearMap.comp_apply] at e1
    simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply] at e2
    have e3 : dC (ℓ0 x.2) = I1 (u'1 (κ x.2).1 - dC' (κ x.2).2) + ℓ1 (d'' x.2) := by
      rw [e2]; abel
    rw [hdH, huH1, huH0, map_add dC, e1, e3]
    simp only [h, k, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_sub,
      map_add, hc']
    abel
  have hK0 : ∀ x, K0 (uH0 x) = u''0 x.2 := fun x => by
    have e := LinearMap.congr_fun hℓ0 x.2
    have e0 := hI0.exact.apply_apply_eq_zero (u'0 x.1 + k x.2)
    simp only [LinearMap.comp_apply] at e
    rw [huH0, map_add, e0, e, zero_add]
  have hK1 : ∀ y, K1 (uH1 y) = u''1 y.2 := fun y => by
    have e := LinearMap.congr_fun hℓ1 y.2
    have e0 := hI1.exact.apply_apply_eq_zero (u'1 y.1)
    simp only [LinearMap.comp_apply] at e
    rw [huH1, map_add, e0, e, zero_add]
  refine ⟨dH, uH0, uH1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact LinearMap.ext fun a => by simp [hdH]
  · exact LinearMap.ext fun x => by simp [hdH]
  · exact LinearMap.ext fun a => by simp [huH0]
  · exact LinearMap.ext fun x => by simp [hK0]
  · exact LinearMap.ext fun a => by simp [huH1]
  · exact LinearMap.ext fun y => by simp [hK1]

end ArithCoh.Deligne
