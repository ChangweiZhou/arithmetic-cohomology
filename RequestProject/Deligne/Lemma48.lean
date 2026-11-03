import RequestProject.Deligne.DetFunctor

/-!
# Deligne's Lemma 4.8 for `det`

Deligne §4.7–4.8 (D2). Consider a commutative `3 × 3` diagram of finite projective modules whose
rows and columns are short exact:

```
X₁¹ → X₁ → X₁²
 ↓     ↓     ↓
X¹  →  X  →  X²
 ↓     ↓     ↓
X₂¹ → X₂ → X₂²
```

The two isomorphisms `[X] ≅ ([X₁¹] ⊗ [X₂¹]) ⊗ ([X₁²] ⊗ [X₂²])` (through `X¹ ⊂ X`) and
`[X] ≅ ([X₁¹] ⊗ [X₁²]) ⊗ ([X₂¹] ⊗ [X₂²])` (through `X₁ ⊂ X`) differ by the interchange
`tensorμ`, which involves the Koszul symmetry of `[X₂¹]` and `[X₁²]` (**`lemma_4_8`**).

**Proof.** The sections are arbitrary, so we choose them adapted to the diagram. One lift
`L : X₂² → X` serves both sides, and the sections of `X → X₂` and `X → X²` are assembled from
`L` and the row and column sections (`retr`). Then the four wedge factors on the two sides agree
up to swapping the middle two, which gives the Koszul sign.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

open GrLine

lemma GrLine.tensorμ_apply (X₁ X₂ Y₁ Y₂ : GrLine R) (x₁ : X₁.L) (x₂ : X₂.L) (y₁ : Y₁.L)
    (y₂ : Y₂.L) :
    ((tensorμ X₁ X₂ Y₁ Y₂ : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ _) : GrLine.Hom _ _).iso.hom.hom
        ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)) =
      ((koz X₂.deg Y₁.deg : Rˣ) : R) • ((x₁ ⊗ₜ y₁) ⊗ₜ (x₂ ⊗ₜ y₂)) := by
  have e : ((tensorμ X₁ X₂ Y₁ Y₂ : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ _) : GrLine.Hom _ _).iso.hom.hom
        ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)) =
      (α_ X₁.L Y₁.L (X₂.L ⊗ Y₂.L)).inv.hom (x₁ ⊗ₜ (α_ Y₁.L X₂.L Y₂.L).hom.hom
        ((((koz X₂.deg Y₁.deg : Rˣ) : R) • (y₁ ⊗ₜ x₂)) ⊗ₜ y₂)) := rfl
  rw [e, ← smul_tmul', hom_smul_apply, tmul_smul, hom_smul_apply]
  rfl

/-- The retraction `x ↦ y` with `i y = x − σ (π x)` of a split short exact sequence. -/
def retr {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π)
    (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) : B →ₗ[R] A :=
  (LinearEquiv.ofInjective i h.inj).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range i) (LinearMap.id - σ ∘ₗ π) (fun x => by
      rw [LinearMap.mem_range, ← Set.mem_range, ← (h.exact _)]
      have := LinearMap.congr_fun hσ (π x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp [this])

lemma retr_spec {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π)
    (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (x : B) :
    i (retr h σ hσ x) = x - σ (π x) := by
  have := LinearEquiv.ofInjective_apply i (h := h.inj) (retr h σ hσ x)
  simp only [retr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  rw [retr, LinearMap.comp_apply, LinearEquiv.coe_coe, ← this]
  simp

section Lemma48

variable {X11 X12 X21 X22 X1 X2 Xu1 Xu2 X : Type u}
  [AddCommGroup X11] [Module R X11] [AddCommGroup X12] [Module R X12]
  [AddCommGroup X21] [Module R X21] [AddCommGroup X22] [Module R X22]
  [AddCommGroup X1] [Module R X1] [AddCommGroup X2] [Module R X2]
  [AddCommGroup Xu1] [Module R Xu1] [AddCommGroup Xu2] [Module R Xu2]
  [AddCommGroup X] [Module R X]
  [Module.Finite R X11] [Module.Projective R X11] [Module.Finite R X12] [Module.Projective R X12]
  [Module.Finite R X21] [Module.Projective R X21] [Module.Finite R X22] [Module.Projective R X22]
  [Module.Finite R X1] [Module.Projective R X1] [Module.Finite R X2] [Module.Projective R X2]
  [Module.Finite R Xu1] [Module.Projective R Xu1] [Module.Finite R Xu2] [Module.Projective R Xu2]
  [Module.Finite R X] [Module.Projective R X]
  {u11 : X11 →ₗ[R] X1} {v1 : X1 →ₗ[R] X12} {u21 : X21 →ₗ[R] X2} {v2 : X2 →ₗ[R] X22}
  {s11 : X11 →ₗ[R] Xu1} {t1 : Xu1 →ₗ[R] X21} {s12 : X12 →ₗ[R] Xu2} {t2 : Xu2 →ₗ[R] X22}
  {iF : X1 →ₗ[R] X} {pF : X →ₗ[R] X2} {iG : Xu1 →ₗ[R] X} {pG : X →ₗ[R] Xu2}
  {x11 x12 x21 x22 x1 x2 xu1 xu2 x : ℕ} [Nontrivial R]

set_option maxHeartbeats 1000000 in
/-- **Deligne's Lemma 4.8** for `det`: the two isomorphisms from `[X]` to the sum of the
`[X_i^j]` given by a `3 × 3` diagram agree, up to the interchange `tensorμ`. -/
theorem lemma_4_8 (hr1 : ShortExact u11 v1) (hr2 : ShortExact u21 v2)
    (hc1 : ShortExact s11 t1) (hc2 : ShortExact s12 t2)
    (hF : ShortExact iF pF) (hG : ShortExact iG pG)
    (c1 : iF ∘ₗ u11 = iG ∘ₗ s11) (c2 : pF ∘ₗ iG = u21 ∘ₗ t1)
    (c3 : pG ∘ₗ iF = s12 ∘ₗ v1) (c4 : v2 ∘ₗ pF = t2 ∘ₗ pG)
    (h11 : HasRank (R := R) X11 x11) (h12 : HasRank (R := R) X12 x12)
    (h21 : HasRank (R := R) X21 x21) (h22 : HasRank (R := R) X22 x22)
    (h1 : HasRank (R := R) X1 x1) (h2 : HasRank (R := R) X2 x2)
    (hu1 : HasRank (R := R) Xu1 xu1) (hu2 : HasRank (R := R) Xu2 xu2)
    (hX : HasRank (R := R) X x) :
    ((sigma hG hu1 hX hu2).hom ≫ ((sigma hc1 h11 hu1 h21).hom ⊗ₘ (sigma hc2 h12 hu2 h22).hom)) ≫
        tensorμ _ _ _ _ =
      (sigma hF h1 hX h2).hom ≫ ((sigma hr1 h11 h1 h12).hom ⊗ₘ (sigma hr2 h21 h2 h22).hom) := by
  -- a common lift `L : X₂² → X`
  let FP := LinearMap.ker (v2 ∘ₗ LinearMap.fst R X2 Xu2 - t2 ∘ₗ LinearMap.snd R X2 Xu2)
  let Φ : X →ₗ[R] FP := LinearMap.codRestrict FP (pF.prod pG) (fun y => by
    have := LinearMap.congr_fun c4 y
    simp only [LinearMap.comp_apply] at this
    show _ ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    simp [this])
  let Ψ : X22 →ₗ[R] FP := LinearMap.codRestrict FP (hr2.sec.prod hc2.sec) (fun w => by
    have e1 := LinearMap.congr_fun hr2.sec_spec w
    have e2 := LinearMap.congr_fun hc2.sec_spec w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2
    show _ ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    simp [e1, e2])
  have hΦ : Function.Surjective Φ := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have hpq' : v2 p = t2 q := by
      have := (LinearMap.mem_ker).mp hpq
      simpa [sub_eq_zero] using this
    obtain ⟨x0, hx0⟩ := hG.surj q
    have hk : v2 (pF x0 - p) = 0 := by
      have := LinearMap.congr_fun c4 x0
      simp only [LinearMap.comp_apply] at this
      rw [map_sub, this, hx0, hpq', sub_self]
    obtain ⟨y, hy⟩ := (hr2.exact _).mp hk
    obtain ⟨z, hz⟩ := hc1.surj y
    refine ⟨x0 - iG z, Subtype.ext ?_⟩
    have e1 := LinearMap.congr_fun c2 z
    simp only [LinearMap.comp_apply] at e1
    have e2 : pG (iG z) = 0 := hG.exact.apply_apply_eq_zero z
    simp only [Φ, LinearMap.codRestrict_apply, LinearMap.prod_apply, Pi.prod, map_sub, e1, hz, hy,
      e2, hx0, sub_zero]
    ext
    · show pF x0 - pF (iG z) = p
      rw [e1, hz, hy]; abel
    · show pG x0 - pG (iG z) = q
      rw [e2, hx0, sub_zero]
  obtain ⟨L, hL⟩ := Module.projective_lifting_property Φ Ψ hΦ
  have hLF : ∀ w, pF (L w) = hr2.sec w := fun w => congrArg (fun z : FP => z.1.1)
    (LinearMap.congr_fun hL w)
  have hLG : ∀ w, pG (L w) = hc2.sec w := fun w => congrArg (fun z : FP => z.1.2)
    (LinearMap.congr_fun hL w)
  -- adapted sections of `pF` and `pG`
  let σF : X2 →ₗ[R] X := iG ∘ₗ hc1.sec ∘ₗ retr hr2 hr2.sec hr2.sec_spec + L ∘ₗ v2
  let σG : Xu2 →ₗ[R] X := iF ∘ₗ hr1.sec ∘ₗ retr hc2 hc2.sec hc2.sec_spec + L ∘ₗ t2
  have hσF : pF ∘ₗ σF = LinearMap.id := by
    ext y
    have e1 := LinearMap.congr_fun c2 (hc1.sec (retr hr2 hr2.sec hr2.sec_spec y))
    have e2 := LinearMap.congr_fun hc1.sec_spec (retr hr2 hr2.sec hr2.sec_spec y)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2
    simp only [σF, LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply, e1,
      e2, hLF, retr_spec, sub_add_cancel]
  have hσG : pG ∘ₗ σG = LinearMap.id := by
    ext y
    have e1 := LinearMap.congr_fun c3 (hr1.sec (retr hc2 hc2.sec hc2.sec_spec y))
    have e2 := LinearMap.congr_fun hr1.sec_spec (retr hc2 hc2.sec hc2.sec_spec y)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2
    simp only [σG, LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply, e1,
      e2, hLG, retr_spec, sub_add_cancel]
  have retr_i : ∀ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π)
      (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (v : A), retr h σ hσ (i v) = v := by
    intro A B C _ _ _ _ _ _ i π h σ hσ v
    apply h.inj
    rw [retr_spec, h.exact.apply_apply_eq_zero, map_zero, sub_zero]
  have retr_σ : ∀ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π)
      (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (w : C), retr h σ hσ (σ w) = 0 := by
    intro A B C _ _ _ _ _ _ i π h σ hσ w
    apply h.inj
    have := LinearMap.congr_fun hσ w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [retr_spec, this, sub_self, map_zero]
  have f2 : σF ∘ₗ u21 = iG ∘ₗ hc1.sec := by
    ext v
    simp [σF, retr_i, hr2.exact.apply_apply_eq_zero]
  have f4 : σF ∘ₗ hr2.sec = L := by
    ext w
    have := LinearMap.congr_fun hr2.sec_spec w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [σF, retr_σ, this]
  have f3 : σG ∘ₗ s12 = iF ∘ₗ hr1.sec := by
    ext v
    simp [σG, retr_i, hc2.exact.apply_apply_eq_zero]
  have f4' : σG ∘ₗ hc2.sec = L := by
    ext w
    have := LinearMap.congr_fun hc2.sec_spec w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [σG, retr_σ, this]
  -- the key identity, at the level of the multiplicativity maps
  have core : ∀ a11 a21 a12 a22,
      muEquiv hF h1 hX h2 (((koz (LocallyConstant.const (PrimeSpectrum R) (x21 : ℤ)) (LocallyConstant.const (PrimeSpectrum R) (x12 : ℤ)) : Rˣ) : R) •
        (muEquiv hr1 h11 h1 h12 (a11 ⊗ₜ a12) ⊗ₜ muEquiv hr2 h21 h2 h22 (a21 ⊗ₜ a22))) =
      muEquiv hG hu1 hX hu2 (muEquiv hc1 h11 hu1 h21 (a11 ⊗ₜ a21) ⊗ₜ
        muEquiv hc2 h12 hu2 h22 (a12 ⊗ₜ a22)) := by
    intro a11 a21 a12 a22
    rw [map_smul]
    apply Subtype.ext
    have alg : ∀ (P T : ExteriorAlgebra R X) (Q : ⋀[R]^x12 X) (S : ⋀[R]^x21 X),
        ((koz (LocallyConstant.const (PrimeSpectrum R) (x21 : ℤ)) (LocallyConstant.const (PrimeSpectrum R) (x12 : ℤ)) : Rˣ) : R) • ((P * (Q : ExteriorAlgebra R X)) * (S * T)) =
          (P * S) * (Q * T) := by
      intro P T Q S
      rw [mul_assoc, ← mul_assoc (Q : ExteriorAlgebra R X), mul_comm_graded Q S, smul_mul_assoc,
        mul_smul_comm, smul_smul, koz_natCast, mul_comm x21 x12, neg_one_pow_mul_self, one_smul]
      simp only [mul_assoc]
    rw [Submodule.coe_smul, muEquiv_coe hF h1 hX h2 σF hσF, muEquiv_coe hG hu1 hX hu2 σG hσG,
      coe_map x1 iF, coe_map x2 σF, coe_map xu1 iG, coe_map xu2 σG,
      muEquiv_coe hr1 h11 h1 h12 hr1.sec hr1.sec_spec, muEquiv_coe hr2 h21 h2 h22 hr2.sec hr2.sec_spec,
      muEquiv_coe hc1 h11 hu1 h21 hc1.sec hc1.sec_spec, muEquiv_coe hc2 h12 hu2 h22 hc2.sec hc2.sec_spec,
      map_mul, map_mul, map_mul, map_mul,
      ← coe_map_comp, ← coe_map_comp, ← coe_map_comp, ← coe_map_comp,
      ← coe_map_comp, ← coe_map_comp, ← coe_map_comp, ← coe_map_comp,
      c1, ← f3, f2, f4, f4']
    exact alg _ _ _ _
  let PF := sigma hF h1 hX h2 ≪≫ tensorIso (sigma hr1 h11 h1 h12) (sigma hr2 h21 h2 h22)
  let PG := sigma hG hu1 hX hu2 ≪≫ tensorIso (sigma hc1 h11 hu1 h21) (sigma hc2 h12 hu2 h22)
  have key : tensorμ _ _ _ _ ≫ PF.inv = PG.inv := by
    ext1
    refine ModuleCat.hom_ext (TensorProduct.ext_fourfold' fun a11 a21 a12 a22 => ?_)
    have e1 := GrLine.tensorμ_apply (detGr X11 h11) (detGr X21 h21) (detGr X12 h12)
      (detGr X22 h22) a11 a21 a12 a22
    have e2 : ((tensorIso (sigma hr1 h11 h1 h12) (sigma hr2 h21 h2 h22)).inv :
        GrLine.Hom _ _).iso.hom.hom ((a11 ⊗ₜ a12) ⊗ₜ (a21 ⊗ₜ a22)) =
        muEquiv hr1 h11 h1 h12 (a11 ⊗ₜ a12) ⊗ₜ muEquiv hr2 h21 h2 h22 (a21 ⊗ₜ a22) := rfl
    simp only [PF, PG, Iso.trans_inv, comp_iso, Iso.trans_hom, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    erw [e1, hom_smul_apply, e2]
    exact core a11 a21 a12 a22
  have main : PG.hom ≫ tensorμ _ _ _ _ = PF.hom := by
    calc PG.hom ≫ tensorμ _ _ _ _ = PG.hom ≫ (tensorμ _ _ _ _ ≫ PF.inv) ≫ PF.hom := by simp
      _ = PG.hom ≫ PG.inv ≫ PF.hom := by rw [key]
      _ = PF.hom := by simp
  simpa [PF, PG] using main

end Lemma48

end ArithCoh.Deligne
