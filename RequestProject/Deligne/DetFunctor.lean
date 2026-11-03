import RequestProject.Deligne.GradedLine
import RequestProject.Deligne.TwoTermComp

/-!
# `det` as a determinant functor with values in graded lines

Deligne §4.3 and §4.12 (D2). Let `R` be a nontrivial commutative ring and let `A` be a finite
projective module of constant rank `a`, in `R`'s universe. Put `[A] = detGr A = (a, ⋀ᵃ A)`, a
graded line. We construct the data of Deligne 4.3 and check the axioms:
* (functor) `detGrMap e : [A] ≅ [A']` for `e : A ≃ A'` (`detGrMap_refl`, `detGrMap_trans`);
* (a) `sigma h : [B] ≅ [A] ⊗ [C]` for `0 → A → B → C → 0`, natural for isomorphisms of exact
  sequences (`sigma_natural`);
* (d) associativity for two-step filtrations (`sigma_assoc`);
* (4.3.1) compatibility with the Koszul commutativity (`sigma_comm`);
* §4.9: `det (-1) = (-1)^a = ε([A])` (`detGrMap_neg`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

open GrLine

/-- **The graded determinant** `[A] = (rk A, ⋀^{rk} A)`. -/
def detGr (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
    {a : ℕ} (hA : HasRank (R := R) A a) : GrLine R :=
  @GrLine.mk R _ (LocallyConstant.const _ (a : ℤ)) (ModuleCat.of R (⋀[R]^a A))
    (invertible_of_hasRank_one (hasRank_det _ hA))

section Map

variable {A A' A'' : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
  [Module.Projective R A] [AddCommGroup A'] [Module R A'] [Module.Finite R A']
  [Module.Projective R A'] [AddCommGroup A''] [Module R A''] [Module.Finite R A'']
  [Module.Projective R A''] {a : ℕ}

/-- `⋀ᵃ e` as a linear equivalence. -/
def extEquiv (a : ℕ) (e : A ≃ₗ[R] A') : ⋀[R]^a A ≃ₗ[R] ⋀[R]^a A' :=
  LinearEquiv.ofLinear (exteriorPower.map a e.toLinearMap) (exteriorPower.map a e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

@[simp] lemma extEquiv_apply (e : A ≃ₗ[R] A') (x : ⋀[R]^a A) :
    extEquiv a e x = exteriorPower.map a e.toLinearMap x := rfl

/-- **Functoriality for isomorphisms**: `[e] : [A] ≅ [A']`. -/
def detGrMap (hA : HasRank (R := R) A a) (hA' : HasRank (R := R) A' a) (e : A ≃ₗ[R] A') :
    detGr A hA ≅ detGr A' hA' :=
  mkIso rfl (extEquiv a e).toModuleIso

lemma detGrMap_apply (hA : HasRank (R := R) A a) (hA' : HasRank (R := R) A' a) (e : A ≃ₗ[R] A')
    (x : ⋀[R]^a A) :
    ((detGrMap hA hA' e).hom : GrLine.Hom _ _).iso.hom.hom x = exteriorPower.map a e.toLinearMap x :=
  rfl

theorem detGrMap_refl (hA : HasRank (R := R) A a) :
    detGrMap hA hA (LinearEquiv.refl R A) = Iso.refl _ := by
  ext1; ext1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change exteriorPower.map a LinearMap.id x = x
  rw [exteriorPower.map_id]; rfl

theorem detGrMap_trans (hA : HasRank (R := R) A a) (hA' : HasRank (R := R) A' a)
    (hA'' : HasRank (R := R) A'' a) (e : A ≃ₗ[R] A') (e' : A' ≃ₗ[R] A'') :
    detGrMap hA hA'' (e.trans e') = detGrMap hA hA' e ≪≫ detGrMap hA' hA'' e' := by
  ext1; ext1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change exteriorPower.map a (e'.toLinearMap ∘ₗ e.toLinearMap) x =
    exteriorPower.map a e'.toLinearMap (exteriorPower.map a e.toLinearMap x)
  rw [map_map]

/-- **§4.9**: `det (-1) = (-1)^a`, which is `ε([A])` (`GrLine.epsilon`). -/
theorem detGrMap_neg (hA : HasRank (R := R) A a) :
    ((detGrMap hA hA (LinearEquiv.neg R)).hom : GrLine.Hom _ _).iso.hom.hom =
      ((-1 : R) ^ a) • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [detGrMap_apply]
  have : (LinearEquiv.neg R : A ≃ₗ[R] A).toLinearMap = -LinearMap.id := rfl
  rw [this, map_neg_pow, exteriorPower.map_id]
  rfl

end Map

/-! ### The additivity datum -/

section Sigma

variable {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]
  {i : A →ₗ[R] B} {π : B →ₗ[R] C} {a b c : ℕ} [Nontrivial R]

lemma ShortExact.rank_eq (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hB : HasRank (R := R) B b) (hC : HasRank (R := R) C c) : b = a + c := by
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
  have h1 := h.hasRank hA hC p
  rw [hB p] at h1
  exact h1

/-- The multiplicativity isomorphism `det A ⊗ det C ≃ det B` in the degree of `B`. -/
def muEquiv (h : ShortExact i π) (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b)
    (hC : HasRank (R := R) C c) : ⋀[R]^a A ⊗[R] ⋀[R]^c C ≃ₗ[R] ⋀[R]^b B :=
  detMulEquiv h hA hC ≪≫ₗ castExt (h.rank_eq hA hB hC).symm

lemma muEquiv_coe (h : ShortExact i π) (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b)
    (hC : HasRank (R := R) C c) (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id)
    (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    ((muEquiv h hA hB hC (α ⊗ₜ γ) : ⋀[R]^b B) : ExteriorAlgebra R B) =
      ((exteriorPower.map a i α : ⋀[R]^a B) : ExteriorAlgebra R B) *
        ((exteriorPower.map c σ γ : ⋀[R]^c B) : ExteriorAlgebra R B) := by
  simp only [muEquiv, LinearEquiv.trans_apply, castExt_coe]
  rw [detMulEquiv_apply_eq h hA hC σ hσ, detMul_tmul, wedge_coe]

/-- **The additivity datum** `{Σ} : [B] ≅ [A] ⊗ [C]` (Deligne 4.3(a)). -/
def sigma (h : ShortExact i π) (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b)
    (hC : HasRank (R := R) C c) : detGr B hB ≅ detGr A hA ⊗ detGr C hC :=
  mkIso (by ext p; simp [detGr, h.rank_eq hA hB hC]) (muEquiv h hA hB hC).symm.toModuleIso

lemma sigma_inv_apply (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hB : HasRank (R := R) B b) (hC : HasRank (R := R) C c) (x : ⋀[R]^a A ⊗[R] ⋀[R]^c C) :
    ((sigma h hA hB hC).inv : GrLine.Hom _ _).iso.hom.hom x = muEquiv h hA hB hC x := rfl

lemma sigma_hom_apply (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hB : HasRank (R := R) B b) (hC : HasRank (R := R) C c) (x : ⋀[R]^b B) :
    ((sigma h hA hB hC).hom : GrLine.Hom _ _).iso.hom.hom x = (muEquiv h hA hB hC).symm x := rfl

lemma GrLine.tensorHom_apply {X X' Y Y' : GrLine R} (f : X ⟶ X') (g : Y ⟶ Y') (x : X.L) (y : Y.L) :
    ((f ⊗ₘ g : X ⊗ Y ⟶ X' ⊗ Y') : GrLine.Hom _ _).iso.hom.hom (x ⊗ₜ y) =
      (f : GrLine.Hom _ _).iso.hom.hom x ⊗ₜ (g : GrLine.Hom _ _).iso.hom.hom y := rfl

end Sigma

/-! ### Naturality -/

section Natural

variable {A B C A' B' C' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R C] [Module.Projective R C] [Module.Finite R A'] [Module.Projective R A']
  [Module.Finite R B'] [Module.Projective R B'] [Module.Finite R C'] [Module.Projective R C']
  {i : A →ₗ[R] B} {π : B →ₗ[R] C} {i' : A' →ₗ[R] B'} {π' : B' →ₗ[R] C'} {a b c : ℕ}
  [Nontrivial R]

/-- **Naturality of `{Σ}`** for isomorphisms of short exact sequences (Deligne 4.3(a)). -/
theorem sigma_natural (h : ShortExact i π) (h' : ShortExact i' π')
    (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b) (hC : HasRank (R := R) C c)
    (hA' : HasRank (R := R) A' a) (hB' : HasRank (R := R) B' b) (hC' : HasRank (R := R) C' c)
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (hi : eB.toLinearMap ∘ₗ i = i' ∘ₗ eA.toLinearMap)
    (hπ : π' ∘ₗ eB.toLinearMap = eC.toLinearMap ∘ₗ π) :
    (detGrMap hB hB' eB).hom ≫ (sigma h' hA' hB' hC').hom =
      (sigma h hA hB hC).hom ≫ ((detGrMap hA hA' eA).hom ⊗ₘ (detGrMap hC hC' eC).hom) := by
  have key : (sigma h hA hB hC).inv ≫ (detGrMap hB hB' eB).hom =
      ((detGrMap hA hA' eA).hom ⊗ₘ (detGrMap hC hC' eC).hom) ≫ (sigma h' hA' hB' hC').inv := by
    ext1
    refine ModuleCat.hom_ext (TensorProduct.ext' fun α γ => ?_)
    change exteriorPower.map b eB.toLinearMap (muEquiv h hA hB hC (α ⊗ₜ γ)) =
      muEquiv h' hA' hB' hC' (exteriorPower.map a eA.toLinearMap α ⊗ₜ
        exteriorPower.map c eC.toLinearMap γ)
    set σ' : C' →ₗ[R] B' := eB.toLinearMap ∘ₗ h.sec ∘ₗ eC.symm.toLinearMap
    have hσ' : π' ∘ₗ σ' = LinearMap.id := by
      ext x
      have e1 : π' (eB (h.sec (eC.symm x))) = eC (π (h.sec (eC.symm x))) :=
        LinearMap.congr_fun hπ _
      have e2 : π (h.sec (eC.symm x)) = eC.symm x := LinearMap.congr_fun h.sec_spec _
      simp only [σ', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [e1, e2, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [coe_map, muEquiv_coe h hA hB hC h.sec h.sec_spec, muEquiv_coe h' hA' hB' hC' σ' hσ',
      map_mul, ← coe_map, ← coe_map, map_map, map_map, map_map, map_map, hi]
    congr 3
    ext x
    simp [σ', Function.comp_def]
  rw [(Iso.inv_comp_eq _).mp key]
  simp

end Natural

/-! ### Associativity -/

section Assoc

variable {A B C D E F : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R C] [Module.Projective R C] [Module.Finite R D] [Module.Projective R D]
  [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
  {a b c d e f : ℕ} [Nontrivial R]

/-- **Associativity** (Deligne 4.3(d)): for `A ⊂ B ⊂ D` with `C = B/A`, `F = D/A`, `E = D/B`,
the two isomorphisms `[D] ≅ [A] ⊗ [C] ⊗ [E]` agree. -/
theorem sigma_assoc (iA : A →ₗ[R] B) (pC : B →ₗ[R] C) (jB : B →ₗ[R] D)
    (pF : D →ₗ[R] F) (iC : C →ₗ[R] F) (pE : F →ₗ[R] E)
    (hAB : ShortExact iA pC) (hAD : ShortExact (jB ∘ₗ iA) pF) (hCF : ShortExact iC pE)
    (hBD : ShortExact jB (pE ∘ₗ pF)) (hcomm : pF ∘ₗ jB = iC ∘ₗ pC)
    (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b) (hC : HasRank (R := R) C c)
    (hD : HasRank (R := R) D d) (hE : HasRank (R := R) E e) (hF : HasRank (R := R) F f) :
    (sigma hAD hA hD hF).hom ≫ (𝟙 _ ⊗ₘ (sigma hCF hC hF hE).hom) =
      (sigma hBD hB hD hE).hom ≫ ((sigma hAB hA hB hC).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
  have key : (𝟙 _ ⊗ₘ (sigma hCF hC hF hE).inv) ≫ (sigma hAD hA hD hF).inv =
      (α_ _ _ _).inv ≫ ((sigma hAB hA hB hC).inv ⊗ₘ 𝟙 _) ≫ (sigma hBD hB hD hE).inv := by
    ext1
    refine ModuleCat.MonoidalCategory.tensor_ext₃ fun α γ ε => ?_
    change muEquiv hAD hA hD hF (α ⊗ₜ muEquiv hCF hC hF hE (γ ⊗ₜ ε)) =
      muEquiv hBD hB hD hE (muEquiv hAB hA hB hC (α ⊗ₜ γ) ⊗ₜ ε)
    set σ := hAB.sec
    set τ := hAD.sec
    set ρ := hCF.sec
    set κ := hBD.sec
    have h1 : ∀ v, ∃ t, (τ ∘ₗ iC) v = (jB ∘ₗ σ) v + (jB ∘ₗ iA) t := by
      intro v
      have e1 : pF (τ (iC v)) = iC v := LinearMap.congr_fun hAD.sec_spec _
      have e2 : pF (jB (σ v)) = iC (pC (σ v)) := LinearMap.congr_fun hcomm _
      have e3 : pC (σ v) = v := LinearMap.congr_fun hAB.sec_spec _
      have : pF ((τ ∘ₗ iC) v - (jB ∘ₗ σ) v) = 0 := by
        simp only [LinearMap.comp_apply, map_sub]
        rw [e1, e2, e3, sub_self]
      obtain ⟨t, ht⟩ := (hAD.exact _).mp this
      exact ⟨t, by rw [ht]; abel⟩
    have h2 : ∀ v, ∃ t, (τ ∘ₗ ρ) v = κ v + jB t := by
      intro v
      have e1 : pF (τ (ρ v)) = ρ v := LinearMap.congr_fun hAD.sec_spec _
      have e2 : pE (ρ v) = v := LinearMap.congr_fun hCF.sec_spec _
      have e3 : pE (pF (κ v)) = v := LinearMap.congr_fun hBD.sec_spec _
      have : (pE ∘ₗ pF) ((τ ∘ₗ ρ) v - κ v) = 0 := by
        simp only [LinearMap.comp_apply, map_sub]
        rw [e1, e2, e3, sub_self]
      obtain ⟨t, ht⟩ := (hBD.exact _).mp this
      exact ⟨t, by rw [ht]; abel⟩
    apply Subtype.ext
    rw [muEquiv_coe hAD hA hD hF τ hAD.sec_spec, coe_map f τ, muEquiv_coe hCF hC hF hE ρ hCF.sec_spec,
      map_mul, ← coe_map, ← coe_map, map_map, map_map,
      muEquiv_coe hBD hB hD hE κ hBD.sec_spec, coe_map b jB,
      muEquiv_coe hAB hA hB hC σ hAB.sec_spec, map_mul, ← coe_map, ← coe_map, map_map, map_map,
      ← mul_assoc]
    have s1 := congrArg Subtype.val (wedge_map_indep (jB ∘ₗ iA) hA (jB ∘ₗ σ) (τ ∘ₗ iC) h1 α γ)
    rw [wedge_coe, wedge_coe] at s1
    rw [s1]
    have s0 : ((exteriorPower.map a (jB ∘ₗ iA) α : ⋀[R]^a D) : ExteriorAlgebra R D) *
        ((exteriorPower.map c (jB ∘ₗ σ) γ : ⋀[R]^c D) : ExteriorAlgebra R D) =
        ((exteriorPower.map b jB (muEquiv hAB hA hB hC (α ⊗ₜ γ)) : ⋀[R]^b D) :
          ExteriorAlgebra R D) := by
      rw [coe_map b jB, muEquiv_coe hAB hA hB hC σ hAB.sec_spec, map_mul, ← coe_map, ← coe_map,
        map_map, map_map]
    have s2 := congrArg Subtype.val
      (wedge_map_indep jB hB κ (τ ∘ₗ ρ) h2 (muEquiv hAB hA hB hC (α ⊗ₜ γ)) ε)
    rw [wedge_coe, wedge_coe] at s2
    rw [s0, s2]
  let P := sigma hAD hA hD hF ≪≫ tensorIso (Iso.refl _) (sigma hCF hC hF hE)
  let Q := sigma hBD hB hD hE ≪≫ tensorIso (sigma hAB hA hB hC) (Iso.refl _) ≪≫ α_ _ _ _
  have hPQ : P.inv = Q.inv := by
    simp only [P, Q, Iso.trans_inv, tensorIso_inv, Iso.refl_inv, Category.assoc]
    exact key
  have := (Iso.inv_eq_inv P Q).mp hPQ
  simpa [P, Q] using this

end Assoc

/-! ### Compatibility with the Koszul commutativity (4.3.1) -/

section Comm

variable {A' A'' : Type u} [AddCommGroup A'] [Module R A'] [AddCommGroup A''] [Module R A'']
  [Module.Finite R A'] [Module.Projective R A'] [Module.Finite R A''] [Module.Projective R A'']
  {a c b : ℕ} [Nontrivial R]

lemma splitSE' : ShortExact (LinearMap.inr R A' A'') (LinearMap.fst R A' A'') :=
  ⟨LinearMap.inr_injective, Function.Exact.inr_fst, LinearMap.fst_surjective⟩

lemma koz_natCast (a c : ℕ) :
    ((GrLine.koz (LocallyConstant.const (PrimeSpectrum R) (a : ℤ))
      (LocallyConstant.const (PrimeSpectrum R) (c : ℤ)) : Rˣ) : R) = (-1 : R) ^ (a * c) := by
  have : LocallyConstant.const (PrimeSpectrum R) (a : ℤ) * LocallyConstant.const _ (c : ℤ) =
      LocallyConstant.const _ ((a * c : ℕ) : ℤ) := by ext; simp
  rw [GrLine.koz, this, sgn_const, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

/-- **(4.3.1)**: for `A' × A''`, the two additivity isomorphisms differ by the Koszul symmetry. -/
theorem sigma_comm (hA' : HasRank (R := R) A' a) (hA'' : HasRank (R := R) A'' c)
    (hB : HasRank (R := R) (A' × A'') b) :
    (sigma splitSE hA' hB hA'').hom ≫ (β_ (detGr A' hA') (detGr A'' hA'')).hom =
      (sigma splitSE' hA'' hB hA').hom := by
  have key : (β_ (detGr A' hA') (detGr A'' hA'')).hom ≫ (sigma splitSE' hA'' hB hA').inv =
      (sigma splitSE hA' hB hA'').inv := by
    ext1
    refine ModuleCat.hom_ext (TensorProduct.ext' fun α γ => ?_)
    change muEquiv splitSE' hA'' hB hA' (((GrLine.koz (LocallyConstant.const _ (a : ℤ))
      (LocallyConstant.const _ (c : ℤ)) : Rˣ) : R) • (γ ⊗ₜ α)) =
      muEquiv splitSE hA' hB hA'' (α ⊗ₜ γ)
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul,
      muEquiv_coe splitSE' hA'' hB hA' (LinearMap.inl R A' A'') (LinearMap.fst_comp_inl R A' A''),
      muEquiv_coe splitSE hA' hB hA'' (LinearMap.inr R A' A'') (LinearMap.snd_comp_inr R A' A''),
      mul_comm_graded (exteriorPower.map a (LinearMap.inl R A' A'') α), koz_natCast]
  rw [(Iso.comp_inv_eq _).mp key]
  simp

end Comm

/-! ### Compatibility with zero objects (4.3(c)) -/

section Zero

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B]
  {a : ℕ} [Nontrivial R]

lemma hasRank_punit : HasRank (R := R) PUnit.{u + 1} 0 := fun p => by
  rw [rankAtStalk_eq_zero_of_subsingleton]; rfl

/-- **(4.3(b))** `[0] ≅ 𝟙`. -/
def zeroGr : detGr PUnit.{u + 1} (hasRank_punit (R := R)) ≅ 𝟙_ (GrLine R) :=
  mkIso rfl (exteriorPower.zeroEquiv R PUnit.{u + 1}).toModuleIso

lemma coe_zeroEquiv_symm {M : Type u} [AddCommGroup M] [Module R M] :
    (((exteriorPower.zeroEquiv R M).symm 1 : ⋀[R]^0 M) : ExteriorAlgebra R M) = 1 := by
  rw [exteriorPower.zeroEquiv_symm_apply, one_smul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]

lemma map_zeroEquiv_symm {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) :
    ((exteriorPower.map 0 f ((exteriorPower.zeroEquiv R M).symm 1) : ⋀[R]^0 N) :
      ExteriorAlgebra R N) = 1 := by
  rw [coe_map, coe_zeroEquiv_symm, map_one]

lemma shortExact_right (φ : A ≃ₗ[R] B) :
    ShortExact φ.toLinearMap (0 : B →ₗ[R] PUnit.{u + 1}) :=
  ⟨φ.injective, fun y => ⟨fun _ => ⟨φ.symm y, by simp⟩, fun _ => rfl⟩,
    fun z => ⟨0, Subsingleton.elim _ _⟩⟩

lemma shortExact_left (φ : A ≃ₗ[R] B) :
    ShortExact (0 : PUnit.{u + 1} →ₗ[R] A) φ.toLinearMap :=
  ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨fun hy => ⟨0, by
      have : y = 0 := φ.injective (by simpa using hy)
      simp [this]⟩, fun ⟨x, hx⟩ => by rw [← hx]; simp⟩, φ.surjective⟩

/-- **(4.3(c))**, right version: `[A] → [B] ⊗ [0]`-composite of `0 → A →φ B → 0` is `[φ⁻¹]`. -/
theorem sigma_right (φ : A ≃ₗ[R] B) (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B a) :
    (sigma (shortExact_right φ) hA hB hasRank_punit).hom ≫ (𝟙 _ ⊗ₘ zeroGr.hom) ≫ (ρ_ _).hom =
      (detGrMap hB hA φ.symm).hom := by
  let P := sigma (shortExact_right φ) hA hB hasRank_punit ≪≫ tensorIso (Iso.refl _) zeroGr ≪≫
    ρ_ _
  have hP : P.inv = (detGrMap hB hA φ.symm).inv := by
    ext1
    refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
    change muEquiv (shortExact_right φ) hA hB hasRank_punit
      (α ⊗ₜ (exteriorPower.zeroEquiv R PUnit.{u + 1}).symm 1) = exteriorPower.map a φ.toLinearMap α
    apply Subtype.ext
    rw [muEquiv_coe (shortExact_right φ) hA hB hasRank_punit 0 (Subsingleton.elim _ _),
      map_zeroEquiv_symm, mul_one]
  have := (Iso.inv_eq_inv P (detGrMap hB hA φ.symm)).mp hP
  simpa [P] using this

/-- **(4.3(c))**, left version: the composite of `0 → 0 → A →φ B → 0` is `[φ]`. -/
theorem sigma_left (φ : A ≃ₗ[R] B) (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B a) :
    (sigma (shortExact_left φ) hasRank_punit hA hB).hom ≫ (zeroGr.hom ⊗ₘ 𝟙 _) ≫ (λ_ _).hom =
      (detGrMap hA hB φ).hom := by
  let P := sigma (shortExact_left φ) hasRank_punit hA hB ≪≫ tensorIso zeroGr (Iso.refl _) ≪≫
    λ_ _
  have hP : P.inv = (detGrMap hA hB φ).inv := by
    ext1
    refine ModuleCat.hom_ext (LinearMap.ext fun β => ?_)
    change muEquiv (shortExact_left φ) hasRank_punit hA hB
      ((exteriorPower.zeroEquiv R PUnit.{u + 1}).symm 1 ⊗ₜ β) =
        exteriorPower.map a φ.symm.toLinearMap β
    apply Subtype.ext
    rw [muEquiv_coe (shortExact_left φ) hasRank_punit hA hB φ.symm.toLinearMap
      (by ext; simp), map_zeroEquiv_symm, one_mul]
  have := (Iso.inv_eq_inv P (detGrMap hA hB φ)).mp hP
  simpa [P] using this

end Zero

end ArithCoh.Deligne
