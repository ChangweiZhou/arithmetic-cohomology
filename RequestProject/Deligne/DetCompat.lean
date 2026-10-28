import RequestProject.Deligne.DetExact
import RequestProject.Deligne.ExteriorBaseChange

/-!
# Compatibilities of the Knudsen–Mumford multiplicativity isomorphism

Deligne §1.1 (D1), over an arbitrary commutative ring `R`. For the isomorphism
`detMulEquiv : det A ⊗ det C ≃ det B` attached to `0 → A → B → C → 0`
(`RequestProject/Deligne/DetExact.lean`) we prove:
* **naturality** for isomorphisms of short exact sequences (`detMulEquiv_natural`);
* **associativity** for a two-step filtration `A ⊂ B ⊂ D` (`detMul_assoc`): the two ways of
  building `det A ⊗ det C ⊗ det E → det D` agree;
* **base change** along any `R → S` (`ShortExact.baseChange`, `detMulEquiv_baseChange`), via the
  canonical `extBCR : ⋀[R]^n M → ⋀[S]^n (S ⊗ M)`, which is compatible with `⋀ f` and with the
  wedge product.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

lemma map_map {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (n : ℕ) (f : M →ₗ[R] N) (g : N →ₗ[R] P) (x : ⋀[R]^n M) :
    map n g (map n f x) = map n (g ∘ₗ f) x := by
  rw [exteriorPower.map_comp]; rfl

/-! ### Naturality -/

section Natural

variable {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R C] [Module.Projective R C]
  [Module.Finite R A'] [Module.Projective R A'] [Module.Finite R C'] [Module.Projective R C']
  {i : A →ₗ[R] B} {π : B →ₗ[R] C} {i' : A' →ₗ[R] B'} {π' : B' →ₗ[R] C'}

/-- **Naturality** of `detMulEquiv` for an isomorphism of short exact sequences. -/
theorem detMulEquiv_natural {a c : ℕ} (h : ShortExact i π) (h' : ShortExact i' π')
    (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c)
    (hA' : HasRank (R := R) A' a) (hC' : HasRank (R := R) C' c)
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (hi : eB.toLinearMap ∘ₗ i = i' ∘ₗ eA.toLinearMap)
    (hπ : π' ∘ₗ eB.toLinearMap = eC.toLinearMap ∘ₗ π) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    map (a + c) eB.toLinearMap (detMulEquiv h hA hC (α ⊗ₜ γ)) =
      detMulEquiv h' hA' hC' (map a eA.toLinearMap α ⊗ₜ map c eC.toLinearMap γ) := by
  set σ' : C' →ₗ[R] B' := eB.toLinearMap ∘ₗ h.sec ∘ₗ eC.symm.toLinearMap
  have hσ' : π' ∘ₗ σ' = LinearMap.id := by
    ext x
    have e1 : π' (eB (h.sec (eC.symm x))) = eC (π (h.sec (eC.symm x))) :=
      LinearMap.congr_fun hπ _
    have e2 : π (h.sec (eC.symm x)) = eC.symm x := LinearMap.congr_fun h.sec_spec _
    simp only [σ', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [e1, e2, LinearEquiv.apply_symm_apply]
  rw [detMulEquiv_apply_eq h' hA' hC' σ' hσ', detMulEquiv_tmul, detMul_tmul, map_wedge,
    map_map, map_map, map_map, map_map, hi]
  congr 2
  ext x
  simp [σ', Function.comp_def]

end Natural

/-! ### Associativity for a two-step filtration -/

section Assoc

variable {A B C D E F : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R C] [Module.Projective R C]

/-- **Associativity** (Deligne §1.1, compatibility with filtrations). Let `A ⊂ B ⊂ D` with
`C = B/A`, `F = D/A`, `E = D/B = F/C`. Then the two isomorphisms
`det A ⊗ (det C ⊗ det E) → det A ⊗ det F → det D` and
`(det A ⊗ det C) ⊗ det E → det B ⊗ det E → det D` agree (compared in the exterior algebra,
which absorbs the reassociation `a + (c + e) = (a + c) + e`), for any choice of sections. -/
theorem detMul_assoc {a c e : ℕ} (iA : A →ₗ[R] B) (pC : B →ₗ[R] C) (jB : B →ₗ[R] D)
    (pF : D →ₗ[R] F) (iC : C →ₗ[R] F) (pE : F →ₗ[R] E)
    (hAB : ShortExact iA pC) (hAD : Function.Exact (jB ∘ₗ iA) pF)
    (hBD : Function.Exact jB (pE ∘ₗ pF)) (hcomm : pF ∘ₗ jB = iC ∘ₗ pC)
    (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c)
    (σ : C →ₗ[R] B) (hσ : pC ∘ₗ σ = LinearMap.id) (τ : F →ₗ[R] D) (hτ : pF ∘ₗ τ = LinearMap.id)
    (ρ : E →ₗ[R] F) (hρ : pE ∘ₗ ρ = LinearMap.id) (κ : E →ₗ[R] D)
    (hκ : (pE ∘ₗ pF) ∘ₗ κ = LinearMap.id)
    (α : ⋀[R]^a A) (γ : ⋀[R]^c C) (ε : ⋀[R]^e E) :
    ((detMul (jB ∘ₗ iA) a (c + e) τ (α ⊗ₜ detMul iC c e ρ (γ ⊗ₜ ε)) : ⋀[R]^(a + (c + e)) D) :
        ExteriorAlgebra R D) =
      ((detMul jB (a + c) e κ (detMul iA a c σ (α ⊗ₜ γ) ⊗ₜ ε) : ⋀[R]^(a + c + e) D) :
        ExteriorAlgebra R D) := by
  have hB := hAB.hasRank hA hC
  haveI := hAB.finite
  haveI := hAB.projective
  have h1 : ∀ v, ∃ t, (τ ∘ₗ iC) v = (jB ∘ₗ σ) v + (jB ∘ₗ iA) t := by
    intro v
    have e1 : pF (τ (iC v)) = iC v := LinearMap.congr_fun hτ _
    have e2 : pF (jB (σ v)) = iC (pC (σ v)) := LinearMap.congr_fun hcomm _
    have e3 : pC (σ v) = v := LinearMap.congr_fun hσ _
    have : pF ((τ ∘ₗ iC) v - (jB ∘ₗ σ) v) = 0 := by
      simp only [LinearMap.comp_apply, map_sub]
      rw [e1, e2, e3, sub_self]
    obtain ⟨t, ht⟩ := (hAD _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  have h2 : ∀ v, ∃ t, (τ ∘ₗ ρ) v = κ v + jB t := by
    intro v
    have e1 : pF (τ (ρ v)) = ρ v := LinearMap.congr_fun hτ _
    have e2 : pE (ρ v) = v := LinearMap.congr_fun hρ _
    have e3 : pE (pF (κ v)) = v := LinearMap.congr_fun hκ _
    have : (pE ∘ₗ pF) ((τ ∘ₗ ρ) v - κ v) = 0 := by
      simp only [LinearMap.comp_apply, map_sub]
      rw [e1, e2, e3, sub_self]
    obtain ⟨t, ht⟩ := (hBD _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  have s1 := congrArg Subtype.val (wedge_map_indep (jB ∘ₗ iA) hA (jB ∘ₗ σ) (τ ∘ₗ iC) h1 α γ)
  rw [wedge_coe, wedge_coe] at s1
  have s0 : ((map a (jB ∘ₗ iA) α : ⋀[R]^a D) : ExteriorAlgebra R D) *
      ((map c (jB ∘ₗ σ) γ : ⋀[R]^c D) : ExteriorAlgebra R D) =
      ((map (a + c) jB (wedge a c (map a iA α) (map c σ γ)) : ⋀[R]^(a + c) D) :
        ExteriorAlgebra R D) := by
    rw [map_wedge, wedge_coe, map_map, map_map]
  have s2 := congrArg Subtype.val
    (wedge_map_indep jB hB κ (τ ∘ₗ ρ) h2 (wedge a c (map a iA α) (map c σ γ)) ε)
  rw [wedge_coe, wedge_coe] at s2
  rw [detMul_tmul, detMul_tmul, detMul_tmul, detMul_tmul, wedge_coe, wedge_coe, map_wedge,
    wedge_coe, map_map, map_map, ← mul_assoc, s1, s0, s2]

end Assoc

/-! ### Base change -/

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

lemma extBCR_map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (n : ℕ) (f : M →ₗ[R] N) (y : ⋀[R]^n M) :
    extBCR S n (map n f y) = map n (f.baseChange S) (extBCR S n y) := by
  rw [← extBC_one_tmul, ← extBC_one_tmul, ← extBC_naturality, LinearMap.baseChange_tmul]

lemma extBCR_wedge {M : Type*} [AddCommGroup M] [Module R M] (p q : ℕ)
    (x : ⋀[R]^p M) (y : ⋀[R]^q M) :
    extBCR S (p + q) (wedge p q x y) = wedge p q (extBCR S p x) (extBCR S q y) := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R p)) := by
    rw [ιMulti_span]; trivial
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R q)) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [wedge_ιMulti, extBCR_ιMulti, extBCR_ιMulti, extBCR_ιMulti, wedge_ιMulti]
      congr 1
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
    | zero => simp
    | add y y' _ _ h h' => simp only [map_add, h, h']
    | smul c y _ h => simp only [map_smul, h, LinearMap.map_smul_of_tower]
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | smul c x _ h => simp only [map_smul, LinearMap.smul_apply, h, LinearMap.map_smul_of_tower]

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R C] [Module.Projective R C]
  {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- `detMul` commutes with base change. -/
theorem detMul_baseChange (a c : ℕ) (σ : C →ₗ[R] B) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    extBCR S (a + c) (detMul i a c σ (α ⊗ₜ γ)) =
      detMul (i.baseChange S) a c (σ.baseChange S) (extBCR S a α ⊗ₜ extBCR S c γ) := by
  rw [detMul_tmul, detMul_tmul, extBCR_wedge, extBCR_map, extBCR_map]

lemma ShortExact.splitEquiv_inl (h : ShortExact i π) :
    i = h.splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inl R A C :=
  (h.exact.splitSurjectiveEquiv h.inj ⟨h.sec, h.sec_spec⟩).2.1

lemma ShortExact.retraction (h : ShortExact i π) :
    (LinearMap.fst R A C ∘ₗ h.splitEquiv.toLinearMap) ∘ₗ i = LinearMap.id := by
  ext x
  have hx : i x = h.splitEquiv.symm (x, 0) := LinearMap.congr_fun h.splitEquiv_inl x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, hx,
    LinearEquiv.apply_symm_apply, LinearMap.fst_apply]

/-- A short exact sequence with projective cokernel stays short exact after base change. -/
theorem ShortExact.baseChange (h : ShortExact i π) :
    ShortExact (i.baseChange S) (π.baseChange S) where
  inj := by
    have : ((LinearMap.fst R A C ∘ₗ h.splitEquiv.toLinearMap).baseChange S) ∘ₗ i.baseChange S =
        LinearMap.id := by
      rw [← LinearMap.baseChange_comp, h.retraction, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (g := _) (LinearMap.congr_fun this)
  exact := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact S h.exact h.surj
  surj := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective S h.surj

lemma HasRank.baseChange {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] {n : ℕ} (hM : HasRank (R := R) M n) :
    HasRank (R := S) (S ⊗[R] M) n := fun p => by
  rw [rankAtStalk_baseChange, hM]

lemma ShortExact.baseChange_sec_spec (h : ShortExact i π) :
    π.baseChange S ∘ₗ h.sec.baseChange S = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h.sec_spec, LinearMap.baseChange_id]

/-- **Base change of the multiplicativity isomorphism** (Deligne §1.1): under the canonical maps
`⋀[R]^n M → ⋀[S]^n (S ⊗ M)`, `detMulEquiv` over `R` goes to `detMulEquiv` over `S`. -/
theorem detMulEquiv_baseChange {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    extBCR S (a + c) (detMulEquiv h hA hC (α ⊗ₜ γ)) =
      detMulEquiv (h.baseChange S) (hA.baseChange S) (hC.baseChange S)
        (extBCR S a α ⊗ₜ extBCR S c γ) := by
  rw [detMulEquiv_apply_eq (h.baseChange S) _ _ (h.sec.baseChange S) (h.baseChange_sec_spec S)]
  exact detMul_baseChange S a c h.sec α γ

end BaseChange

end ArithCoh.Deligne
