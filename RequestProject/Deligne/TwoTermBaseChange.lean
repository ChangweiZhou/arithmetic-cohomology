import RequestProject.Deligne.TwoTermModel

/-!
# Base change of the determinant of two-term complexes

Deligne §1.1 (D1). Let `S` be an `R`-algebra. Base change `S ⊗[R] -` of two-term complexes is
compatible with everything in `TwoTermDet.lean`, `TwoTermComp.lean` and `TwoTermModel.lean`.
* `bcAlg j`: the `R`-algebra map `⋀_R M → ⋀_S W` induced by an `R`-linear `j : M → W`. Its
  values on `⋀ f` are computed by `bcAlg_coe_map` through `extBCR`.
* `IsQIso.baseChange`: quasi-isomorphisms of perfect complexes base change (the cone splits).
* `bcDet φ`: the base change `Hom_R(det P¹, det P⁰) → Hom_S(det (S ⊗ P¹), det (S ⊗ P⁰))`,
  characterized by `bcDet φ (extBCR γ) = extBCR (φ γ)`.
* `conePhi_baseChange`, `pushQ_baseChange` and **`detQ_baseChange`**:
  `bcDet (detQ f φ) = detQ (S ⊗ f) (bcDet φ)`.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-! ### Exterior algebras under base change -/

section Alg

variable {M N W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]

/-- The `R`-algebra map `⋀_R M → ⋀_S W` induced by an `R`-linear map `j : M → W`. -/
def bcAlg (j : M →ₗ[R] W) : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra S W :=
  ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι S (M := W)).restrictScalars R ∘ₗ j,
    fun m => ExteriorAlgebra.ι_sq_zero _⟩

lemma bcAlg_ι (j : M →ₗ[R] W) (m : M) :
    bcAlg S j (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι S (j m) := by
  simp [bcAlg]

lemma bcAlg_ιMulti (j : M →ₗ[R] W) (n : ℕ) (v : Fin n → M) :
    bcAlg S j (ExteriorAlgebra.ιMulti R n v) = ExteriorAlgebra.ιMulti S n (j ∘ v) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1
  apply List.ext_get <;> simp [bcAlg_ι]

/-- `bcAlg` on `⋀ f` is `⋀` of the `S`-linear extension, after `extBCR`. -/
lemma bcAlg_coe_map (j : M →ₗ[R] W) (n : ℕ) (f : N →ₗ[R] M) (x : ⋀[R]^n N) :
    bcAlg S j ((map n f x : ⋀[R]^n M) : ExteriorAlgebra R M) =
      ((map n (LinearMap.liftBaseChange S (j ∘ₗ f)) (extBCR S n x) : ⋀[S]^n W) :
        ExteriorAlgebra S W) := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [exteriorPower.map_apply_ιMulti, ιMulti_apply_coe, bcAlg_ιMulti, extBCR_ιMulti,
      exteriorPower.map_apply_ιMulti, ιMulti_apply_coe]
    congr 1
    funext i
    simp
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, Submodule.coe_add, h, h']
  | smul c x _ h =>
    rw [map_smul, Submodule.coe_smul, map_smul, h, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower]

end Alg

/-! ### Base change of cones -/

section Cone

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

/-- `j : P¹ × Q⁰ → (S ⊗ P¹) × (S ⊗ Q⁰)`, `(y, q) ↦ (1 ⊗ y, 1 ⊗ q)`. -/
def bcJ : P1 × Q0 →ₗ[R] (S ⊗[R] P1) × (S ⊗[R] Q0) :=
  LinearMap.prodMap (TensorProduct.mk R S P1 1) (TensorProduct.mk R S Q0 1)

lemma lbc_bcJ_coneIn (d : P0 →ₗ[R] P1) (f0 : P0 →ₗ[R] Q0) :
    LinearMap.liftBaseChange S (bcJ S ∘ₗ coneIn d f0) =
      coneIn (d.baseChange S) (f0.baseChange S) := by
  ext x <;> simp [bcJ]

lemma lbc_bcJ_inl : LinearMap.liftBaseChange S (bcJ S ∘ₗ LinearMap.inl R P1 Q0) =
    LinearMap.inl S (S ⊗[R] P1) (S ⊗[R] Q0) := by
  ext x <;> simp [bcJ]

lemma lbc_bcJ_inr : LinearMap.liftBaseChange S (bcJ S ∘ₗ LinearMap.inr R P1 Q0) =
    LinearMap.inr S (S ⊗[R] P1) (S ⊗[R] Q0) := by
  ext x <;> simp [bcJ]

lemma lbc_bcJ_sec {d' : Q0 →ₗ[R] Q1} {f1 : P1 →ₗ[R] Q1} (σ : Q1 →ₗ[R] P1 × Q0)
    (hσ : coneOut d' f1 ∘ₗ σ = LinearMap.id) :
    coneOut (d'.baseChange S) (f1.baseChange S) ∘ₗ LinearMap.liftBaseChange S (bcJ S ∘ₗ σ) =
      LinearMap.id := by
  ext z
  have := LinearMap.congr_fun hσ z
  simp only [LinearMap.comp_apply, coneOut_apply, LinearMap.id_apply] at this
  simp [bcJ, ← tmul_sub, this]

/-- Transport of a short exact sequence along an isomorphism of the middle term. -/
lemma ShortExact.congr {A B B' C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup C] [Module R C]
    {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π) (e : B ≃ₗ[R] B')
    {i' : A →ₗ[R] B'} {π' : B' →ₗ[R] C} (hi : ∀ a, i' a = e (i a)) (hπ : ∀ b, π' (e b) = π b) :
    ShortExact i' π' where
  inj a b hab := h.inj (e.injective (by rw [← hi, ← hi, hab]))
  exact := by
    intro b'
    obtain ⟨b, rfl⟩ := e.surjective b'
    rw [hπ]
    constructor
    · intro hb
      obtain ⟨a, ha⟩ := (h.exact b).mp hb
      exact ⟨a, by rw [hi, ha]⟩
    · rintro ⟨a, ha⟩
      rw [hi] at ha
      exact (h.exact b).mpr ⟨a, e.injective ha⟩
  surj c := by
    obtain ⟨b, hb⟩ := h.surj c
    exact ⟨e b, by rw [hπ, hb]⟩

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

/-- **Quasi-isomorphisms of perfect complexes base change.** -/
theorem IsQIso.baseChange (hq : IsQIso d d' f0 f1) :
    IsQIso (d.baseChange S) (d'.baseChange S) (f0.baseChange S) (f1.baseChange S) := by
  refine (ShortExact.baseChange S hq).congr (TensorProduct.prodRight R S S P1 Q0) ?_ ?_
  · intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [coneIn]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  · intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [coneOut, tmul_sub]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end Cone

/-! ### Base change of determinants -/

section Det

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

/-- Elements of `⋀_S (S ⊗ M)` are `S`-combinations of `extBCR γ`. -/
lemma extBCR_induction {n : ℕ} {p : ⋀[S]^n (S ⊗[R] M) → Prop} (h1 : ∀ γ, p (extBCR S n γ))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (s : S) x, p x → p (s • x))
    (x : ⋀[S]^n (S ⊗[R] M)) : p x := by
  obtain ⟨t, rfl⟩ := (extBC_bijective (R := R) S n (M := M)).2 x
  induction t using TensorProduct.induction_on with
  | zero => simpa using h1 0
  | tmul s γ => rw [extBC_tmul']; exact hsmul s _ (h1 γ)
  | add t t' ht ht' => rw [map_add]; exact hadd _ _ ht ht'

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {p0 p1 q0 q1 : ℕ}

/-- **Base change of `detCx`**: `Hom_R(det P¹, det P⁰) → Hom_S(det (S ⊗ P¹), det (S ⊗ P⁰))`. -/
def bcDet (φ : detCx (R := R) P0 P1 p0 p1) : detCx (R := S) (S ⊗[R] P0) (S ⊗[R] P1) p0 p1 :=
  (extBCEquiv (R := R) S p0 (M := P0)).toLinearMap ∘ₗ φ.baseChange S ∘ₗ
    (extBCEquiv (R := R) S p1 (M := P1)).symm.toLinearMap

lemma bcDet_extBCR (φ : detCx (R := R) P0 P1 p0 p1) (γ : ⋀[R]^p1 P1) :
    bcDet S φ (extBCR S p1 γ) = extBCR S p0 (φ γ) := by
  have h : extBCR S p1 γ = extBCEquiv (R := R) S p1 (M := P1) ((1 : S) ⊗ₜ γ) :=
    (extBC_one_tmul (R := R) S p1 γ).symm
  rw [bcDet, h, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  exact extBC_one_tmul (R := R) S p0 (φ γ)

lemma bcDet_smul (r : R) (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDet S (r • φ) = algebraMap R S r • bcDet S φ := by
  refine LinearMap.ext fun x => ?_
  refine extBCR_induction S (p := fun x => bcDet S (r • φ) x = (algebraMap R S r • bcDet S φ) x)
    (fun γ => ?_) (fun x y hx hy => ?_) (fun s x hx => ?_) x
  · beta_reduce
    rw [LinearMap.smul_apply, bcDet_extBCR, bcDet_extBCR, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower, algebraMap_smul]
  · beta_reduce at hx hy ⊢
    rw [map_add, map_add, hx, hy]
  · beta_reduce at hx ⊢
    rw [map_smul, map_smul, hx]

/-- `det P¹ ⊗_R det Q⁰ → det (S ⊗ P¹) ⊗_S det (S ⊗ Q⁰)`, `γ ⊗ δ ↦ extBCR γ ⊗ extBCR δ`. -/
def bc2 : det (R := R) P1 p1 ⊗[R] det (R := R) Q0 q0 →ₗ[R]
    det (R := S) (S ⊗[R] P1) p1 ⊗[S] det (R := S) (S ⊗[R] Q0) q0 :=
  TensorProduct.lift ((((TensorProduct.mk S (det (R := S) (S ⊗[R] P1) p1)
    (det (R := S) (S ⊗[R] Q0) q0)).restrictScalars₁₂ R R)).compl₁₂ (extBCR S p1) (extBCR S q0))

@[simp] lemma bc2_tmul (γ : ⋀[R]^p1 P1) (δ : ⋀[R]^q0 Q0) :
    bc2 (P1 := P1) (Q0 := Q0) S (γ ⊗ₜ δ) = extBCR S p1 γ ⊗ₜ extBCR S q0 δ := rfl

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R Q1] [Module.Projective R Q1] in
set_option maxHeartbeats 1000000 in
lemma bcAlg_μsplit (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (w : det (R := R) P1 p1 ⊗[R] det (R := R) Q0 q0) :
    bcAlg S (bcJ S) ((μsplit hP1 hQ0 w : ⋀[R]^(p1 + q0) (P1 × Q0)) :
        ExteriorAlgebra R (P1 × Q0)) =
      ((μsplit (hP1.baseChange S) (hQ0.baseChange S) (bc2 S w) :
        ⋀[S]^(p1 + q0) ((S ⊗[R] P1) × (S ⊗[R] Q0))) :
          ExteriorAlgebra S ((S ⊗[R] P1) × (S ⊗[R] Q0))) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, ZeroMemClass.coe_zero, map_zero, map_zero,
      LinearEquiv.map_zero, ZeroMemClass.coe_zero]
  | tmul γ δ =>
    rw [μsplit_coe, map_mul, bcAlg_coe_map, bcAlg_coe_map, lbc_bcJ_inl, lbc_bcJ_inr, bc2_tmul,
      μsplit_coe]
  | add w w' hw hw' => rw [LinearEquiv.map_add, Submodule.coe_add, map_add, hw, hw', map_add,
      LinearEquiv.map_add, Submodule.coe_add]

variable {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}
  [Nontrivial R] [Nontrivial S]

/-- **Base change of the cone isomorphism.** -/
theorem conePhi_baseChange (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (β : ⋀[R]^q1 Q1) (α : ⋀[R]^p0 P0) :
    bc2 S (conePhi hq hP0 hP1 hQ0 hQ1 (β ⊗ₜ α)) =
      conePhi (hq.baseChange S) (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
        (hQ1.baseChange S) (extBCR S q1 β ⊗ₜ extBCR S p0 α) := by
  apply (μsplit (hP1.baseChange S) (hQ0.baseChange S)).injective
  apply Subtype.ext
  rw [← bcAlg_μsplit S hP1 hQ0, conePhi_spec hq hP0 hP1 hQ0 hQ1 hq.sec hq.sec_spec, map_mul,
    bcAlg_coe_map, bcAlg_coe_map, lbc_bcJ_coneIn,
    conePhi_spec (hq.baseChange S) (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
      (hQ1.baseChange S) _ (lbc_bcJ_sec S hq.sec hq.sec_spec)]

set_option maxHeartbeats 2000000 in
/-- **Base change of `pushQ`.** -/
theorem pushQ_baseChange (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDet S (pushQ hq hP0 hP1 hQ0 hQ1 φ) =
      pushQ (hq.baseChange S) (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
        (hQ1.baseChange S) (bcDet S φ) := by
  symm
  set Φ := conePhi (hq.baseChange S) (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
    (hQ1.baseChange S)
  set ψ := bcDet S (pushQ hq hP0 hP1 hQ0 hQ1 φ)
  set φS := bcDet S φ
  refine pushQ_unique _ _ _ _ _ _ _ fun γ' β' => ?_
  refine extBCR_induction S (p := fun γ' => γ' ⊗ₜ[S] ψ β' = Φ (β' ⊗ₜ[S] φS γ'))
    (fun γ => ?_) (fun x y hx hy => ?_) (fun s x hx => ?_) γ'
  · refine extBCR_induction S (p := fun β' => extBCR S p1 γ ⊗ₜ[S] ψ β' =
        Φ (β' ⊗ₜ[S] φS (extBCR S p1 γ))) (fun β => ?_) (fun x y hx hy => ?_)
        (fun s x hx => ?_) β'
    · beta_reduce
      simp only [ψ, φS, Φ]
      rw [bcDet_extBCR, bcDet_extBCR, ← bc2_tmul, pushQ_spec, conePhi_baseChange]
    · beta_reduce at hx hy ⊢
      rw [map_add, tmul_add, hx, hy, add_tmul, map_add]
    · beta_reduce at hx ⊢
      rw [map_smul, tmul_smul, hx, ← map_smul, smul_tmul']
  · beta_reduce at hx hy ⊢
    rw [add_tmul, hx, hy, map_add, tmul_add, map_add]
  · beta_reduce at hx ⊢
    rw [← smul_tmul', hx, map_smul, tmul_smul, map_smul]

/-- **Base change of the determinant of a quasi-isomorphism** (Deligne §1.1). -/
theorem detQ_baseChange (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDet S (detQ hq hP0 hP1 hQ0 hQ1 φ) =
      detQ (hq.baseChange S) (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
        (hQ1.baseChange S) (bcDet S φ) := by
  rw [detQ_apply, detQ_apply, bcDet_smul, pushQ_baseChange]
  simp

end Det

/-! ### Base change of the model isomorphism -/

section Model

variable {P0 P1 Q0 Q1 C0 C1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}

/-- Lifts base change. -/
theorem IsLift.baseChange {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1) :
    IsLift (d.baseChange S) (d'.baseChange S) (dC.baseChange S) (u0.baseChange S)
      (u1.baseChange S) (v0.baseChange S) (v1.baseChange S) (g0.baseChange S)
      (g1.baseChange S) := by
  obtain ⟨h, h0, h1⟩ := hl.htpy
  refine ⟨?_, h.baseChange S, ?_, ?_⟩
  · rw [← LinearMap.baseChange_comp, hl.comm, LinearMap.baseChange_comp]
  · rw [h0, LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  · rw [h1, LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp]

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {p0 p1 q0 q1 : ℕ} [Nontrivial R] [Nontrivial S]

/-- **Base change of the model isomorphism**, for models that stay quasi-isomorphisms after
base change (universal models). -/
theorem modelIso_baseChange (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (huS : IsQIso (d.baseChange S) (dC.baseChange S) (u0.baseChange S) (u1.baseChange S))
    (hvS : IsQIso (d'.baseChange S) (dC.baseChange S) (v0.baseChange S) (v1.baseChange S))
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDet S (modelIso hu hv hP0 hP1 hQ0 hQ1 φ) =
      modelIso huS hvS (hP0.baseChange S) (hP1.baseChange S) (hQ0.baseChange S)
        (hQ1.baseChange S) (bcDet S φ) := by
  obtain ⟨g0, g1, hl⟩ := IsLift.exists hu hv
  rw [modelIso_eq hu hv hl, detQ_baseChange, modelIso_eq huS hvS (hl.baseChange S)]

end Model

end ArithCoh.Deligne
