import RequestProject.Deligne.DetCompat
import RequestProject.Deligne.LineInvertible

/-!
# Determinants of two-term perfect complexes and of quasi-isomorphisms

Deligne §1.1 (D1), over an arbitrary commutative ring `R`. A two-term complex
`d : P⁰ → P¹` of finite projective modules of constant ranks `p₀, p₁` has determinant
`detCx = Hom(det P¹, det P⁰) ≅ det P⁰ ⊗ (det P¹)⁻¹` (cohomological indexing).

For a quasi-isomorphism `f : (P⁰ → P¹) → (Q⁰ → Q¹)`, the mapping cone
`0 → P⁰ → P¹ × Q⁰ → Q¹ → 0` is exact (`IsQIso`). Its multiplicativity isomorphism, together with
the split sequence `0 → P¹ → P¹ × Q⁰ → Q⁰ → 0`, gives `conePhi : det Q¹ ⊗ det P⁰ ≃ det P¹ ⊗ det Q⁰`,
characterized in the exterior algebra of `P¹ × Q⁰` by
`(⋀inl)γ ∧ (⋀inr)δ = (⋀σ)β ∧ (⋀coneIn)α` (`conePhi_spec`, for any section `σ`). Cancelling the
invertible lines gives **`pushQ f : detCx P ≃ detCx Q`**, characterized by
`γ ⊗ (pushQ φ) β = conePhi (β ⊗ φ γ)` (`pushQ_spec`, `pushQ_unique`).

Proved here:
* `pushQ_id`: the identity quasi-isomorphism induces the identity;
* `pushQ_homotopy`: homotopic quasi-isomorphisms induce the same isomorphism;
* `pushQ_iso`: for an isomorphism of complexes, `pushQ φ = ⋀f₀ ∘ φ ∘ (⋀f₁)⁻¹`.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### Exterior algebra facts -/

section Ext

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Graded commutativity** of `ιMulti`. -/
lemma ιMulti_mul_ιMulti_comm (p q : ℕ) (u : Fin p → M) (v : Fin q → M) :
    ExteriorAlgebra.ιMulti R p u * ExteriorAlgebra.ιMulti R q v =
      (-1 : R) ^ (p * q) • (ExteriorAlgebra.ιMulti R q v * ExteriorAlgebra.ιMulti R p u) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
      ι_mul_ιMulti, smul_mul_assoc, mul_assoc, smul_smul, ← pow_add]
    congr 2
    ring

/-- **Graded commutativity** in `⋀^p × ⋀^q`. -/
lemma mul_comm_graded {p q : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^q M) :
    (x : ExteriorAlgebra R M) * y = (-1 : R) ^ (p * q) • ((y : ExteriorAlgebra R M) * x) := by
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
      simp only [ιMulti_apply_coe]
      exact ιMulti_mul_ιMulti_comm p q u v
    | zero => simp
    | add y y' _ _ h h' => simp only [Submodule.coe_add, mul_add, add_mul, h, h', smul_add]
    | smul c y _ h =>
      simp only [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, h]
      rw [smul_comm]
  | zero => simp
  | add x x' _ _ h h' => simp only [Submodule.coe_add, mul_add, add_mul, h, h', smul_add]
  | smul c x _ h =>
    simp only [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, h]
    rw [smul_comm]

/-- `⋀ f` is the restriction of `ExteriorAlgebra.map f`. -/
lemma coe_map (n : ℕ) (f : M →ₗ[R] N) (x : ⋀[R]^n M) :
    ((map n f x : ⋀[R]^n N) : ExteriorAlgebra R N) = ExteriorAlgebra.map f (x : ExteriorAlgebra R M) := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [exteriorPower.map_apply_ιMulti, ιMulti_apply_coe, ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, Submodule.coe_add, h, h']
  | smul c x _ h => simp only [map_smul, Submodule.coe_smul, h]

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]

/-- The vanishing argument with the top-degree factor on the **right**. -/
theorem wedge_map_indep_right {a c : ℕ} (hA : HasRank (R := R) A a) (i : A →ₗ[R] B)
    (g g' : C →ₗ[R] B) (hg : ∀ v, ∃ t, g' v = g v + i t) (γ : ⋀[R]^c C) (α : ⋀[R]^a A) :
    ((map c g' γ : ⋀[R]^c B) : ExteriorAlgebra R B) * (map a i α : ⋀[R]^a B) =
      ((map c g γ : ⋀[R]^c B) : ExteriorAlgebra R B) * (map a i α : ⋀[R]^a B) := by
  rw [mul_comm_graded, mul_comm_graded (map c g γ)]
  congr 1
  have := congrArg Subtype.val (wedge_map_indep i hA g g' hg α γ)
  rwa [wedge_coe, wedge_coe] at this

end Ext

/-! ### Lines -/

section Lines

variable {L A B : Type*} [AddCommGroup L] [Module R L] [Module.Invertible R L]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- On an invertible module, the swap of `L ⊗ L` is the identity. -/
lemma line_swap (x y : L) : x ⊗ₜ[R] y = y ⊗ₜ[R] x := by
  have := congrArg (fun e : L ⊗[R] L ≃ₗ[R] L ⊗[R] L => e (y ⊗ₜ x))
    (Module.Invertible.tensorProductComm_eq_refl R L)
  simpa using this

lemma line_swap_map (F : L →ₗ[R] A) (x y : L) : x ⊗ₜ[R] F y = y ⊗ₜ[R] F x := by
  have := congrArg (LinearMap.lTensor L F) (line_swap (R := R) x y)
  simpa using this

variable (L A B) in
/-- Tensoring on the left with an invertible module is an equivalence on `Hom`. -/
def lTE : (A →ₗ[R] B) ≃ₗ[R] (L ⊗[R] A →ₗ[R] L ⊗[R] B) :=
  Module.Invertible.rTensorEquiv A B
      (TensorProduct.comm R L (Module.Dual R L) ≪≫ₗ Module.Invertible.linearEquiv R L) ≪≫ₗ
    LinearEquiv.arrowCongr (TensorProduct.comm R A L) (TensorProduct.comm R B L)

lemma lTE_apply (φ : A →ₗ[R] B) (x : L) (y : A) : lTE L A B φ (x ⊗ₜ y) = x ⊗ₜ φ y := by
  simp only [lTE, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply, TensorProduct.comm_symm_tmul]
  change (TensorProduct.comm R B L) (LinearMap.rTensor L φ (y ⊗ₜ x)) = _
  simp

end Lines

/-! ### Cones -/

section Cone

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

/-- The cone map `P⁰ → P¹ × Q⁰`, `x ↦ (d x, f₀ x)`. -/
def coneIn (d : P0 →ₗ[R] P1) (f0 : P0 →ₗ[R] Q0) : P0 →ₗ[R] P1 × Q0 := LinearMap.prod d f0

/-- The cone map `P¹ × Q⁰ → Q¹`, `(y, q) ↦ f₁ y − d' q`. -/
def coneOut (d' : Q0 →ₗ[R] Q1) (f1 : P1 →ₗ[R] Q1) : P1 × Q0 →ₗ[R] Q1 :=
  f1 ∘ₗ LinearMap.fst R P1 Q0 - d' ∘ₗ LinearMap.snd R P1 Q0

@[simp] lemma coneIn_apply (d : P0 →ₗ[R] P1) (f0 : P0 →ₗ[R] Q0) (x : P0) :
    coneIn d f0 x = (d x, f0 x) := rfl

@[simp] lemma coneOut_apply (d' : Q0 →ₗ[R] Q1) (f1 : P1 →ₗ[R] Q1) (y : P1 × Q0) :
    coneOut d' f1 y = f1 y.1 - d' y.2 := rfl

/-- `(f₀, f₁)` is a **quasi-isomorphism** of two-term complexes: the cone
`0 → P⁰ → P¹ × Q⁰ → Q¹ → 0` is exact. (This forces `f₁ d = d' f₀`, and is equivalent to
`H⁰(f)` and `H¹(f)` being bijective.) -/
def IsQIso (d : P0 →ₗ[R] P1) (d' : Q0 →ₗ[R] Q1) (f0 : P0 →ₗ[R] Q0) (f1 : P1 →ₗ[R] Q1) : Prop :=
  ShortExact (coneIn d f0) (coneOut d' f1)

/-- The identity is a quasi-isomorphism. -/
lemma isQIso_id (d : P0 →ₗ[R] P1) : IsQIso d d LinearMap.id LinearMap.id where
  inj x y h := by simpa using congrArg Prod.snd h
  exact := by
    intro y
    constructor
    · intro hy
      refine ⟨y.2, ?_⟩
      simp only [coneOut_apply, LinearMap.id_apply, sub_eq_zero] at hy
      ext <;> simp [hy]
    · rintro ⟨x, rfl⟩
      simp
  surj y := ⟨(y, 0), by simp⟩

/-- The split sequence `0 → P¹ → P¹ × Q⁰ → Q⁰ → 0`. -/
lemma splitSE : ShortExact (LinearMap.inl R P1 Q0) (LinearMap.snd R P1 Q0) :=
  ⟨LinearMap.inl_injective, Function.Exact.inl_snd, LinearMap.snd_surjective⟩

/-- Identification of the two degrees of `⋀(P¹ × Q⁰)` (they agree since the ranks do). -/
def castExt {W : Type*} [AddCommGroup W] [Module R W] {m n : ℕ} (h : m = n) :
    ⋀[R]^m W ≃ₗ[R] ⋀[R]^n W :=
  LinearEquiv.ofEq _ _ (by rw [h])

@[simp] lemma castExt_coe {W : Type*} [AddCommGroup W] [Module R W] {m n : ℕ} (h : m = n)
    (x : ⋀[R]^m W) : ((castExt h x : ⋀[R]^n W) : ExteriorAlgebra R W) = x := rfl

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {p0 p1 q0 q1 : ℕ}

/-- The determinant `Hom(det P¹, det P⁰) ≅ det P⁰ ⊗ (det P¹)⁻¹` of a two-term complex. -/
abbrev detCx (P0 P1 : Type*) [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    (p0 p1 : ℕ) : Type _ :=
  det (R := R) P1 p1 →ₗ[R] det (R := R) P0 p0

/-- The multiplicativity isomorphism of the split sequence. -/
def μsplit (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) :
    det (R := R) P1 p1 ⊗[R] det (R := R) Q0 q0 ≃ₗ[R] ⋀[R]^(p1 + q0) (P1 × Q0) :=
  LinearEquiv.ofBijective (detMul (LinearMap.inl R P1 Q0) p1 q0 (LinearMap.inr R P1 Q0))
    (detMul_bijective splitSE hP1 hQ0 _ (LinearMap.snd_comp_inr R P1 Q0))

lemma μsplit_coe (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (γ : ⋀[R]^p1 P1) (δ : ⋀[R]^q0 Q0) :
    ((μsplit hP1 hQ0 (γ ⊗ₜ δ) : ⋀[R]^(p1 + q0) (P1 × Q0)) : ExteriorAlgebra R (P1 × Q0)) =
      ((map p1 (LinearMap.inl R P1 Q0) γ : ⋀[R]^p1 (P1 × Q0)) : ExteriorAlgebra R (P1 × Q0)) *
        ((map q0 (LinearMap.inr R P1 Q0) δ : ⋀[R]^q0 (P1 × Q0)) : ExteriorAlgebra R (P1 × Q0)) :=
  rfl

variable {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}

/-- **Euler characteristic**: a quasi-isomorphism preserves `p₀ − p₁`. -/
lemma IsQIso.euler [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    p0 + q1 = p1 + q0 := by
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
  have h1 := ShortExact.hasRank hq hP0 hQ1 p
  rw [rankAtStalk_prod, Pi.add_apply, hP1 p, hQ0 p] at h1
  omega

/-- **The cone isomorphism** `det Q¹ ⊗ det P⁰ ≃ det P¹ ⊗ det Q⁰` of a quasi-isomorphism. -/
def conePhi [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    det (R := R) Q1 q1 ⊗[R] det (R := R) P0 p0 ≃ₗ[R] det (R := R) P1 p1 ⊗[R] det (R := R) Q0 q0 :=
  TensorProduct.comm R _ _ ≪≫ₗ detMulEquiv hq hP0 hQ1 ≪≫ₗ
    LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (p0 * q1)) ≪≫ₗ castExt (hq.euler hP0 hP1 hQ0 hQ1) ≪≫ₗ
    (μsplit hP1 hQ0).symm

/-- **Characterization of `conePhi`** in the exterior algebra of `P¹ × Q⁰`, for any section. -/
theorem conePhi_spec [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (σ : Q1 →ₗ[R] P1 × Q0) (hσ : coneOut d' f1 ∘ₗ σ = LinearMap.id)
    (β : ⋀[R]^q1 Q1) (α : ⋀[R]^p0 P0) :
    ((μsplit hP1 hQ0 (conePhi hq hP0 hP1 hQ0 hQ1 (β ⊗ₜ α)) : ⋀[R]^(p1 + q0) (P1 × Q0)) :
        ExteriorAlgebra R (P1 × Q0)) =
      ((map q1 σ β : ⋀[R]^q1 (P1 × Q0)) : ExteriorAlgebra R (P1 × Q0)) *
        ((map p0 (coneIn d f0) α : ⋀[R]^p0 (P1 × Q0)) : ExteriorAlgebra R (P1 × Q0)) := by
  simp only [conePhi, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.comm_tmul, castExt_coe]
  change ((((-1 : Rˣ) ^ (p0 * q1)) • detMulEquiv hq hP0 hQ1 (α ⊗ₜ β) : ⋀[R]^(p0 + q1) (P1 × Q0)) :
    ExteriorAlgebra R (P1 × Q0)) = _
  rw [Units.smul_def, Submodule.coe_smul, detMulEquiv_apply_eq hq hP0 hQ1 σ hσ, detMul_tmul,
    wedge_coe, mul_comm_graded, smul_smul]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

/-- **The isomorphism `detCx P ≃ detCx Q` induced by a quasi-isomorphism.** -/
def pushQ [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R] detCx (R := R) Q0 Q1 q0 q1 :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ1)
  lTE (det (R := R) Q1 q1) _ _ ≪≫ₗ
    LinearEquiv.arrowCongr (TensorProduct.comm R _ _) (conePhi hq hP0 hP1 hQ0 hQ1) ≪≫ₗ
    (lTE (det (R := R) P1 p1) _ _).symm

/-- **Characterization of `pushQ`**: `γ ⊗ (pushQ φ) β = conePhi (β ⊗ φ γ)`. -/
theorem pushQ_spec [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) (γ : ⋀[R]^p1 P1) (β : ⋀[R]^q1 Q1) :
    γ ⊗ₜ pushQ hq hP0 hP1 hQ0 hQ1 φ β = conePhi hq hP0 hP1 hQ0 hQ1 (β ⊗ₜ φ γ) := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ1)
  rw [← lTE_apply (R := R) (L := det (R := R) P1 p1)]
  simp only [pushQ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.arrowCongr_apply, TensorProduct.comm_symm_tmul, lTE_apply]

/-- **Uniqueness**: `pushQ φ` is the only map satisfying the characterization. -/
theorem pushQ_unique [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) (ψ : detCx (R := R) Q0 Q1 q0 q1)
    (h : ∀ γ β, γ ⊗ₜ ψ β = conePhi hq hP0 hP1 hQ0 hQ1 (β ⊗ₜ φ γ)) :
    pushQ hq hP0 hP1 hQ0 hQ1 φ = ψ := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  apply (lTE (det (R := R) P1 p1) _ _).injective
  refine TensorProduct.ext' fun γ β => ?_
  rw [lTE_apply, lTE_apply, pushQ_spec, h]

/-- **The identity induces the identity.** -/
theorem pushQ_id [Nontrivial R] (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    pushQ (isQIso_id d) hP0 hP1 hP0 hP1 φ = φ := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  have hphi : ∀ β α, conePhi (isQIso_id d) hP0 hP1 hP0 hP1 (β ⊗ₜ α) = β ⊗ₜ α := by
    intro β α
    apply (μsplit hP1 hP0).injective
    apply Subtype.ext
    rw [conePhi_spec (isQIso_id d) hP0 hP1 hP0 hP1 (LinearMap.inl R P1 P0)
      (by ext x; simp), μsplit_coe]
    have := congrArg Subtype.val (wedge_map_indep (LinearMap.inl R P1 P0) hP1
      (LinearMap.inr R P1 P0) (coneIn d LinearMap.id) (fun v => ⟨d v, by ext <;> simp⟩) β α)
    rwa [wedge_coe, wedge_coe] at this
  refine pushQ_unique _ _ _ _ _ φ φ fun γ β => ?_
  rw [hphi]
  exact line_swap_map (R := R) φ γ β

lemma coe_map_comp {M N W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W] (n : ℕ) (θ : N →ₗ[R] W) (f : M →ₗ[R] N) (x : ⋀[R]^n M) :
    ((map n (θ ∘ₗ f) x : ⋀[R]^n W) : ExteriorAlgebra R W) =
      ExteriorAlgebra.map θ ((map n f x : ⋀[R]^n N) : ExteriorAlgebra R N) := by
  rw [← map_map, coe_map]

/-- **Homotopy invariance of the cone isomorphism.** If `f − g = (h d, d' h)`, then
`conePhi f = conePhi g`. -/
theorem conePhi_homotopy [Nontrivial R] {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hf : IsQIso d d' f0 f1) (hg : IsQIso d d' g0 g1) (h : P1 →ₗ[R] Q0)
    (h0 : f0 = g0 + h ∘ₗ d) (h1 : f1 = g1 + d' ∘ₗ h)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (x : det (R := R) Q1 q1 ⊗[R] det (R := R) P0 p0) :
    conePhi hf hP0 hP1 hQ0 hQ1 x = conePhi hg hP0 hP1 hQ0 hQ1 x := by
  let θ : P1 × Q0 →ₗ[R] P1 × Q0 :=
    LinearMap.id - LinearMap.inr R P1 Q0 ∘ₗ h ∘ₗ LinearMap.fst R P1 Q0
  have hθin : θ ∘ₗ coneIn d f0 = coneIn d g0 := by
    ext v <;> simp [θ, h0]
  have hθout : coneOut d' g1 ∘ₗ θ = coneOut d' f1 := by
    ext v <;> simp [θ, h1]
  have hσ : coneOut d' g1 ∘ₗ (θ ∘ₗ hf.sec) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, hθout, hf.sec_spec]
  -- `⋀θ` fixes the image of `μsplit`
  have hfix : ∀ z, ExteriorAlgebra.map θ ((μsplit hP1 hQ0 z : ⋀[R]^(p1 + q0) (P1 × Q0)) :
      ExteriorAlgebra R (P1 × Q0)) = (μsplit hP1 hQ0 z : ⋀[R]^(p1 + q0) (P1 × Q0)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [LinearEquiv.map_zero, ZeroMemClass.coe_zero, map_zero]
    | tmul γ δ =>
      rw [μsplit_coe, map_mul, ← coe_map_comp, ← coe_map_comp]
      have hinr : θ ∘ₗ LinearMap.inr R P1 Q0 = LinearMap.inr R P1 Q0 := by
        ext v <;> simp [θ]
      rw [hinr]
      exact wedge_map_indep_right hQ0 (LinearMap.inr R P1 Q0) (LinearMap.inl R P1 Q0)
        (θ ∘ₗ LinearMap.inl R P1 Q0) (fun v => ⟨-h v, by ext <;> simp [θ]⟩) γ δ
    | add z z' hz hz' => rw [LinearEquiv.map_add, Submodule.coe_add, map_add, hz, hz']
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
  | tmul β α =>
    apply (μsplit hP1 hQ0).injective
    apply Subtype.ext
    rw [conePhi_spec hg hP0 hP1 hQ0 hQ1 _ hσ, conePhi_spec hf hP0 hP1 hQ0 hQ1 _ hf.sec_spec,
      coe_map_comp, ← hθin, coe_map_comp, ← map_mul, ← conePhi_spec hf hP0 hP1 hQ0 hQ1 _
      hf.sec_spec, hfix]
  | add x x' hx hx' => rw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hx']

/-- **Homotopic quasi-isomorphisms induce the same isomorphism of determinants.** -/
theorem pushQ_homotopy [Nontrivial R] {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hf : IsQIso d d' f0 f1) (hg : IsQIso d d' g0 g1) (h : P1 →ₗ[R] Q0)
    (h0 : f0 = g0 + h ∘ₗ d) (h1 : f1 = g1 + d' ∘ₗ h)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    pushQ hf hP0 hP1 hQ0 hQ1 φ = pushQ hg hP0 hP1 hQ0 hQ1 φ :=
  (pushQ_unique hg hP0 hP1 hQ0 hQ1 φ _ fun γ β => by
    rw [pushQ_spec hf, conePhi_homotopy hf hg h h0 h1]).symm

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1] in
/-- An isomorphism of complexes is a quasi-isomorphism. -/
lemma isQIso_of_iso (e0 : P0 ≃ₗ[R] Q0) (e1 : P1 ≃ₗ[R] Q1)
    (hc : e1.toLinearMap ∘ₗ d = d' ∘ₗ e0.toLinearMap) : IsQIso d d' e0.toLinearMap e1.toLinearMap where
  inj x y hxy := e0.injective (by simpa using congrArg Prod.snd hxy)
  exact := by
    intro y
    constructor
    · intro hy
      refine ⟨e0.symm y.2, ?_⟩
      simp only [coneOut_apply, LinearEquiv.coe_coe, sub_eq_zero] at hy
      have : d (e0.symm y.2) = y.1 := by
        apply e1.injective
        have := LinearMap.congr_fun hc (e0.symm y.2)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        rw [this, hy]
      ext <;> simp [this]
    · rintro ⟨x, rfl⟩
      have := LinearMap.congr_fun hc x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      simp [this]
  surj y := ⟨(e1.symm y, 0), by simp⟩

/-- **For an isomorphism of complexes**, `pushQ φ = ⋀f₀ ∘ φ ∘ (⋀f₁)⁻¹`. -/
theorem pushQ_iso [Nontrivial R] (e0 : P0 ≃ₗ[R] Q0) (e1 : P1 ≃ₗ[R] Q1)
    (hc : e1.toLinearMap ∘ₗ d = d' ∘ₗ e0.toLinearMap)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 p0)
    (hQ1 : HasRank (R := R) Q1 p1) (φ : detCx (R := R) P0 P1 p0 p1) :
    pushQ (isQIso_of_iso e0 e1 hc) hP0 hP1 hQ0 hQ1 φ =
      exteriorPower.map p0 e0.toLinearMap ∘ₗ φ ∘ₗ exteriorPower.map p1 e1.symm.toLinearMap := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  have hphi : ∀ β α, conePhi (isQIso_of_iso e0 e1 hc) hP0 hP1 hQ0 hQ1 (β ⊗ₜ α) =
      exteriorPower.map p1 e1.symm.toLinearMap β ⊗ₜ exteriorPower.map p0 e0.toLinearMap α := by
    intro β α
    have hσ : coneOut d' e1.toLinearMap ∘ₗ (LinearMap.inl R P1 Q0 ∘ₗ e1.symm.toLinearMap) =
        LinearMap.id := by ext y; simp
    apply (μsplit hP1 hQ0).injective
    apply Subtype.ext
    rw [conePhi_spec _ hP0 hP1 hQ0 hQ1 _ hσ, μsplit_coe, ← map_map]
    have := congrArg Subtype.val (wedge_map_indep (LinearMap.inl R P1 Q0) hP1
      (LinearMap.inr R P1 Q0 ∘ₗ e0.toLinearMap) (coneIn d e0.toLinearMap)
      (fun v => ⟨d v, by ext <;> simp⟩) (exteriorPower.map p1 e1.symm.toLinearMap β) α)
    rw [wedge_coe, wedge_coe] at this
    rw [map_map p0 e0.toLinearMap (LinearMap.inr R P1 Q0)]
    exact this
  refine pushQ_unique _ _ _ _ _ φ _ fun γ β => ?_
  rw [hphi]
  exact line_swap_map (R := R) (exteriorPower.map p0 e0.toLinearMap ∘ₗ φ) γ (exteriorPower.map p1 e1.symm.toLinearMap β)

end Cone

end ArithCoh.Deligne
