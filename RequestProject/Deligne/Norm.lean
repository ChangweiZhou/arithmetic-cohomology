import RequestProject.Deligne.HermitianCompare
import RequestProject.Deligne.TwoTermBaseChange
import Mathlib.RingTheory.Norm.Defs

/-!
# The norm `N_{A/R}` of a finite locally free algebra (Deligne §6.1, D3a)

This works over an arbitrary commutative ring `R`. Let `A` be a commutative `R`-algebra that is
finite projective of constant rank `n` (`HasRank A n`). For instance, `A = 𝒪_D` for a relative
effective Cartier divisor `D` of a curve over `Spec R`, finite and flat of degree `n`. Let `M` be an
`A`-module. Deligne's norm line is defined through D1's determinant:

  `N_{A/R}(M) := Hom_R(det_R A, det_R M)` (`normLine`), the D1 line `detCx M A n n`.

* `Nm hA a`: the scalar by which `⋀ⁿ(a·)` acts on the line `det A`. It satisfies
  - multiplicativity: `Nm_mul`, `Nm_one`;
  - `Nm_algebraMap`: `Nm(r) = rⁿ`;
  - `Nm_isUnit`: `Nm(u)` is a unit when `u` is;
  - `Nm_eq_algebraNorm`: it equals Mathlib's `Algebra.norm` when `A` is free;
  - `Nm_baseChange`: compatibility with base change.
* `normOf m := ⋀ⁿ(a ↦ a·m)`, the section `N(m)` of `N_{A/R}(M)`. The norm rule is
  `normOf_smul : N(a·m) = Nm(a)·N(m)`, and `normOf_algebraMap_smul : N(r·m) = rⁿ·N(m)`.
* `normMap φ`: functoriality in `M`, with `normMap_normOf : φ_*(N(m)) = N(φ m)`.
* `normFrameEquiv hA τ : R ≃ N_{A/R}(M)`, `1 ↦ N(τ 1)`, for a frame `τ : A ≃ M`. So `N(M)` is free
  of rank one on `N(τ 1)` (`normOf_frame`). `normOf_frame_change`: two frames differ by
  `Nm` of a unit.
* `bcDet_normOf`: base change, `N(m) ↦ ⋀ⁿ((a ↦ a·m) ⊗ S)`.

**Reuse.** This generalizes `Mumford/UniversalWeierstrass/NormLine.lean` (`normLine`, `normOf`,
`normOf_smul`), which uses top forms of a *free* `B` with an explicit basis. Here `A` may be any
finite projective algebra, through D1's `det`, `endLineEquiv` and `bcDet`.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### The determinant of an endomorphism -/

section DetEnd

variable {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {n : ℕ}

/-- **The determinant of an endomorphism** `φ` of a finite projective module of constant rank
`n`: the scalar by which `⋀ⁿφ` acts on the line `det P`. -/
def detEnd (hP : HasRank (R := R) P n) (φ : P →ₗ[R] P) : R :=
  haveI := invertible_of_hasRank_one (hasRank_det P hP)
  (endLineEquiv (det (R := R) P n)).symm (exteriorPower.map n φ)

lemma detEnd_spec (hP : HasRank (R := R) P n) (φ : P →ₗ[R] P) (x : ⋀[R]^n P) :
    detEnd hP φ • x = exteriorPower.map n φ x := by
  haveI := invertible_of_hasRank_one (hasRank_det P hP)
  exact LinearMap.congr_fun ((endLineEquiv (det (R := R) P n)).apply_symm_apply
    (exteriorPower.map n φ)) x

lemma detEnd_unique (hP : HasRank (R := R) P n) (φ : P →ₗ[R] P) (c : R)
    (h : ∀ x : ⋀[R]^n P, c • x = exteriorPower.map n φ x) : detEnd hP φ = c := by
  haveI := invertible_of_hasRank_one (hasRank_det P hP)
  apply (endLineEquiv (det (R := R) P n)).injective
  refine LinearMap.ext fun x => ?_
  change detEnd hP φ • x = c • x
  rw [detEnd_spec, h]

theorem detEnd_comp (hP : HasRank (R := R) P n) (φ ψ : P →ₗ[R] P) :
    detEnd hP (φ ∘ₗ ψ) = detEnd hP φ * detEnd hP ψ := by
  refine detEnd_unique hP _ _ fun x => ?_
  rw [exteriorPower.map_comp, LinearMap.comp_apply, ← detEnd_spec hP ψ,
    LinearMap.map_smul_of_tower, ← detEnd_spec hP φ, mul_comm, mul_smul]

lemma map_smul_id (r : R) (M : Type*) [AddCommGroup M] [Module R M] :
    exteriorPower.map n (r • LinearMap.id : M →ₗ[R] M) = r ^ n • LinearMap.id := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.smul_apply, LinearMap.id_apply]
  have := (exteriorPower.ιMulti R n (M := M)).toMultilinearMap.map_smul_univ (fun _ => r) v
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact congrArg Subtype.val this

theorem detEnd_smul_id (hP : HasRank (R := R) P n) (r : R) :
    detEnd hP (r • LinearMap.id) = r ^ n := by
  refine detEnd_unique hP _ _ fun x => ?_
  rw [map_smul_id, LinearMap.smul_apply, LinearMap.id_apply]

theorem detEnd_id (hP : HasRank (R := R) P n) : detEnd hP LinearMap.id = 1 := by
  simpa using detEnd_smul_id hP (1 : R)

/-- **Comparison with `LinearMap.det`** for free `P`. -/
theorem detEnd_eq_det (hP : HasRank (R := R) P n) (b : Basis (Fin n) R P) (φ : P →ₗ[R] P) :
    detEnd hP φ = LinearMap.det φ := by
  set D : ⋀[R]^n P →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv b.det
  have hD : ∀ v : Fin n → P, D (exteriorPower.ιMulti R n v) = b.det v := fun v =>
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  have h := congrArg D (detEnd_spec hP φ (exteriorPower.ιMulti R n b))
  rw [LinearMap.map_smul, hD, exteriorPower.map_apply_ιMulti, hD, Basis.det_comp, b.det_self,
    smul_eq_mul, mul_one, mul_one] at h
  exact h

end DetEnd

/-! ### Naturality of `detMulEquiv` for maps of short exact sequences -/

section ShortExactHom

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R C] [Module.Projective R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- **Naturality of `detMulEquiv` for endomorphisms** (not necessarily invertible) of a short
exact sequence. -/
theorem detMulEquiv_natural_end {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (fA : A →ₗ[R] A) (fB : B →ₗ[R] B) (fC : C →ₗ[R] C)
    (hi : fB ∘ₗ i = i ∘ₗ fA) (hπ : π ∘ₗ fB = fC ∘ₗ π) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    map (a + c) fB (detMulEquiv h hA hC (α ⊗ₜ γ)) =
      detMulEquiv h hA hC (map a fA α ⊗ₜ map c fC γ) := by
  have hdiff : ∀ v, ∃ t, (fB ∘ₗ h.sec) v = (h.sec ∘ₗ fC) v + i t := by
    intro v
    have : π ((fB ∘ₗ h.sec) v - (h.sec ∘ₗ fC) v) = 0 := by
      have e1 : π (fB (h.sec v)) = fC (π (h.sec v)) := LinearMap.congr_fun hπ _
      have e2 : ∀ w, π (h.sec w) = w := fun w => LinearMap.congr_fun h.sec_spec w
      simp only [LinearMap.comp_apply, map_sub, e1, e2, sub_self]
    obtain ⟨t, ht⟩ := (h.exact _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  rw [detMulEquiv_tmul, detMulEquiv_tmul, map_wedge, map_map, map_map, hi, ← map_map,
    map_map c fC h.sec, wedge_map_indep i hA _ _ hdiff]

/-- **`det` is multiplicative for endomorphisms of short exact sequences.** -/
theorem detEnd_shortExact {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (fA : A →ₗ[R] A) (fB : B →ₗ[R] B) (fC : C →ₗ[R] C)
    (hi : fB ∘ₗ i = i ∘ₗ fA) (hπ : π ∘ₗ fB = fC ∘ₗ π) :
    haveI := h.finite; haveI := h.projective
    detEnd (h.hasRank hA hC) fB = detEnd hA fA * detEnd hC fC := by
  haveI := h.finite; haveI := h.projective
  refine detEnd_unique _ _ _ fun x => ?_
  obtain ⟨t, rfl⟩ := (detMulEquiv h hA hC).surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero, smul_zero, LinearMap.map_zero]
  | tmul α γ =>
    rw [detMulEquiv_natural_end h hA hC fA fB fC hi hπ, ← detEnd_spec hA fA, ← detEnd_spec hC fC,
      tmul_smul, ← smul_tmul', LinearEquiv.map_smul, LinearEquiv.map_smul, mul_comm, mul_smul]
  | add x y hx hy => rw [LinearEquiv.map_add, smul_add, LinearMap.map_add, hx, hy]

end ShortExactHom

/-! ### The norm of an element -/

variable {A : Type*} [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  {n : ℕ}

/-- **The norm** `Nm_{A/R}(a)`: the scalar by which `⋀ⁿ(a·)` acts on `det A`. -/
def Nm (hA : HasRank (R := R) A n) (a : A) : R := detEnd hA (LinearMap.mulLeft R a)

lemma Nm_spec (hA : HasRank (R := R) A n) (a : A) (x : ⋀[R]^n A) :
    Nm hA a • x = exteriorPower.map n (LinearMap.mulLeft R a) x := detEnd_spec hA _ x

lemma Nm_unique (hA : HasRank (R := R) A n) (a : A) (c : R)
    (h : ∀ x : ⋀[R]^n A, c • x = exteriorPower.map n (LinearMap.mulLeft R a) x) : Nm hA a = c :=
  detEnd_unique hA _ c h

theorem Nm_mul (hA : HasRank (R := R) A n) (a b : A) : Nm hA (a * b) = Nm hA a * Nm hA b := by
  rw [Nm, LinearMap.mulLeft_mul, detEnd_comp]; rfl

theorem Nm_algebraMap (hA : HasRank (R := R) A n) (r : R) : Nm hA (algebraMap R A r) = r ^ n := by
  have : LinearMap.mulLeft R (algebraMap R A r) = r • LinearMap.id := by
    ext b; simp [Algebra.smul_def]
  rw [Nm, this, detEnd_smul_id]

theorem Nm_one (hA : HasRank (R := R) A n) : Nm hA (1 : A) = 1 := by
  simpa using Nm_algebraMap hA (1 : R)

theorem Nm_isUnit (hA : HasRank (R := R) A n) {u : A} (hu : IsUnit u) : IsUnit (Nm hA u) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact isUnit_iff_exists_inv.mpr ⟨Nm hA v, by rw [← Nm_mul, hv, Nm_one]⟩

/-- **Comparison with `Algebra.norm`** for free `A`. -/
theorem Nm_eq_algebraNorm (hA : HasRank (R := R) A n) (b : Basis (Fin n) R A) (a : A) :
    Nm hA a = Algebra.norm R a := by
  rw [Nm, detEnd_eq_det hA b, Algebra.norm_apply]
  rfl

/-! ### The norm line and the norm map -/

variable (M : Type*) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

variable (A) in
/-- **The norm line** `N_{A/R}(M) = Hom_R(det A, det M)`. -/
abbrev normLine (n : ℕ) : Type _ := detCx (R := R) M A n n

variable {M}

variable (R A) in
/-- `a ↦ a·m` as an `R`-linear map `A → M`. -/
def mulRight (m : M) : A →ₗ[R] M := (LinearMap.toSpanSingleton A M m).restrictScalars R

@[simp] lemma mulRight_apply (m : M) (a : A) : mulRight R A m a = a • m := rfl

variable (R A n) in
/-- **The norm map** `N : M → N_{A/R}(M)`, `m ↦ ⋀ⁿ(a ↦ a·m)`. -/
def normOf (m : M) : normLine (R := R) A M n := exteriorPower.map n (mulRight R A m)

/-- **The norm rule** `N(a·m) = Nm(a)·N(m)`. -/
theorem normOf_smul (hA : HasRank (R := R) A n) (a : A) (m : M) :
    normOf R A n (a • m) = Nm hA a • normOf R A n m := by
  have h : mulRight R A (a • m) = mulRight R A m ∘ₗ LinearMap.mulLeft R a := by
    ext b; simp [smul_smul, mul_comm]
  refine LinearMap.ext fun x => ?_
  rw [normOf, h, exteriorPower.map_comp, LinearMap.comp_apply, ← Nm_spec, LinearMap.map_smul_of_tower]
  rfl

theorem normOf_algebraMap_smul (hA : HasRank (R := R) A n) (r : R) (m : M) :
    normOf R A n (r • m) = r ^ n • normOf R A n m := by
  rw [← algebraMap_smul A r m, normOf_smul hA, Nm_algebraMap]

variable {M' : Type*} [AddCommGroup M'] [Module A M'] [Module R M'] [IsScalarTower R A M']

/-- **Functoriality of the norm line** along `φ : M → M'`. -/
def normMap (φ : M →ₗ[A] M') : normLine (R := R) A M n →ₗ[R] normLine (R := R) A M' n :=
  LinearMap.llcomp R _ _ _ (exteriorPower.map n (φ.restrictScalars R))

theorem normMap_normOf (φ : M →ₗ[A] M') (m : M) :
    normMap (R := R) (n := n) φ (normOf R A n m) = normOf R A n (φ m) := by
  have h : (φ.restrictScalars R) ∘ₗ mulRight R A m = mulRight R A (φ m) := by
    ext b; simp
  change exteriorPower.map n (φ.restrictScalars R) ∘ₗ exteriorPower.map n (mulRight R A m) = _
  rw [← exteriorPower.map_comp, h]
  rfl

/-! ### Frames -/

/-- The isomorphism `det A ≃ det M` induced by a frame. -/
def detFrame (τ : A ≃ₗ[A] M) : ⋀[R]^n A ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.ofLinear (exteriorPower.map n (τ.toLinearMap.restrictScalars R))
    (exteriorPower.map n (τ.symm.toLinearMap.restrictScalars R))
    (by rw [← exteriorPower.map_comp]; convert exteriorPower.map_id (R := R) (M := M) (n := n);
        ext; simp)
    (by rw [← exteriorPower.map_comp]; convert exteriorPower.map_id (R := R) (M := A) (n := n);
        ext; simp)

lemma normOf_frame_eq (τ : A ≃ₗ[A] M) :
    normOf R A n (τ 1) = (detFrame (R := R) (n := n) τ).toLinearMap := by
  have h : mulRight R A (τ 1) = τ.toLinearMap.restrictScalars R := by
    ext b; simp [← map_smul]
  rw [normOf, h]
  rfl

/-- **`N_{A/R}(M)` is free of rank one** on `N(τ 1)`, for a frame `τ : A ≃ M`. -/
def normFrameEquiv (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) : R ≃ₗ[R] normLine (R := R) A M n :=
  haveI := invertible_of_hasRank_one (hasRank_det A hA)
  (endLineEquiv (det (R := R) A n)).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R _) (detFrame (R := R) (n := n) τ))

theorem normFrameEquiv_apply (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (r : R) :
    normFrameEquiv hA τ r = r • normOf R A n (τ 1) := by
  rw [normOf_frame_eq]
  refine LinearMap.ext fun x => ?_
  change detFrame τ (r • x) = r • detFrame τ x
  exact map_smul _ _ _

theorem normOf_frame (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (φ : normLine (R := R) A M n) :
    ∃! r : R, φ = r • normOf R A n (τ 1) :=
  ⟨(normFrameEquiv hA τ).symm φ, show φ = _ by rw [← normFrameEquiv_apply hA τ,
      LinearEquiv.apply_symm_apply],
    fun r hr => by
      rw [hr, ← normFrameEquiv_apply hA τ, LinearEquiv.symm_apply_apply]⟩

/-- **Change of frame.** Two frames differ by a unit `u`, and their generators by `Nm(u)`. -/
theorem normOf_frame_change (hA : HasRank (R := R) A n) (τ σ : A ≃ₗ[A] M) :
    IsUnit (τ.symm (σ 1)) ∧ normOf R A n (σ 1) = Nm hA (τ.symm (σ 1)) • normOf R A n (τ 1) := by
  have hσ : σ 1 = τ.symm (σ 1) • τ 1 := by rw [← map_smul, smul_eq_mul, mul_one,
    LinearEquiv.apply_symm_apply]
  refine ⟨?_, by conv_lhs => rw [hσ]; exact normOf_smul hA _ _⟩
  refine isUnit_iff_exists_inv.mpr ⟨σ.symm (τ 1), ?_⟩
  apply σ.injective
  rw [← smul_eq_mul, map_smul, σ.apply_symm_apply, ← hσ]

/-! ### `N_{A/R}(M)` is a line -/

section Line

variable (L L' : Type*) [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']

/-- `Hom(L, L') ≃ L' ⊗ L^∨` for an invertible module `L`. -/
def homInvEquiv [Module.Invertible R L] :
    (L →ₗ[R] L') ≃ₗ[R] L' ⊗[R] Module.Dual R L :=
  (Module.Invertible.rTensorEquiv L L' (Module.Invertible.linearEquiv R L)).trans
    ((LinearEquiv.congrLeft _ R ((TensorProduct.comm R L (Module.Dual R L)).trans
      (Module.Invertible.linearEquiv R L))).trans (LinearMap.ringLmapEquivSelf R R _))

theorem invertible_hom [Module.Invertible R L] [Module.Invertible R L'] :
    Module.Invertible R (L →ₗ[R] L') :=
  .congr (homInvEquiv L L').symm

end Line

/-- **`N_{A/R}(M)` is an invertible `R`-module** when `M` is finite projective of rank `n`
over `R`. -/
theorem normLine_invertible (hA : HasRank (R := R) A n) [Module.Finite R M] [Module.Projective R M]
    (hM : HasRank (R := R) M n) : Module.Invertible R (normLine (R := R) A M n) :=
  haveI := invertible_of_hasRank_one (hasRank_det A hA)
  haveI := invertible_of_hasRank_one (hasRank_det M hM)
  invertible_hom _ _

/-! ### Multiplicativity in `M` -/

section Tensor

variable (M M')

/-- The frame `A ≃ M ⊗_A M'` induced by frames of `M` and `M'`. -/
def frameTensor (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M') : A ≃ₗ[A] M ⊗[A] M' :=
  (TensorProduct.lid A A).symm.trans (TensorProduct.congr τ τ')

variable {M M'}

@[simp] lemma frameTensor_one (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M') :
    frameTensor M M' τ τ' 1 = τ 1 ⊗ₜ τ' 1 := rfl

/-- **Multiplicativity of the norm in the module**:
`N(M) ⊗ N(M') ≃ N(M ⊗_A M')`, defined with frames. `normTensor_normOf` shows it sends
`N(m) ⊗ N(m') ↦ N(m ⊗ m')` for **all** `m`, `m'`, so it does not depend on the frames
(`normTensor_indep`). -/
def normTensor (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M') :
    normLine (R := R) A M n ⊗[R] normLine (R := R) A M' n ≃ₗ[R]
      normLine (R := R) A (M ⊗[A] M') n :=
  (TensorProduct.congr (normFrameEquiv hA τ).symm (normFrameEquiv hA τ').symm).trans
    ((TensorProduct.lid R R).trans (normFrameEquiv hA (frameTensor M M' τ τ')))

lemma normTensor_frame (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M') :
    normTensor hA τ τ' (normOf R A n (τ 1) ⊗ₜ normOf R A n (τ' 1)) =
      normOf R A n (τ 1 ⊗ₜ[A] τ' 1) := by
  have h1 : normOf R A n (τ 1) = normFrameEquiv hA τ 1 := by rw [normFrameEquiv_apply, one_smul]
  have h2 : normOf R A n (τ' 1) = normFrameEquiv hA τ' 1 := by rw [normFrameEquiv_apply, one_smul]
  rw [normTensor, h1, h2]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul, one_smul]
  rw [normFrameEquiv_apply, one_smul, frameTensor_one]

theorem normTensor_normOf (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M')
    (m : M) (m' : M') :
    normTensor hA τ τ' (normOf R A n m ⊗ₜ normOf R A n m') = normOf R A n (m ⊗ₜ[A] m') := by
  obtain ⟨u, rfl⟩ : ∃ u, m = u • τ 1 :=
    ⟨τ.symm m, by rw [← map_smul, smul_eq_mul, mul_one, τ.apply_symm_apply]⟩
  obtain ⟨u', rfl⟩ : ∃ u', m' = u' • τ' 1 :=
    ⟨τ'.symm m', by rw [← map_smul, smul_eq_mul, mul_one, τ'.apply_symm_apply]⟩
  rw [normOf_smul hA u, normOf_smul hA u', smul_tmul_smul, LinearEquiv.map_smul, normTensor_frame,
    smul_tmul_smul, normOf_smul hA, Nm_mul]

/-- A linear map out of `N(M) ⊗ N(M')` is determined by its values on `N(m) ⊗ N(m')`. -/
theorem normLine_tensor_ext (hA : HasRank (R := R) A n) (τ : A ≃ₗ[A] M) (τ' : A ≃ₗ[A] M')
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    {F G : normLine (R := R) A M n ⊗[R] normLine (R := R) A M' n →ₗ[R] Q}
    (h : F (normOf R A n (τ 1) ⊗ₜ normOf R A n (τ' 1)) =
      G (normOf R A n (τ 1) ⊗ₜ normOf R A n (τ' 1))) : F = G := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨r, rfl, -⟩ := normOf_frame hA τ x
  obtain ⟨r', rfl, -⟩ := normOf_frame hA τ' y
  rw [smul_tmul_smul, LinearMap.map_smul, LinearMap.map_smul, h]

/-- **The multiplicativity isomorphism does not depend on the frames.** -/
theorem normTensor_indep (hA : HasRank (R := R) A n) (τ σ : A ≃ₗ[A] M) (τ' σ' : A ≃ₗ[A] M') :
    normTensor hA τ τ' = normTensor hA σ σ' := by
  apply LinearEquiv.toLinearMap_injective
  refine normLine_tensor_ext (Q := normLine (R := R) A (M ⊗[A] M') n) hA τ τ' ?_
  simp only [LinearEquiv.coe_coe, normTensor_normOf]

end Tensor

/-! ### Base change -/

variable (S : Type*) [CommRing S] [Algebra R S]
variable [Module.Finite R M] [Module.Projective R M]

/-- **Base change of the norm section.** -/
theorem bcDet_normOf (m : M) :
    bcDet S (normOf R A n m) = exteriorPower.map n ((mulRight R A m).baseChange S) := by
  refine LinearMap.ext fun x => ?_
  refine extBCR_induction S (p := fun x => bcDet S (normOf R A n m) x =
    exteriorPower.map n ((mulRight R A m).baseChange S) x) (fun γ => ?_)
    (fun x y hx hy => ?_) (fun s x hx => ?_) x
  · beta_reduce
    rw [bcDet_extBCR, normOf, extBCR_map]
  · beta_reduce at hx hy ⊢
    rw [map_add, map_add, hx, hy]
  · beta_reduce at hx ⊢
    rw [map_smul, map_smul, hx]

set_option maxHeartbeats 2000000 in
/-- **Base change of the norm**: `Nm_{S ⊗ A/S}(1 ⊗ a) = Nm_{A/R}(a)`. -/
theorem Nm_baseChange (hA : HasRank (R := R) A n) (a : A) :
    Nm (hA.baseChange S) ((1 : S) ⊗ₜ[R] a) = algebraMap R S (Nm hA a) := by
  refine Nm_unique _ _ _ fun x => ?_
  have h : LinearMap.mulLeft S ((1 : S) ⊗ₜ[R] a) = (LinearMap.mulLeft R a).baseChange S := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
    | tmul s b => rw [LinearMap.mulLeft_apply, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  rw [h]
  refine extBCR_induction S (p := fun x => algebraMap R S (Nm hA a) • x =
    exteriorPower.map n ((LinearMap.mulLeft R a).baseChange S) x) (fun γ => ?_)
    (fun x y hx hy => ?_) (fun s x hx => ?_) x
  · beta_reduce
    rw [← extBCR_map, ← Nm_spec, algebraMap_smul, LinearMap.map_smul_of_tower]
  · beta_reduce at hx hy ⊢
    rw [smul_add, map_add, hx, hy]
  · beta_reduce at hx ⊢
    rw [smul_comm, hx, map_smul]

end ArithCoh.Deligne
