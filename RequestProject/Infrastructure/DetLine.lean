import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Determinant lines of two-term complexes of finite free modules, and their comparison along
# split inclusions

General infrastructure, stated over any nontrivial commutative ring `B`.

For finite free `B`-modules `E`, `F`, put `TopForms B M n = M [⋀^Fin n]→ₗ[B] B` (the dual
determinant `det^∨ M` when `n = rank M`), and

  `DetLine B E F := TopForms F (rank F) →ₗ[B] TopForms E (rank E) ≅ det F ⊗ (det E)^∨`.

For the naive cotangent complex `E = I/I² → F = Ω_P ⊗ B` this is the line
`det(Ω_P⊗B) ⊗ det(I/I²)^∨`. For bases `eb`, `fb` the element `gen eb fb` (`fb.det ↦ eb.det`)
is a basis of `DetLine` (`genBasis`), and `gen_change` gives the change-of-basis rule.

**Split inclusions.** Consider linear maps `u : E → E'`, `v : F → F'` and `d : E' → F'`.
A `Complement u v d m` consists of:
* `m` vectors `ℓ` completing `u(E)` to `E'`, such that `d ∘ ℓ` completes `v(F)` to `F'`;
* coordinate maps `πE`, `πF` with `πF ∘ d = πE`.

* `iota`: the induced isomorphism `DetLine E F ≃ DetLine E' F'`. It does not depend on the
  complement chosen; see `iota_gen`.
* `iota_gen`: for **every** complement and every pair of bases,
  `iota (gen eb fb) = gen (adapted eb) (adapted fb)`. The proof is the block-triangular
  determinant computation (`Split.det_append`).
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable (B : Type*) [CommRing B]

/-- Top forms `M [⋀^Fin n]→ₗ[B] B`; for `n = rank M` this is `det^∨ M`. -/
abbrev TopForms (M : Type*) [AddCommGroup M] [Module B M] (n : ℕ) := M [⋀^Fin n]→ₗ[B] B

/-- **The determinant line** `det F ⊗ (det E)^∨` of a two-term complex `E → F`, written as
`Hom(det^∨ F, det^∨ E)`. -/
abbrev DetLine (E F : Type*) [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F] :=
  TopForms B F (finrank B F) →ₗ[B] TopForms B E (finrank B E)

variable {B}
variable {E F : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]

/-- `e.det e' * e'.det e = 1`. -/
lemma Basis_det_mul_det {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module B M]
    (e e' : Basis ι B M) : e.det e' * e'.det e = 1 := by
  have h := congrArg (fun f => f e') (AlternatingMap.eq_smul_basis_det e e'.det)
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_self] at h
  rw [mul_comm]; exact h.symm

/-- The generator of `DetLine E F` attached to bases: `θ ↦ θ(fb) • eb.det`. -/
def gen (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    DetLine B E F where
  toFun θ := θ fb • eb.det
  map_add' θ θ' := by simp [add_smul]
  map_smul' c θ := by simp [smul_smul]

@[simp] lemma gen_apply (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F)
    (θ : TopForms B F (finrank B F)) : gen eb fb θ = θ fb • eb.det := rfl

/-- **Change of bases.** -/
theorem gen_change (eb eb' : Basis (Fin (finrank B E)) B E) (fb fb' : Basis (Fin (finrank B F)) B F) :
    gen eb' fb' = (fb.det fb' * eb'.det eb) • gen eb fb := by
  refine LinearMap.ext fun θ => AlternatingMap.ext fun w => ?_
  have h1 := congrArg (fun f => f fb') (AlternatingMap.eq_smul_basis_det fb θ)
  have h2 := congrArg (fun f => f w) (AlternatingMap.eq_smul_basis_det eb eb'.det)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h1 h2
  simp only [gen_apply, LinearMap.smul_apply, AlternatingMap.smul_apply, smul_eq_mul, h1, h2]
  ring

/-- Every element of the line is a multiple of `gen eb fb`. -/
theorem eq_smul_gen (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F)
    (φ : DetLine B E F) : φ = (φ fb.det eb) • gen eb fb := by
  refine LinearMap.ext fun θ => AlternatingMap.ext fun w => ?_
  have h1 : θ = θ fb • fb.det := AlternatingMap.eq_smul_basis_det fb θ
  have h2 := congrArg (fun f => f w) (AlternatingMap.eq_smul_basis_det eb (φ fb.det))
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
  conv_lhs => rw [h1]
  simp only [map_smul, AlternatingMap.smul_apply, smul_eq_mul, LinearMap.smul_apply, gen_apply, h2]
  ring

lemma gen_apply_det (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    gen eb fb fb.det eb = 1 := by simp [Basis.det_self]

/-- The coefficient of `φ` on `gen eb fb`. -/
def coeff (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    DetLine B E F →ₗ[B] B where
  toFun φ := φ fb.det eb
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coeff_apply (eb : Basis (Fin (finrank B E)) B E)
    (fb : Basis (Fin (finrank B F)) B F) (φ : DetLine B E F) : coeff eb fb φ = φ fb.det eb := rfl

lemma coeff_gen (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    coeff eb fb (gen eb fb) = 1 := gen_apply_det eb fb

/-- **`DetLine E F` is free of rank one on `gen eb fb`.** -/
def genBasis (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    Basis (Fin 1) B (DetLine B E F) :=
  Basis.ofEquivFun
    { toFun := fun φ _ => φ fb.det eb
      invFun := fun c => c 0 • gen eb fb
      map_add' := fun φ ψ => by funext; simp
      map_smul' := fun c φ => by funext; simp
      left_inv := fun φ => (eq_smul_gen eb fb φ).symm
      right_inv := fun c => by
        funext i
        rw [Subsingleton.elim i 0]
        simp [Basis.det_self] }

@[simp] lemma genBasis_apply (eb : Basis (Fin (finrank B E)) B E)
    (fb : Basis (Fin (finrank B F)) B F) (i : Fin 1) : genBasis eb fb i = gen eb fb := by
  rw [Subsingleton.elim i 0]
  simp [genBasis, Basis.ofEquivFun, Basis.coe_ofRepr]

/-! ### Split inclusions -/

variable {N M : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B M]

/-- A splitting of an injective `u : N → M`: `m` vectors `ℓ` and coordinates `π` such that
`(u(N), ℓ)` spans `M` and `π` reads off the `ℓ`-coordinates. -/
structure Split (u : N →ₗ[B] M) (m : ℕ) where
  /-- The complementary vectors. -/
  ℓ : Fin m → M
  /-- Their coordinates. -/
  π : M →ₗ[B] (Fin m → B)
  π_u : ∀ x, π (u x) = 0
  π_ℓ : ∀ j, π (ℓ j) = Pi.single j 1
  ker : ∀ x, π x = 0 → ∃ y, u y = x
  inj : Function.Injective u

namespace Split

variable {u : N →ₗ[B] M} {m : ℕ} (s : Split u m)

lemma linearIndependent {a : ℕ} (b : Basis (Fin a) B N) :
    LinearIndependent B (Fin.append (u ∘ b) s.ℓ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply] at hg
  have hπ := congrArg s.π hg
  simp only [map_add, map_sum, map_smul, s.π_u, s.π_ℓ, smul_zero, Finset.sum_const_zero,
    zero_add, map_zero] at hπ
  have hr : ∀ k, g (Fin.natAdd a k) = 0 := by
    intro k
    have := congrFun hπ k
    simpa [Finset.sum_apply, Pi.single_apply] using this
  simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at hg
  have hl : ∀ i, g (Fin.castAdd m i) = 0 := by
    have h0 : u (∑ i, g (Fin.castAdd m i) • b i) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hg
    have h1 := s.inj (h0.trans (map_zero u).symm)
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h1
  intro i
  refine Fin.addCases (fun i => hl i) (fun k => hr k) i

lemma span_eq {a : ℕ} (b : Basis (Fin a) B N) :
    ⊤ ≤ Submodule.span B (Set.range (Fin.append (u ∘ b) s.ℓ)) := by
  intro x _
  have hx : s.π (x - ∑ k, s.π x k • s.ℓ k) = 0 := by
    funext j
    simp [map_sub, map_sum, map_smul, s.π_ℓ, Pi.single_apply]
  obtain ⟨y, hy⟩ := s.ker _ hx
  have hxy : x = u y + ∑ k, s.π x k • s.ℓ k := by rw [hy]; abel
  rw [hxy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
  · rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd m i, ?_⟩)
    simp
  · exact Submodule.subset_span ⟨Fin.natAdd a k, by simp⟩

/-- The adapted basis `(u ∘ b, ℓ)` of `M`. -/
def basis {a : ℕ} (b : Basis (Fin a) B N) : Basis (Fin (a + m)) B M :=
  Basis.mk (s.linearIndependent b) (s.span_eq b)

lemma coe_basis {a : ℕ} (b : Basis (Fin a) B N) : ⇑(s.basis b) = Fin.append (u ∘ b) s.ℓ :=
  Basis.coe_mk _ _

lemma basis_castAdd {a : ℕ} (b : Basis (Fin a) B N) (i : Fin a) :
    s.basis b (Fin.castAdd m i) = u (b i) := by
  rw [coe_basis, Fin.append_left]; rfl

lemma basis_natAdd {a : ℕ} (b : Basis (Fin a) B N) (k : Fin m) :
    s.basis b (Fin.natAdd a k) = s.ℓ k := by
  rw [coe_basis, Fin.append_right]

lemma repr_u {a : ℕ} (b : Basis (Fin a) B N) (y : N) :
    (s.basis b).repr (u y) = Finsupp.mapDomain (Fin.castAdd m) (b.repr y) := by
  have : ((s.basis b).repr.toLinearMap ∘ₗ u) =
      (Finsupp.lmapDomain B B (Fin.castAdd m)) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun i => ?_
    simp [← s.basis_castAdd b i, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun this y

lemma repr_u_castAdd {a : ℕ} (b : Basis (Fin a) B N) (y : N) (i : Fin a) :
    (s.basis b).repr (u y) (Fin.castAdd m i) = b.repr y i := by
  rw [repr_u, Finsupp.mapDomain_apply (Fin.castAdd_injective a m)]

lemma repr_natAdd {a : ℕ} (b : Basis (Fin a) B N) (x : M) (k : Fin m) :
    (s.basis b).repr x (Fin.natAdd a k) = s.π x k := by
  conv_rhs => rw [← (s.basis b).sum_repr x]
  rw [map_sum, Finset.sum_apply, Fin.sum_univ_add]
  simp only [map_smul, s.basis_castAdd, s.basis_natAdd, s.π_u, s.π_ℓ,
    Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Pi.zero_apply]
  rw [Finset.sum_ite_eq]; simp

/-- **The block-triangular determinant.** -/
theorem det_append {a : ℕ} (b b' : Basis (Fin a) B N) (ℓ' : Fin m → M) :
    (s.basis b).det (Fin.append (u ∘ b') ℓ') =
      b.det b' * (Matrix.of fun k j => s.π (ℓ' j) k).det := by
  rw [Basis.det_apply, Basis.det_apply,
    ← Matrix.det_reindex_self finSumFinEquiv.symm]
  have : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((s.basis b).toMatrix (Fin.append (u ∘ b') ℓ')) =
      Matrix.fromBlocks (b.toMatrix b')
        (Matrix.of fun i j => (s.basis b).repr (ℓ' j) (Fin.castAdd m i)) 0
        (Matrix.of fun k j => s.π (ℓ' j) k) := by
    ext (i | k) (j | j) <;>
      simp [Matrix.reindex_apply, Basis.toMatrix_apply, Fin.append_left, Fin.append_right,
        repr_u_castAdd, repr_natAdd, s.π_u]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

include s in
lemma finrank_eq [Nontrivial B] {a : ℕ} (b : Basis (Fin a) B N) : finrank B M = a + m := by
  rw [finrank_eq_card_basis (s.basis b), Fintype.card_fin]

end Split

/-! ### Complements of a map of two-term complexes -/

variable {E' F' : Type*} [AddCommGroup E'] [Module B E'] [AddCommGroup F'] [Module B F']

/-- A complement of `(u, v)` compatible with the differential `d : E' → F'`. -/
structure Complement (u : E →ₗ[B] E') (v : F →ₗ[B] F') (d : E' →ₗ[B] F') (m : ℕ) where
  /-- Splitting on the `E` side. -/
  sE : Split u m
  /-- Splitting on the `F` side. -/
  sF : Split v m
  ℓ_eq : ∀ j, sF.ℓ j = d (sE.ℓ j)
  π_d : ∀ x, sF.π (d x) = sE.π x

/-! ### Composition of split inclusions -/

section Comp

variable {M' : Type*} [AddCommGroup M'] [Module B M']

lemma fin_append_zero {m₁ m₂ : ℕ} : Fin.append (0 : Fin m₁ → B) (0 : Fin m₂ → B) = 0 := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

lemma fin_append_single_left {m₁ m₂ : ℕ} (k : Fin m₁) :
    Fin.append (Pi.single k 1 : Fin m₁ → B) (0 : Fin m₂ → B) = Pi.single (Fin.castAdd m₂ k) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [Pi.single_apply, Fin.castAdd_inj]
  · simp only [Fin.append_right, Pi.zero_apply, Pi.single_apply]
    rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega

lemma fin_append_single_right {m₁ m₂ : ℕ} (k : Fin m₂) :
    Fin.append (0 : Fin m₁ → B) (Pi.single k 1 : Fin m₂ → B) = Pi.single (Fin.natAdd m₁ k) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply, Pi.single_apply]
    rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega
  · simp [Pi.single_apply, Fin.natAdd_inj]

lemma fin_append_eq_zero {m₁ m₂ : ℕ} {x : Fin m₁ → B} {y : Fin m₂ → B}
    (h : Fin.append x y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · funext i; have := congrFun h (Fin.castAdd m₂ i); simpa using this
  · funext i; have := congrFun h (Fin.natAdd m₁ i); simpa using this

lemma comp_fin_append {α β : Type*} {m₁ m₂ : ℕ} (φ : α → β) (f : Fin m₁ → α) (g : Fin m₂ → α) :
    φ ∘ Fin.append f g = Fin.append (φ ∘ f) (φ ∘ g) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- Concatenation of coordinate maps. -/
def appendₗ {m₁ m₂ : ℕ} (f : M →ₗ[B] (Fin m₁ → B)) (g : M →ₗ[B] (Fin m₂ → B)) :
    M →ₗ[B] (Fin (m₁ + m₂) → B) where
  toFun x := Fin.append (f x) (g x)
  map_add' x y := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c x := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

@[simp] lemma appendₗ_apply {m₁ m₂ : ℕ} (f : M →ₗ[B] (Fin m₁ → B)) (g : M →ₗ[B] (Fin m₂ → B))
    (x : M) : appendₗ f g x = Fin.append (f x) (g x) := rfl

namespace Split

variable {u : N →ₗ[B] M} {m : ℕ} (s : Split u m)

lemma decomp (x : M) : ∃ y, x = u y + ∑ k, s.π x k • s.ℓ k := by
  have hx : s.π (x - ∑ k, s.π x k • s.ℓ k) = 0 := by
    funext j
    simp [map_sub, map_sum, map_smul, s.π_ℓ, Pi.single_apply]
  obtain ⟨y, hy⟩ := s.ker _ hx
  exact ⟨y, by rw [hy]; abel⟩

/-- The retraction `M → N` killing `ℓ`, attached to a basis of `N`. -/
def retr {a : ℕ} (b : Basis (Fin a) B N) : M →ₗ[B] N :=
  (s.basis b).constr B (Fin.append b 0)

lemma retr_u {a : ℕ} (b : Basis (Fin a) B N) (y : N) : s.retr b (u y) = y := by
  have : s.retr b ∘ₗ u = LinearMap.id := by
    refine b.ext fun i => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, retr]
    rw [← s.basis_castAdd b i, Basis.constr_basis, Fin.append_left]
  exact LinearMap.congr_fun this y

lemma retr_ℓ {a : ℕ} (b : Basis (Fin a) B N) (k : Fin m) : s.retr b (s.ℓ k) = 0 := by
  simp only [retr]
  rw [← s.basis_natAdd b k, Basis.constr_basis, Fin.append_right, Pi.zero_apply]

lemma retr_eq {a : ℕ} (b : Basis (Fin a) B N) (x : M) (y : N)
    (hy : x = u y + ∑ k, s.π x k • s.ℓ k) : s.retr b x = y := by
  rw [hy, map_add, map_sum, s.retr_u]
  simp [s.retr_ℓ]

/-- **Composite splitting** of `u₂ ∘ u₁`. -/
def comp {u₂ : M →ₗ[B] M'} {m₂ : ℕ} (s₂ : Split u₂ m₂) {a : ℕ} (b : Basis (Fin a) B M) :
    Split (u₂ ∘ₗ u) (m + m₂) where
  ℓ := Fin.append (u₂ ∘ s.ℓ) s₂.ℓ
  π := appendₗ (s.π ∘ₗ s₂.retr b) s₂.π
  π_u x := by
    simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, s₂.retr_u, s.π_u, s₂.π_u]
    exact fin_append_zero
  π_ℓ j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, Fin.append_left,
        s₂.retr_u, s.π_ℓ, s₂.π_u]
      exact fin_append_single_left k
    · simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, Fin.append_right,
        s₂.retr_ℓ, map_zero, s₂.π_ℓ]
      exact fin_append_single_right k
  ker x hx := by
    obtain ⟨h1, h2⟩ := fin_append_eq_zero hx
    obtain ⟨y, rfl⟩ := s₂.ker x h2
    simp only [LinearMap.coe_comp, Function.comp_apply, s₂.retr_u] at h1
    obtain ⟨z, rfl⟩ := s.ker y h1
    exact ⟨z, rfl⟩
  inj := s₂.inj.comp s.inj

end Split

variable {E'' F'' : Type*} [AddCommGroup E''] [Module B E''] [AddCommGroup F''] [Module B F'']

/-- **Composite complement** of two composable split inclusions of complexes. -/
def Complement.comp {u₁ : E →ₗ[B] E'} {v₁ : F →ₗ[B] F'} {d₁ : E' →ₗ[B] F'} {m₁ : ℕ}
    {u₂ : E' →ₗ[B] E''} {v₂ : F' →ₗ[B] F''} {d₂ : E'' →ₗ[B] F''} {m₂ : ℕ}
    (C₁ : Complement u₁ v₁ d₁ m₁) (C₂ : Complement u₂ v₂ d₂ m₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d₁ x)) {a a' : ℕ} (bE : Basis (Fin a) B E')
    (bF : Basis (Fin a') B F') : Complement (u₂ ∘ₗ u₁) (v₂ ∘ₗ v₁) d₂ (m₁ + m₂) where
  sE := C₁.sE.comp C₂.sE bE
  sF := C₁.sF.comp C₂.sF bF
  ℓ_eq j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Split.comp, Fin.append_left, Function.comp_apply, C₁.ℓ_eq, hcomm]
    · simp only [Split.comp, Fin.append_right, C₂.ℓ_eq]
  π_d x := by
    simp only [Split.comp, appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, C₂.π_d]
    congr 1
    obtain ⟨y, hy⟩ := C₂.sE.decomp x
    have hE : C₂.sE.retr bE x = y := C₂.sE.retr_eq bE x y hy
    have hdx : d₂ x = v₂ (d₁ y) + ∑ k, C₂.sF.π (d₂ x) k • C₂.sF.ℓ k := by
      conv_lhs => rw [hy]
      simp only [map_add, map_sum, map_smul, hcomm, C₂.π_d, C₂.ℓ_eq]
    rw [hE, C₂.sF.retr_eq bF _ _ hdx, C₁.π_d]

end Comp

variable [Nontrivial B]

/-- The adapted basis, indexed by `Fin (rank)`. -/
def Split.top {u : N →ₗ[B] M} {m : ℕ} (s : Split u m) (b : Basis (Fin (finrank B N)) B N) :
    Basis (Fin (finrank B M)) B M :=
  (s.basis b).reindex (finCongr (s.finrank_eq b).symm)

lemma Split.top_det {u : N →ₗ[B] M} {m : ℕ} (s s' : Split u m)
    (b b' : Basis (Fin (finrank B N)) B N) :
    (s.top b).det (s'.top b') = b.det b' * (Matrix.of fun k j => s.π (s'.ℓ j) k).det := by
  rw [Split.top, Basis.det_reindex]
  have : (⇑(s'.top b') ∘ finCongr (s.finrank_eq b).symm) = Fin.append (u ∘ b') s'.ℓ := by
    funext i
    simp only [Split.top, Function.comp_apply, Basis.reindex_apply, finCongr_symm,
      finCongr_apply, ← Split.coe_basis]
    rfl
  rw [this, Split.det_append]

variable {u : E →ₗ[B] E'} {v : F →ₗ[B] F'} {d : E' →ₗ[B] F'} {m m' : ℕ}

/-- **Adapted generators transform like generators.** -/
theorem Complement.gen_top (C : Complement u v d m) (C' : Complement u v d m')
    (eb eb' : Basis (Fin (finrank B E)) B E) (fb fb' : Basis (Fin (finrank B F)) B F) :
    gen (C'.sE.top eb') (C'.sF.top fb') =
      (fb.det fb' * eb'.det eb) • gen (C.sE.top eb) (C.sF.top fb) := by
  obtain rfl : m = m' := by
    have h1 := C.sE.finrank_eq eb
    have h2 := C'.sE.finrank_eq eb
    omega
  rw [gen_change (C.sE.top eb) (C'.sE.top eb') (C.sF.top fb) (C'.sF.top fb')]
  congr 1
  set Y := (Matrix.of fun k j => C.sE.π (C'.sE.ℓ j) k).det
  have hE := Split.top_det C.sE C'.sE eb eb'
  have hF := Split.top_det C.sF C'.sF fb fb'
  have hY : (Matrix.of fun k j => C.sF.π (C'.sF.ℓ j) k).det = Y := by
    congr 1; ext k j; simp [C'.ℓ_eq, C.π_d]
  rw [hY] at hF
  rw [hF]
  have u1 := Basis_det_mul_det (C.sE.top eb) (C'.sE.top eb')
  have u2 := Basis_det_mul_det eb eb'
  rw [hE] at u1
  linear_combination (fb.det fb' * eb'.det eb) * u1 - (fb.det fb' * Y *
    (C'.sE.top eb').det (C.sE.top eb)) * u2

variable [Module.Free B E] [Module.Finite B E] [Module.Free B F] [Module.Finite B F]

/-- `(u, v, d)` admits a complement. -/
def HasComplement (u : E →ₗ[B] E') (v : F →ₗ[B] F') (d : E' →ₗ[B] F') : Prop :=
  ∃ m, Nonempty (Complement u v d m)

/-- **The comparison map** `DetLine E F → DetLine E' F'` of a split inclusion. -/
def iota (h : HasComplement u v d) : DetLine B E F →ₗ[B] DetLine B E' F' :=
  let C := h.choose_spec.some
  let eb := Module.finBasis B E
  let fb := Module.finBasis B F
  LinearMap.smulRight (coeff eb fb) (gen (C.sE.top eb) (C.sF.top fb))

/-- **`iota` is independent of every choice**: for every complement and all bases it sends the
generator `gen eb fb` to the adapted generator. -/
theorem iota_gen (h : HasComplement u v d) (C : Complement u v d m)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iota h (gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) := by
  simp only [iota, LinearMap.smulRight_apply, coeff_apply, gen_apply,
    AlternatingMap.smul_apply, smul_eq_mul]
  rw [Complement.gen_top h.choose_spec.some C (Module.finBasis B E) eb (Module.finBasis B F) fb]


/-- The inverse comparison map. -/
def iotaInv (h : HasComplement u v d) : DetLine B E' F' →ₗ[B] DetLine B E F :=
  let C := h.choose_spec.some
  let eb := Module.finBasis B E
  let fb := Module.finBasis B F
  LinearMap.smulRight (coeff (C.sE.top eb) (C.sF.top fb)) (gen eb fb)

/-- **The comparison isomorphism** `DetLine E F ≃ DetLine E' F'`. -/
def iotaEquiv (h : HasComplement u v d) : DetLine B E F ≃ₗ[B] DetLine B E' F' :=
  LinearEquiv.ofLinear (iota h) (iotaInv h)
    ((genBasis (h.choose_spec.some.sE.top (Module.finBasis B E))
        (h.choose_spec.some.sF.top (Module.finBasis B F))).ext fun i => by
      simp only [genBasis_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      simp only [iotaInv, LinearMap.smulRight_apply]
      rw [coeff_gen, one_smul]
      exact iota_gen h _ _ _)
    ((genBasis (Module.finBasis B E) (Module.finBasis B F)).ext fun i => by
      simp only [genBasis_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [iota_gen h h.choose_spec.some]
      simp only [iotaInv, LinearMap.smulRight_apply]
      rw [coeff_gen, one_smul])

@[simp] lemma iotaEquiv_apply (h : HasComplement u v d) (φ : DetLine B E F) :
    iotaEquiv h φ = iota h φ := rfl

theorem iotaEquiv_gen (h : HasComplement u v d) (C : Complement u v d m)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iotaEquiv h (gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) := iota_gen h C eb fb


/-- `iota` depends only on the maps. -/
theorem iota_congr {u u' : E →ₗ[B] E'} {v v' : F →ₗ[B] F'} (hu : u = u') (hv : v = v')
    (h : HasComplement u v d) (h' : HasComplement u' v' d) : iota h = iota h' := by
  subst hu hv; rfl

lemma iotaEquiv_congr {u u' : E →ₗ[B] E'} {v v' : F →ₗ[B] F'} (hu : u = u') (hv : v = v')
    (h : HasComplement u v d) (h' : HasComplement u' v' d) : iotaEquiv h = iotaEquiv h' := by
  subst hu hv; rfl

/-! ### Transitivity -/

lemma fin_append_append_cast {α : Type*} {a m₁ m₂ c' c'' : ℕ} (f : Fin a → α) (g : Fin m₁ → α)
    (k : Fin m₂ → α) (e₁ : c' = a + m₁) (e₂ : c'' = c' + m₂) (e₃ : c'' = a + (m₁ + m₂))
    (i : Fin c'') :
    Fin.append (Fin.append f g ∘ Fin.cast e₁) k (Fin.cast e₂ i) =
      Fin.append f (Fin.append g k) (Fin.cast e₃ i) := by
  subst e₁ e₂
  rw [show ∀ h : a + m₁ = a + m₁, (Fin.append f g ∘ Fin.cast h) = Fin.append f g from
    fun h => funext fun j => by simp, Fin.cast_eq_self, Fin.append_assoc]
  rfl

lemma Split.top_apply {u : N →ₗ[B] M} {m : ℕ} (s : Split u m)
    (b : Basis (Fin (finrank B N)) B N) (i : Fin (finrank B M)) :
    s.top b i = Fin.append (u ∘ b) s.ℓ (Fin.cast (s.finrank_eq b) i) := by
  simp only [Split.top, Basis.reindex_apply, finCongr_symm, finCongr_apply, ← Split.coe_basis]

lemma Split.top_comp {M' : Type*} [AddCommGroup M'] [Module B M'] {u : N →ₗ[B] M} {m : ℕ}
    (s : Split u m) {u₂ : M →ₗ[B] M'} {m₂ : ℕ} (s₂ : Split u₂ m₂) {a : ℕ} (b' : Basis (Fin a) B M)
    (b : Basis (Fin (finrank B N)) B N) :
    (s.comp s₂ b').top b = s₂.top (s.top b) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [Split.top_apply, Split.top_apply]
  have hfun : (⇑u₂ ∘ ⇑(s.top b)) =
      Fin.append (⇑u₂ ∘ ⇑u ∘ ⇑b) (⇑u₂ ∘ s.ℓ) ∘ Fin.cast (s.finrank_eq b) := by
    funext j
    simp only [Function.comp_apply, Split.top_apply]
    rw [← Function.comp_apply (f := ⇑u₂), comp_fin_append]
  rw [hfun, fin_append_append_cast _ _ _ _ _ ((s.comp s₂ b').finrank_eq b)]
  rfl

variable {E'' F'' : Type*} [AddCommGroup E''] [Module B E''] [AddCommGroup F''] [Module B F'']
  [Module.Free B E'] [Module.Finite B E'] [Module.Free B F'] [Module.Finite B F']

/-- Composable split inclusions compose. -/
theorem HasComplement.comp {u₂ : E' →ₗ[B] E''} {v₂ : F' →ₗ[B] F''} {d' : E' →ₗ[B] F'}
    {d₂ : E'' →ₗ[B] F''} (h₁ : HasComplement u v d') (h₂ : HasComplement u₂ v₂ d₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d' x)) :
    HasComplement (u₂ ∘ₗ u) (v₂ ∘ₗ v) d₂ := by
  obtain ⟨m₁, ⟨C₁⟩⟩ := h₁
  obtain ⟨m₂, ⟨C₂⟩⟩ := h₂
  exact ⟨m₁ + m₂, ⟨C₁.comp C₂ hcomm (Module.finBasis B E') (Module.finBasis B F')⟩⟩

/-- **Transitivity**: the comparison isomorphism of a composite of split inclusions is the
composite of the comparison isomorphisms. -/
theorem iota_comp {u₂ : E' →ₗ[B] E''} {v₂ : F' →ₗ[B] F''} {d' : E' →ₗ[B] F'}
    {d₂ : E'' →ₗ[B] F''} (h₁ : HasComplement u v d') (h₂ : HasComplement u₂ v₂ d₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d' x)) (h₁₂ : HasComplement (u₂ ∘ₗ u) (v₂ ∘ₗ v) d₂) :
    iota h₁₂ = iota h₂ ∘ₗ iota h₁ := by
  obtain ⟨m₁, ⟨C₁⟩⟩ := id h₁
  obtain ⟨m₂, ⟨C₂⟩⟩ := id h₂
  let eb := Module.finBasis B E
  let fb := Module.finBasis B F
  refine (genBasis eb fb).ext fun i => ?_
  simp only [genBasis_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [iota_gen h₁ C₁, iota_gen h₂ C₂,
    iota_gen h₁₂ (C₁.comp C₂ hcomm (C₁.sE.top eb) (C₁.sF.top fb))]
  simp only [Complement.comp]
  rw [Split.top_comp, Split.top_comp]

end ArithCoh.Infrastructure
