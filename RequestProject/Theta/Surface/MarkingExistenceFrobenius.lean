module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# T6 step L4: the Frobenius normal form of unimodular alternating ℤ-forms

Mathlib-only. THETA_PACKAGE_PLAN.md §"T6 route", step L4.

* `IsSymplecticFamily B e f`: `B eᵢ eⱼ = 0`, `B fᵢ fⱼ = 0`, `B eᵢ fⱼ = δᵢⱼ`.
* `exists_symplecticFamily`: for a finite free ℤ-module `N` with an alternating bilinear form
  `B` such that `B : N → N^*` is surjective (unimodular), there are `e f : Fin m → N` forming a
  symplectic family whose span is `⊤`. Proof by strong induction on the rank: pick `u, v` with
  `B u v = 1` and split `N ≅ ℤ² × W` with `W = ker (B u) ⊓ ker (B v)`.
* `IsSymplecticFamily.linearIndependent`: a symplectic family is linearly independent.
* **`exists_symplectic_congr`** (matrix form): for an alternating `K : Matrix ι ι ℤ` with unit
  determinant and `ι ≃ κ ⊕ κ`, there is `T : Matrix ι (κ ⊕ κ) ℤ` with `Tᵀ * K * T = -J κ ℤ`
  (`-J` is the matrix of the standard pairing `Σᵢ (u (inl i) v (inr i) − u (inr i) v (inl i))`).
-/

@[expose] public noncomputable section

open Matrix Module

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Frobenius

universe u v

section Module

variable {N : Type u} [AddCommGroup N]

/-- A symplectic family for `B`. -/
def IsSymplecticFamily (B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) {m : ℕ} (e f : Fin m → N) : Prop :=
  (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (f i) (f j) = 0) ∧
    ∀ i j, B (e i) (f j) = if i = j then 1 else 0

theorem antisymm_of_alt {B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} (halt : ∀ x, B x x = 0) (x y : N) :
    B y x = -B x y := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y] at h
  linarith

theorem IsSymplecticFamily.linearIndependent {B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    (halt : ∀ x, B x x = 0) {m : ℕ} {e f : Fin m → N} (h : IsSymplecticFamily B e f) :
    LinearIndependent ℤ (Sum.elim e f) := by
  obtain ⟨he, hf, hef⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ y : N, ∑ x, g x * B (Sum.elim e f x) y = 0 := by
    intro y
    have := congrArg (fun z => B z y) hg
    simpa [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] using this
  rintro (i | i)
  · have := key (f i)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hef, hf, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    exact this
  · have := key (e i)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he, mul_zero,
      Finset.sum_const_zero, zero_add] at this
    have h2 : ∀ j, B (f j) (e i) = -(if i = j then 1 else 0) := fun j => by
      rw [antisymm_of_alt halt, hef]
    simp only [h2, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_eq_zero] at this
    exact this

/-- The induction behind `exists_symplecticFamily`. -/
theorem exists_symplecticFamily_aux (n : ℕ) : ∀ (N : Type u) [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N], finrank ℤ N = n →
    ∀ B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ, (∀ x, B x x = 0) → Function.Surjective B →
    ∃ m, ∃ e f : Fin m → N, IsSymplecticFamily B e f ∧
      Submodule.span ℤ (Set.range (Sum.elim e f)) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N _ _ _ hn B halt hsurj
  by_cases hN : Subsingleton N
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
  rw [not_subsingleton_iff_nontrivial] at hN
  have hanti := antisymm_of_alt halt
  obtain ⟨u, v, huv⟩ : ∃ u v, B u v = 1 := by
    let b := Module.Free.chooseBasis ℤ N
    obtain ⟨i⟩ := b.index_nonempty
    obtain ⟨u, hu⟩ := hsurj (b.coord i)
    exact ⟨u, b i, by rw [hu]; simp⟩
  have hvu : B v u = -1 := by rw [hanti, huv]
  -- the complement
  set W : Submodule ℤ N := LinearMap.ker (B u) ⊓ LinearMap.ker (B v) with hWdef
  have memW : ∀ w : N, w ∈ W ↔ B u w = 0 ∧ B v w = 0 := fun w => by
    simp [W, Submodule.mem_inf, LinearMap.mem_ker]
  set π : N →ₗ[ℤ] N := LinearMap.id - (B u).smulRight v + (B v).smulRight u with hπdef
  have hπ : ∀ y, π y = y - B u y • v + B v y • u := fun y => by simp [π]
  have hπW : ∀ y, π y ∈ W := fun y => by
    rw [memW, hπ]
    simp only [map_add, map_sub, map_zsmul, halt, huv, hvu, smul_eq_mul]
    constructor <;> ring
  have hπfix : ∀ w ∈ W, π w = w := fun w hw => by
    rw [memW] at hw
    rw [hπ, hw.1, hw.2, zero_smul, zero_smul, sub_zero, add_zero]
  set πW : N →ₗ[ℤ] W := LinearMap.codRestrict W π hπW
  have hπWs : Function.Surjective πW := fun w =>
    ⟨w, Subtype.ext (hπfix w w.2)⟩
  have hdecomp : ∀ y, y = π y + B u y • v - B v y • u := fun y => by rw [hπ]; abel
  -- `W` is finite and free
  haveI : Module.Finite ℤ W := Module.Finite.of_surjective πW hπWs
  haveI : Module.Free ℤ W :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ N) W).2
  -- `N ≅ (ℤ × ℤ) × W`
  let F : N →ₗ[ℤ] (ℤ × ℤ) × W := ((B u).prod (B v)).prod πW
  let G : (ℤ × ℤ) × W →ₗ[ℤ] N :=
    W.subtype ∘ₗ LinearMap.snd ℤ (ℤ × ℤ) W +
      (LinearMap.toSpanSingleton ℤ N v) ∘ₗ (LinearMap.fst ℤ ℤ ℤ) ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) W -
      (LinearMap.toSpanSingleton ℤ N u) ∘ₗ (LinearMap.snd ℤ ℤ ℤ) ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) W
  have hG : ∀ a c (w : W), G ((a, c), w) = (w : N) + a • v - c • u := fun a c w => by
    simp [G]
  have hπu : π u = 0 := by rw [hπ, halt, hvu]; simp
  have hπv : π v = 0 := by rw [hπ, huv, halt]; simp
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨a, c⟩, w⟩ := x
    have hw := (memW w).1 w.2
    have hw' : π w = w := hπfix w w.2
    change F (G ((a, c), w)) = ((a, c), w)
    rw [hG]
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · simp [F, hw.1, hw.2, huv, hvu, halt]
    · simp [F, hw.1, hw.2, huv, hvu, halt]
    · change π ((w : N) + a • v - c • u) = w
      rw [map_sub, map_add, map_zsmul, map_zsmul, hw', hπu, hπv, smul_zero, smul_zero,
        add_zero, sub_zero]
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    change G ((B u y, B v y), πW y) = y
    rw [hG]
    exact (hdecomp y).symm
  let E : N ≃ₗ[ℤ] (ℤ × ℤ) × W := LinearEquiv.ofLinear F G hFG hGF
  have hrank : finrank ℤ N = 2 + finrank ℤ W := by
    rw [E.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  -- the restricted form
  let BW : W →ₗ[ℤ] W →ₗ[ℤ] ℤ := B.compl₁₂ W.subtype W.subtype
  have hBW : ∀ w w' : W, BW w w' = B w w' := fun _ _ => rfl
  have haltW : ∀ w, BW w w = 0 := fun w => halt w
  have hsurjW : Function.Surjective BW := by
    intro φ
    obtain ⟨y, hy⟩ := hsurj (φ ∘ₗ πW)
    refine ⟨πW y, LinearMap.ext fun w => ?_⟩
    have hw := (memW w).1 w.2
    rw [hBW]
    change B (π y) w = φ w
    rw [hπ, map_add, map_sub, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hw.1, hw.2, smul_zero, smul_zero, sub_zero,
      add_zero, hy]
    change φ (πW w) = φ w
    congr 1
    exact Subtype.ext (hπfix w w.2)
  obtain ⟨m, e', f', ⟨he', hf', hef'⟩, hspan'⟩ :=
    ih (finrank ℤ W) (by omega) W rfl BW haltW hsurjW
  -- assemble
  have hWu : ∀ w : W, B u w = 0 := fun w => ((memW w).1 w.2).1
  have hWv : ∀ w : W, B v w = 0 := fun w => ((memW w).1 w.2).2
  have hWu' : ∀ w : W, B w u = 0 := fun w => by rw [hanti, hWu, neg_zero]
  have hWv' : ∀ w : W, B w v = 0 := fun w => by rw [hanti, hWv, neg_zero]
  refine ⟨m + 1, Fin.cons u fun i => (e' i : N), Fin.cons v fun i => (f' i : N), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ, halt, hWu, hWu']
    exact he' i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ, halt, hWv, hWv']
    exact hf' i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Fin.cons_zero, Fin.cons_succ, huv, hWu, hWv', if_true,
        (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, if_false, Fin.succ_inj]
    exact hef' i j
  · refine eq_top_iff.2 fun y _ => ?_
    set s := Set.range (Sum.elim (Fin.cons u fun i => (e' i : N) : Fin (m + 1) → N)
      (Fin.cons v fun i => (f' i : N)))
    have hu : u ∈ Submodule.span ℤ s :=
      Submodule.subset_span ⟨Sum.inl 0, by simp⟩
    have hv : v ∈ Submodule.span ℤ s :=
      Submodule.subset_span ⟨Sum.inr 0, by simp⟩
    have hW : ∀ w : W, (w : N) ∈ Submodule.span ℤ s := by
      intro w
      have hw : w ∈ Submodule.span ℤ (Set.range (Sum.elim e' f')) := by
        rw [hspan']; trivial
      have h2 := Submodule.mem_map_of_mem (f := W.subtype) hw
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨x | x, rfl⟩, rfl⟩
      · exact ⟨Sum.inl x.succ, by simp⟩
      · exact ⟨Sum.inr x.succ, by simp⟩
    rw [hdecomp y]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hW (πW y))
      (Submodule.smul_mem _ _ hv)) (Submodule.smul_mem _ _ hu)

/-- **Frobenius normal form (module form).** -/
theorem exists_symplecticFamily [Module.Free ℤ N] [Module.Finite ℤ N]
    (B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) (halt : ∀ x, B x x = 0) (hsurj : Function.Surjective B) :
    ∃ m, ∃ e f : Fin m → N, IsSymplecticFamily B e f ∧
      Submodule.span ℤ (Set.range (Sum.elim e f)) = ⊤ :=
  exists_symplecticFamily_aux _ N rfl B halt hsurj

end Module

/-! ### Matrix form -/

section Matrix

variable {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem dotProduct_mulVec_self_of_antisymm {K : Matrix ι ι ℤ} (hK : Kᵀ = -K) (x : ι → ℤ) :
    x ⬝ᵥ (K *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (K *ᵥ x) = -(x ⬝ᵥ (K *ᵥ x)) := by
    calc x ⬝ᵥ (K *ᵥ x) = (x ᵥ* K) ⬝ᵥ x := dotProduct_mulVec x K x
      _ = (Kᵀ *ᵥ x) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = -(x ⬝ᵥ (K *ᵥ x)) := by rw [hK, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- The bilinear form `(u, v) ↦ uᵀ K v` on `ι → ℤ`. -/
def matForm (K : Matrix ι ι ℤ) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℤ := Matrix.toLinearMap₂' ℤ K

theorem matForm_apply (K : Matrix ι ι ℤ) (u v : ι → ℤ) : matForm K u v = u ⬝ᵥ (K *ᵥ v) :=
  Matrix.toLinearMap₂'_apply' K u v

theorem matForm_surjective {K : Matrix ι ι ℤ} (hdet : IsUnit K.det) :
    Function.Surjective (matForm K) := by
  intro φ
  let w : ι → ℤ := fun r => φ (Pi.single r 1)
  have hdetT : IsUnit Kᵀ.det := by rwa [det_transpose]
  refine ⟨(Kᵀ)⁻¹ *ᵥ w, (Pi.basisFun ℤ ι).ext fun r => ?_⟩
  rw [Pi.basisFun_apply, matForm_apply, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, mul_nonsing_inv _ hdetT, one_mulVec, dotProduct_single, mul_one]

/-- **Frobenius normal form (matrix form).** An alternating integral matrix with unit
determinant is congruent over `ℤ` to the standard symplectic matrix `-J`. -/
theorem exists_symplectic_congr (K : Matrix ι ι ℤ) (hK : Kᵀ = -K) (hdet : IsUnit K.det)
    (eι : ι ≃ κ ⊕ κ) : ∃ T : Matrix ι (κ ⊕ κ) ℤ, Tᵀ * K * T = -J κ ℤ := by
  set B := matForm K
  have halt : ∀ x, B x x = 0 := fun x => by
    rw [matForm_apply]; exact dotProduct_mulVec_self_of_antisymm hK x
  obtain ⟨m, e, f, hfam, hspan⟩ :=
    exists_symplecticFamily B halt (matForm_surjective hdet)
  have hli := hfam.linearIndependent halt
  let bas : Basis (Fin m ⊕ Fin m) ℤ (ι → ℤ) := Basis.mk hli (by rw [hspan])
  have hcard : Fintype.card (Fin m ⊕ Fin m) = Fintype.card ι := by
    rw [← finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  have hcardκ : Fintype.card ι = Fintype.card (κ ⊕ κ) := Fintype.card_congr eι
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard hcardκ
  let σ : Fin m ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let col : κ ⊕ κ → ι → ℤ := fun x => Sum.elim e f (Sum.map σ.symm σ.symm x)
  refine ⟨Matrix.of fun r x => col x r, ?_⟩
  obtain ⟨he, hf, hef⟩ := hfam
  have hG : ∀ x y, ((Matrix.of fun r x => col x r)ᵀ * K * Matrix.of fun r x => col x r) x y =
      B (col x) (col y) := by
    intro x y
    rw [matForm_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  ext x y
  rw [hG]
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [col, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, he, hf, hef, J,
      Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, neg_zero,
      neg_neg, Matrix.one_apply, σ.symm.injective.eq_iff]
  rw [antisymm_of_alt halt, hef]
  simp only [σ.symm.injective.eq_iff, @eq_comm _ j i]

end Matrix

end ArithCoh.Theta.Frobenius
