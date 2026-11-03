import RequestProject.Deligne.ProjDet
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Multiplicativity of `det` on short exact sequences

Deligne §1.1 (D1), over an arbitrary commutative ring `R`. Let `0 → A → B → C → 0` be exact
(`i`, `π`) with `A` finite projective of constant rank `a`.
* `wedge`: the product `⋀^p B × ⋀^q B → ⋀^{p+q} B`, with `wedge_ιMulti`.
* `detMul σ : ⋀^a A ⊗ ⋀^c C → ⋀^{a+c} B`, `α ⊗ γ ↦ (⋀i)α ∧ (⋀σ)γ`, for a section `σ` of `π`.
* **`detMul_indep`**: it does not depend on the section `σ`. The proof uses
  `x ∧ i(z) = 0` for `x ∈ ⋀^a A` (`wedge_i_eq_zero`), which holds because `⋀^{a+1} A = 0`
  (`subsingleton_exteriorPower_of_lt`), together with the anticommutation of degree-one elements.
-/

noncomputable section

open TensorProduct exteriorPower Module ExteriorAlgebra

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### The wedge product -/

section Wedge

variable {B : Type*} [AddCommGroup B] [Module R B]

lemma mul_mem_exteriorPower {p q : ℕ} (x : ⋀[R]^p B) (y : ⋀[R]^q B) :
    (x : ExteriorAlgebra R B) * y ∈ ⋀[R]^(p + q) B := by
  rw [exteriorPower, pow_add]
  exact Submodule.mul_mem_mul x.2 y.2

/-- **The wedge product** `⋀^p B × ⋀^q B → ⋀^{p+q} B`. -/
def wedge (p q : ℕ) : ⋀[R]^p B →ₗ[R] ⋀[R]^q B →ₗ[R] ⋀[R]^(p + q) B :=
  LinearMap.mk₂ R (fun x y => ⟨(x : ExteriorAlgebra R B) * y, mul_mem_exteriorPower x y⟩)
    (fun x x' y => Subtype.ext (add_mul _ _ _))
    (fun c x y => Subtype.ext (smul_mul_assoc _ _ _))
    (fun x y y' => Subtype.ext (mul_add _ _ _))
    (fun c x y => Subtype.ext (mul_smul_comm _ _ _))

@[simp] lemma wedge_coe {p q : ℕ} (x : ⋀[R]^p B) (y : ⋀[R]^q B) :
    ((wedge p q x y : ⋀[R]^(p + q) B) : ExteriorAlgebra R B) = (x : ExteriorAlgebra R B) * y := rfl

lemma wedge_ιMulti {p q : ℕ} (u : Fin p → B) (v : Fin q → B) :
    wedge p q (exteriorPower.ιMulti R p u) (exteriorPower.ιMulti R q v) = exteriorPower.ιMulti R (p + q) (Fin.append u v) := by
  apply Subtype.ext
  rw [wedge_coe, ιMulti_apply_coe, ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, ← List.prod_append,
    ← List.ofFn_fin_append]
  congr 2
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- Degree-one elements anticommute past a product of `k` of them. -/
lemma prod_mul_ι (l : List B) (w : B) :
    (l.map (ι R)).prod * ι R w = (-1 : R) ^ l.length • (ι R w * (l.map (ι R)).prod) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
      show ι R v * ι R w = -(ι R w * ι R v) from eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w),
      neg_mul, mul_assoc, List.length_cons, pow_succ, mul_comm, mul_smul, neg_one_smul]
    simp

end Wedge

/-! ### Independence of the section -/

section Exact

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (π : B →ₗ[R] C)

/-- If `x ∧ i(z) = 0` for all `z`, then `x ∧ Y ∧ i(z) = 0` for any product `Y` of degree-one
elements, and so `x ∧ ∏ (vⱼ + i tⱼ) = x ∧ ∏ vⱼ`. -/
lemma mul_prod_add_i (x : ExteriorAlgebra R B) (hx : ∀ z, x * ι R (i z) = 0) :
    ∀ (l : List B) (vs : List B) (ts : List A), vs.length = ts.length →
      x * (l.map (ι R)).prod * ((List.zipWith (fun v t => ι R v + ι R (i t)) vs ts).prod) =
        x * (l.map (ι R)).prod * (vs.map (ι R)).prod := by
  intro l vs
  induction vs generalizing l with
  | nil => intro ts h; cases ts <;> simp_all
  | cons v vs ih =>
    intro ts h
    cases ts with
    | nil => simp at h
    | cons t ts =>
      simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons]
      have h0 : x * (l.map (ι R)).prod * ι R (i t) = 0 := by
        rw [mul_assoc, prod_mul_ι, mul_smul_comm, ← mul_assoc, hx, zero_mul, smul_zero]
      have h1 : x * (l.map (ι R)).prod * (ι R (i t) *
          (List.zipWith (fun v t => ι R v + ι R (i t)) vs ts).prod) = 0 := by
        rw [← mul_assoc, h0, zero_mul]
      rw [add_mul, mul_add, h1, add_zero]
      have := ih (l ++ [v]) ts (by simpa using h)
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one] at this
      simp only [mul_assoc] at this ⊢
      exact this

/-- `⋀` is compatible with the wedge product. -/
lemma map_wedge {p q : ℕ} (f : A →ₗ[R] B) (x : ⋀[R]^p A) (y : ⋀[R]^q A) :
    map (p + q) f (wedge p q x y) = wedge p q (map p f x) (map q f y) := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R p)) := by rw [ιMulti_span]; trivial
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R q)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [wedge_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, wedge_ιMulti]
      congr 1
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
    | zero => simp
    | add y y' _ _ h h' => simp only [map_add, h, h']
    | smul c y _ h => simp only [map_smul, h]
  | zero => simp
  | add x x' _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | smul c x _ h => simp only [map_smul, LinearMap.smul_apply, h]

variable [Module.Finite R A] [Module.Projective R A]

/-- **`x ∧ i(z) = 0` for `x ∈ ⋀^{rk A} A`**, because `⋀^{rk A + 1} A = 0`. -/
lemma wedge_i_eq_zero {a : ℕ} (hA : HasRank (R := R) A a) (α : ⋀[R]^a A) (z : A) :
    ((map a i α : ⋀[R]^a B) : ExteriorAlgebra R B) * ι R (i z) = 0 := by
  have hs := subsingleton_exteriorPower_of_lt A hA (show a < a + 1 by omega)
  have h1 : ι R (i z) = ((map 1 i (exteriorPower.ιMulti R 1 ![z]) : ⋀[R]^1 B) : ExteriorAlgebra R B) := by
    rw [exteriorPower.map_apply_ιMulti, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]; simp
  rw [h1, ← wedge_coe, ← map_wedge, Subsingleton.elim (wedge a 1 α (exteriorPower.ιMulti R 1 ![z])) 0, map_zero]
  rfl

/-- **The multiplication map** `⋀^a A ⊗ ⋀^c C → ⋀^{a+c} B`, `α ⊗ γ ↦ (⋀i)α ∧ (⋀σ)γ`. -/
def detMul (a c : ℕ) (σ : C →ₗ[R] B) : ⋀[R]^a A ⊗[R] ⋀[R]^c C →ₗ[R] ⋀[R]^(a + c) B :=
  TensorProduct.lift ((wedge a c).compl₁₂ (map a i) (map c σ))

omit [Module.Finite R A] [Module.Projective R A] in
@[simp] lemma detMul_tmul (a c : ℕ) (σ : C →ₗ[R] B) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    detMul i a c σ (α ⊗ₜ γ) = wedge a c (map a i α) (map c σ γ) := rfl

/-- **The key vanishing argument.** If `g, g' : C → B` differ by values in `i(A)`, then for
`α ∈ ⋀^{rk A} A` one has `(⋀i)α ∧ (⋀g')γ = (⋀i)α ∧ (⋀g)γ`. -/
theorem wedge_map_indep {a c : ℕ} (hA : HasRank (R := R) A a) (g g' : C →ₗ[R] B)
    (hg : ∀ v, ∃ t, g' v = g v + i t) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    wedge a c (map a i α) (map c g' γ) = wedge a c (map a i α) (map c g γ) := by
  have hγ : γ ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R c)) := by
    rw [ιMulti_span]; trivial
  induction hγ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    choose t ht using hg
    apply Subtype.ext
    rw [wedge_coe, wedge_coe, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
    have hl : (List.ofFn fun j => ι R ((g' ∘ v) j)) =
        List.zipWith (fun x y => ι R x + ι R (i y)) (List.ofFn (g ∘ v)) (List.ofFn (t ∘ v)) := by
      apply List.ext_get <;> simp [ht]
    have := mul_prod_add_i i _ (wedge_i_eq_zero i hA α) [] (List.ofFn (g ∘ v)) (List.ofFn (t ∘ v))
      (by simp)
    simp only [List.map_nil, List.prod_nil, mul_one] at this
    rw [hl, this, List.map_ofFn]
    rfl
  | zero => simp
  | add y y' _ _ h h' => simp only [map_add, h, h']
  | smul r y _ h => simp only [map_smul, h]

/-- **`detMul` does not depend on the section**: for any two sections `σ, σ'` of `π`
(with `0 → A → B → C → 0` exact), `detMul σ = detMul σ'`. -/
theorem detMul_indep {a c : ℕ} (hA : HasRank (R := R) A a) (hex : Function.Exact i π)
    (σ σ' : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (hσ' : π ∘ₗ σ' = LinearMap.id) :
    detMul i a c σ = detMul i a c σ' := by
  have hdiff : ∀ v, ∃ t, σ' v = σ v + i t := by
    intro v
    have : π (σ' v - σ v) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hσ, hσ', sub_self]
    obtain ⟨t, ht⟩ := (hex _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  refine TensorProduct.ext' fun α γ => ?_
  rw [detMul_tmul, detMul_tmul, wedge_map_indep i hA σ σ' hdiff]

omit [Module.Finite R A] [Module.Projective R A] in
/-- Anticommutation of a degree-one element past `ιMulti` of degree `k`. -/
lemma ι_mul_ιMulti {k : ℕ} (w : B) (f : Fin k → B) :
    ι R w * ExteriorAlgebra.ιMulti R k f = (-1 : R) ^ k • (ExteriorAlgebra.ιMulti R k f * ι R w) := by
  have := prod_mul_ι (R := R) (List.ofFn f) w
  rw [List.map_ofFn, List.length_ofFn] at this
  simp only [Function.comp_def] at this
  rw [ExteriorAlgebra.ιMulti_apply, this, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

end Exact

/-! ### Bijectivity -/

/-- A surjection between finite projective modules of the same rank function is bijective. -/
theorem bijective_of_surjective_of_rankAtStalk {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (h : rankAtStalk (R := R) M = rankAtStalk (R := R) N) : Function.Bijective f := by
  refine ⟨?_, hf⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f LinearMap.id hf
  let e := ((LinearMap.exact_subtype_ker_map f).splitSurjectiveEquiv
    (Submodule.injective_subtype _) ⟨l, hl⟩).1
  have hr : (LinearMap.fst R _ N ∘ₗ e.toLinearMap) ∘ₗ (e.symm.toLinearMap ∘ₗ LinearMap.inl R _ N)
      = LinearMap.id := by ext x; simp
  haveI : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective (LinearMap.fst R _ N ∘ₗ e.toLinearMap)
      (fun x => ⟨e.symm (x, 0), by simp⟩)
  haveI : Module.Flat R (LinearMap.ker f) := Module.Flat.of_retract _ _ hr
  have h1 := rankAtStalk_eq_of_equiv e
  rw [rankAtStalk_prod, h] at h1
  have h0 : rankAtStalk (R := R) (LinearMap.ker f) = 0 := by
    funext p
    have := congr_fun h1 p
    simp only [Pi.add_apply] at this
    simp only [Pi.zero_apply]
    omega
  haveI := rankAtStalk_eq_zero_iff_subsingleton.mp h0
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_subsingleton

section Surj

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (σ : C →ₗ[R] B)

/-- Span of the products `ιMulti(i ∘ u) * ιMulti(σ ∘ w)` of total degree `m`. -/
def mixedSpan (m : ℕ) : Submodule R (ExteriorAlgebra R B) :=
  Submodule.span R {y | ∃ k l : ℕ, k + l = m ∧ ∃ (u : Fin k → A) (w : Fin l → C),
    y = ExteriorAlgebra.ιMulti R k (i ∘ u) * ExteriorAlgebra.ιMulti R l (σ ∘ w)}

lemma gen_mem_mixedSpan {k l m : ℕ} (hkl : k + l = m) (u : Fin k → A) (w : Fin l → C) :
    ExteriorAlgebra.ιMulti R k (i ∘ u) * ExteriorAlgebra.ιMulti R l (σ ∘ w) ∈ mixedSpan i σ m :=
  Submodule.subset_span ⟨k, l, hkl, u, w, rfl⟩

lemma ι_mul_mem_mixedSpan (hB : ∀ b : B, ∃ x v, b = i x + σ v) {m : ℕ} (b : B)
    {y : ExteriorAlgebra R B} (hy : y ∈ mixedSpan i σ m) : ι R b * y ∈ mixedSpan i σ (m + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, l, hkl, u, w, rfl⟩ := hy
    obtain ⟨x, v, rfl⟩ := hB b
    rw [map_add, add_mul]
    have e1 : ι R (i x) * (ExteriorAlgebra.ιMulti R k (i ∘ u) * ExteriorAlgebra.ιMulti R l (σ ∘ w))
        = ExteriorAlgebra.ιMulti R (k + 1) (i ∘ Fin.cons x u) * ExteriorAlgebra.ιMulti R l (σ ∘ w) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc]
      congr 3
    have e2 : ι R (σ v) * (ExteriorAlgebra.ιMulti R k (i ∘ u) * ExteriorAlgebra.ιMulti R l (σ ∘ w))
        = (-1 : R) ^ k • (ExteriorAlgebra.ιMulti R k (i ∘ u) *
          ExteriorAlgebra.ιMulti R (l + 1) (σ ∘ Fin.cons v w)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, ι_mul_ιMulti, smul_mul_assoc,
        mul_assoc]
      congr 4
    rw [e1, e2]
    exact Submodule.add_mem _ (gen_mem_mixedSpan i σ (by omega) _ _)
      (Submodule.smul_mem _ _ (gen_mem_mixedSpan i σ (by omega) _ _))
  | zero => simp
  | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma ιMulti_mem_mixedSpan (hB : ∀ b : B, ∃ x v, b = i x + σ v) :
    ∀ (m : ℕ) (v : Fin m → B), ExteriorAlgebra.ιMulti R m v ∈ mixedSpan i σ m
  | 0, v => by
    have := gen_mem_mixedSpan i σ (rfl : 0 + 0 = 0) Fin.elim0 Fin.elim0
    simpa using this
  | m + 1, v => by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    exact ι_mul_mem_mixedSpan i σ hB _ (ιMulti_mem_mixedSpan hB m _)

variable [Module.Finite R A] [Module.Projective R A] [Module.Finite R C] [Module.Projective R C]

lemma ιMulti_comp_eq_zero {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] {a k : ℕ} (hM : HasRank (R := R) M a) (hk : a < k) (f : M →ₗ[R] B)
    (u : Fin k → M) : ExteriorAlgebra.ιMulti R k (f ∘ u) = 0 := by
  have hs := subsingleton_exteriorPower_of_lt M hM hk
  rw [← exteriorPower.ιMulti_apply_coe, ← exteriorPower.map_apply_ιMulti,
    Subsingleton.elim (exteriorPower.ιMulti R k u) 0, map_zero]
  rfl

/-- **`detMul σ` is surjective** when `B = i(A) + σ(C)`. -/
theorem detMul_surjective {a c : ℕ} (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c)
    (hB : ∀ b : B, ∃ x v, b = i x + σ v) : Function.Surjective (detMul i a c σ) := by
  have hle : mixedSpan i σ (a + c) ≤
      (LinearMap.range (detMul i a c σ)).map (⋀[R]^(a + c) B).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, l, hkl, u, w, rfl⟩
    by_cases hk : a < k
    · rw [ιMulti_comp_eq_zero hA hk, zero_mul]; exact Submodule.zero_mem _
    by_cases hl : c < l
    · rw [ιMulti_comp_eq_zero hC hl, mul_zero]; exact Submodule.zero_mem _
    obtain rfl : k = a := by omega
    obtain rfl : l = c := by omega
    refine ⟨detMul i k l σ (exteriorPower.ιMulti R k u ⊗ₜ exteriorPower.ιMulti R l w), ⟨_, rfl⟩, ?_⟩
    rw [detMul_tmul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    simp only [Submodule.subtype_apply, wedge_coe, exteriorPower.ιMulti_apply_coe]
  rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  obtain ⟨z, hz, hzv⟩ := Submodule.mem_map.mp (hle (ιMulti_mem_mixedSpan i σ hB (a + c) v))
  have : z = exteriorPower.ιMulti R (a + c) v :=
    Subtype.ext (hzv.trans (exteriorPower.ιMulti_apply_coe R (a + c) v).symm)
  exact this ▸ hz

end Surj

section Equiv

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R C] [Module.Projective R C]
  {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- A short exact sequence `0 → A → B → C → 0` with `C` projective, as data. -/
structure ShortExact (i : A →ₗ[R] B) (π : B →ₗ[R] C) : Prop where
  inj : Function.Injective i
  exact : Function.Exact i π
  surj : Function.Surjective π

/-- A chosen section of `π`. -/
def ShortExact.sec (h : ShortExact i π) : C →ₗ[R] B :=
  (Module.projective_lifting_property π LinearMap.id h.surj).choose

lemma ShortExact.sec_spec (h : ShortExact i π) : π ∘ₗ h.sec = LinearMap.id :=
  (Module.projective_lifting_property π LinearMap.id h.surj).choose_spec

/-- The splitting `B ≃ A × C` determined by the chosen section. -/
def ShortExact.splitEquiv (h : ShortExact i π) : B ≃ₗ[R] A × C :=
  (h.exact.splitSurjectiveEquiv h.inj ⟨h.sec, h.sec_spec⟩).1

lemma ShortExact.decomp (h : ShortExact i π) (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id)
    (b : B) : ∃ x v, b = i x + σ v := by
  have : π (b - σ (π b)) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply π σ, hσ, LinearMap.id_apply, sub_self]
  obtain ⟨x, hx⟩ := (h.exact _).mp this
  exact ⟨x, π b, by rw [hx]; abel⟩

lemma ShortExact.finite (h : ShortExact i π) : Module.Finite R B :=
  Module.Finite.of_surjective h.splitEquiv.symm.toLinearMap h.splitEquiv.symm.surjective

lemma ShortExact.projective (h : ShortExact i π) : Module.Projective R B :=
  Module.Projective.of_equiv h.splitEquiv.symm

lemma ShortExact.hasRank {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) : HasRank (R := R) B (a + c) := by
  intro p
  rw [rankAtStalk_eq_of_equiv h.splitEquiv, rankAtStalk_prod, Pi.add_apply, hA p, hC p]

/-- **Knudsen–Mumford multiplicativity** (Deligne §1.1): for `0 → A → B → C → 0` exact with
`A`, `C` finite projective of constant ranks `a`, `c`, the map
`det A ⊗ det C → det B`, `α ⊗ γ ↦ (⋀i)α ∧ (⋀σ)γ`, is an isomorphism; it is independent of the
section `σ` (`detMul_indep`). -/
theorem detMul_bijective {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) :
    Function.Bijective (detMul i a c σ) := by
  have hfin : Module.Finite R B := ShortExact.finite h
  have hproj : Module.Projective R B := ShortExact.projective h
  have hs := detMul_surjective i σ hA hC (h.decomp σ hσ)
  have hT : Module.Finite R (⋀[R]^a A ⊗[R] ⋀[R]^c C) := inferInstance
  have hP : Module.Projective R (⋀[R]^a A ⊗[R] ⋀[R]^c C) :=
    Module.Projective.tensorProduct (R := R) (R₀ := R)
  have hr : rankAtStalk (R := R) (⋀[R]^a A ⊗[R] ⋀[R]^c C) =
      rankAtStalk (R := R) (⋀[R]^(a + c) B) := by
    funext p
    have e1 : rankAtStalk (R := R) (⋀[R]^a A ⊗[R] ⋀[R]^c C) =
        rankAtStalk (R := R) (⋀[R]^a A) * rankAtStalk (R := R) (⋀[R]^c C) :=
      rankAtStalk_tensorProduct _
    rw [e1, Pi.mul_apply, hasRank_det _ hA p, hasRank_det _ hC p,
      hasRank_det _ (h.hasRank hA hC) p]
  exact bijective_of_surjective_of_rankAtStalk _ hs hr

def detMulEquiv {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) :
    det (R := R) A a ⊗[R] det (R := R) C c ≃ₗ[R] det (R := R) B (a + c) :=
  LinearEquiv.ofBijective (detMul i a c h.sec) (detMul_bijective h hA hC h.sec h.sec_spec)

@[simp] lemma detMulEquiv_tmul {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (α : ⋀[R]^a A) (γ : ⋀[R]^c C) :
    detMulEquiv h hA hC (α ⊗ₜ γ) = wedge a c (map a i α) (map c h.sec γ) := rfl

/-- The isomorphism can be computed with **any** section of `π`. -/
lemma detMulEquiv_apply_eq {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (x) :
    detMulEquiv h hA hC x = detMul i a c σ x := by
  show detMul i a c h.sec x = _
  rw [detMul_indep i π hA h.exact h.sec σ h.sec_spec hσ]

end Equiv

end ArithCoh.Deligne
