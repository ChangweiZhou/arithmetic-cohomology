import FaltingsRRResidueDualitySocle
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div

/-! # Finite residue duality, part 3: syzygies of the variables are Koszul

Over an arbitrary commutative ring `Λ`, every syzygy `Σ v_i X_i = 0` in `Λ[X]` is a combination
of the Koszul syzygies `X_l e_j - X_j e_l`, and the same holds for the translated sequence
`X_i - x_i`.  (The first Koszul homology of the variables vanishes.)  This is the hypothesis
`hkos` of the socle lemma `eq_zero_of_smul_det_mem`.

Proof: induction on the finite variable type through `MvPolynomial.optionEquivLeft`; the step
`R'[X]`, sequence `(X, y)` uses evaluation at `X = 0` and cancellation of `X`.
-/

noncomputable section
set_option autoImplicit false
open Matrix

namespace ArithCoh.Faltings.ResidueDuality

/-- Syzygies of `y` are Koszul. -/
def KoszulExact (R : Type*) [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (y : n → R) :
    Prop :=
  ∀ v : n → R, v ⬝ᵥ y = 0 → v ∈ koszulSubmodule y

theorem KoszulExact.decEq_irrel {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (d₁ d₂ : DecidableEq n) (y : n → R) (h : @KoszulExact R _ n _ d₁ y) :
    @KoszulExact R _ n _ d₂ y := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  exact h

section Transport

variable {R R₂ : Type*} [CommRing R] [CommRing R₂] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

private theorem sum_ite_single (φ : R →+* R₂) (ι : n → m) (a : n) (c : R) (j : m) :
    (∑ i, if ι i = j then φ ((Pi.single a c : n → R) i) else 0) = (Pi.single (ι a) (φ c) : m → R₂) j := by
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, Pi.single_apply, eq_comm (a := j)]
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Koszul vectors map to Koszul vectors along a ring map and an injection of indices. -/
theorem mem_koszul_map (φ : R →+* R₂) (ι : n → m) (y : n → R) (y₂ : m → R₂)
    (hy : ∀ i, y₂ (ι i) = φ (y i)) {w : n → R} (hw : w ∈ koszulSubmodule y) :
    (fun j => ∑ i, if ι i = j then φ (w i) else 0) ∈ koszulSubmodule y₂ := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    have : (fun j => ∑ i, if ι i = j then φ (koszulVec y a b i) else 0) =
        koszulVec y₂ (ι a) (ι b) := by
      funext j
      have e : ∀ i, (if ι i = j then φ (koszulVec y a b i) else 0) =
          (if ι i = j then φ ((Pi.single a (y b) : n → R) i) else 0) -
            (if ι i = j then φ ((Pi.single b (y a) : n → R) i) else 0) := by
        intro i; split_ifs <;> simp [koszulVec]
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, sum_ite_single,
        sum_ite_single]
      simp only [koszulVec, Pi.sub_apply, hy]
    rw [this]
    exact Submodule.subset_span ⟨(ι a, ι b), rfl⟩
  | zero =>
    have : (fun j => ∑ i, if ι i = j then φ ((0 : n → R) i) else 0) = 0 := by
      funext j; simp
    rw [this]; exact zero_mem _
  | add x z _ _ hx hz =>
    have : (fun j => ∑ i, if ι i = j then φ ((x + z) i) else 0) =
        (fun j => ∑ i, if ι i = j then φ (x i) else 0) +
          (fun j => ∑ i, if ι i = j then φ (z i) else 0) := by
      funext j
      simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [this]; exact add_mem hx hz
  | smul r x _ hx =>
    have : (fun j => ∑ i, if ι i = j then φ ((r • x) i) else 0) =
        φ r • (fun j => ∑ i, if ι i = j then φ (x i) else 0) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [this]; exact Submodule.smul_mem _ _ hx

/-- Exactness of the Koszul syzygies transports along ring isomorphisms and reindexing. -/
theorem KoszulExact.of_equiv (e : R ≃+* R₂) (σ : n ≃ m) (y : n → R) (y₂ : m → R₂)
    (hy : ∀ i, y₂ (σ i) = e (y i)) (h : KoszulExact R y) : KoszulExact R₂ y₂ := by
  intro v₂ hv₂
  let v : n → R := fun i => e.symm (v₂ (σ i))
  have hv : v ⬝ᵥ y = 0 := by
    have : v ⬝ᵥ y = e.symm (v₂ ⬝ᵥ y₂) := by
      simp only [dotProduct, map_sum, map_mul, v]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy, RingEquiv.symm_apply_apply]
    rw [this, hv₂, map_zero]
  have hmem := mem_koszul_map e.toRingHom σ y y₂ hy (h v hv)
  have : (fun j => ∑ i, if σ i = j then e.toRingHom (v i) else 0) = v₂ := by
    funext j
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp [v]
    · intro i _ hi
      have : σ i ≠ j := fun h' => hi (by rw [← h', Equiv.symm_apply_apply])
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rwa [this] at hmem

end Transport

section Step

variable {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]

/-- The sequence `(X, y)` in `R[X]`, indexed by `Option α`. -/
def optionSeq (y : α → R) : Option α → Polynomial R := fun o =>
  Option.elim o Polynomial.X fun a => Polynomial.C (y a)

theorem KoszulExact.option (y : α → R) (h : KoszulExact R y) :
    KoszulExact (Polynomial R) (optionSeq y) := by
  classical
  intro v hv
  rw [dotProduct, Fintype.sum_option] at hv
  simp only [optionSeq, Option.elim] at hv
  -- constant terms
  let w₀ : α → R := fun a => (v (some a)).coeff 0
  have hw₀ : w₀ ⬝ᵥ y = 0 := by
    have := congrArg (fun p : Polynomial R => p.coeff 0) hv
    simp only [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_mul_C, Polynomial.coeff_zero, zero_add] at this
    simpa [dotProduct, w₀] using this
  have hV₀ := mem_koszul_map Polynomial.C (some : α → Option α) y (optionSeq y)
    (fun i => rfl) (h w₀ hw₀)
  set V₀ : Option α → Polynomial R :=
    fun j => ∑ i, if some i = j then Polynomial.C (w₀ i) else 0 with hV₀def
  let v' := v - V₀
  have hV₀none : V₀ none = 0 := by simp [V₀]
  have hV₀some : ∀ a, V₀ (some a) = Polynomial.C (w₀ a) := by
    intro a
    simp only [V₀, Option.some.injEq]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  have hdiv : ∀ a, Polynomial.X ∣ v' (some a) := by
    intro a
    rw [Polynomial.X_dvd_iff]
    simp [v', hV₀some, w₀]
  choose q hq using hdiv
  have hsyz : v' ⬝ᵥ optionSeq y = 0 := by
    have h0 : V₀ ⬝ᵥ optionSeq y = 0 := dotProduct_eq_zero_of_mem_koszul _ hV₀
    rw [show v' = v - V₀ from rfl, sub_dotProduct, h0, sub_zero, dotProduct, Fintype.sum_option]
    simpa only [optionSeq, Option.elim] using hv
  have hnone : v' none = -∑ a, q a * Polynomial.C (y a) := by
    rw [dotProduct, Fintype.sum_option] at hsyz
    simp only [optionSeq, Option.elim, hq] at hsyz
    have e : Polynomial.X * (v' none + ∑ a, q a * Polynomial.C (y a)) = 0 := by
      rw [← hsyz, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun a _ => ?_; ring
    have e2 : v' none + ∑ a, q a * Polynomial.C (y a) = 0 := by
      ext k
      have := congrArg (fun p : Polynomial R => p.coeff (k + 1)) e
      simpa only [Polynomial.coeff_X_mul, Polynomial.coeff_zero] using this
    exact eq_neg_of_add_eq_zero_left e2
  have hv'mem : v' ∈ koszulSubmodule (optionSeq y) := by
    have : v' = ∑ a, q a • koszulVec (optionSeq y) (some a) none := by
      funext o
      rw [Finset.sum_apply]
      cases o with
      | none =>
        rw [hnone, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [koszulVec, optionSeq]
      | some b =>
        rw [hq b, Finset.sum_eq_single b]
        · simp [koszulVec, optionSeq, mul_comm]
        · intro a _ hab
          simp [koszulVec, optionSeq, Pi.single_apply, Ne.symm hab]
        · intro h'; exact absurd (Finset.mem_univ b) h'
    rw [this]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(some a, none), rfl⟩)
  have : v = v' + V₀ := by simp [v']
  rw [this]
  exact add_mem hv'mem hV₀

end Step

section Variables

universe u

variable (Λ : Type*) [CommRing Λ]

/-- **The variables of a polynomial ring have Koszul syzygies.** -/
theorem koszulExact_X (n : Type u) [Fintype n] [DecidableEq n] :
    KoszulExact (MvPolynomial n Λ) (fun i => (MvPolynomial.X i : MvPolynomial n Λ)) := by
  have key : ∀ (n : Type u) (hn : Fintype n) (d : DecidableEq n),
      @KoszulExact (MvPolynomial n Λ) _ n hn d (fun i => MvPolynomial.X i) := by
    intro n hn
    refine @Fintype.induction_empty_option (fun n hn => ∀ d : DecidableEq n,
      @KoszulExact (MvPolynomial n Λ) _ n hn d (fun i => MvPolynomial.X i)) ?_ ?_ ?_ n hn
    · intro α β hβ e hα d
      letI : Fintype α := Fintype.ofEquiv β e.symm
      letI : DecidableEq α := Classical.decEq α
      exact KoszulExact.of_equiv (MvPolynomial.renameEquiv Λ e).toRingEquiv e _ _
        (fun i => by simp) (hα _)
    · intro d v _
      have : v = 0 := funext fun i => i.elim
      rw [this]; exact zero_mem _
    · intro α hα ih
      letI : DecidableEq α := Classical.decEq α
      have h := KoszulExact.option _ (ih (Classical.decEq α))
      have h2 : KoszulExact (MvPolynomial (Option α) Λ) (fun i => MvPolynomial.X i) := by
        refine KoszulExact.of_equiv (MvPolynomial.optionEquivLeft Λ α).symm.toRingEquiv
          (Equiv.refl _) _ _ ?_ h
        intro o
        cases o with
        | none =>
          exact (by simp : (MvPolynomial.optionEquivLeft Λ α).symm Polynomial.X =
            MvPolynomial.X none).symm
        | some a =>
          exact (by simp : (MvPolynomial.optionEquivLeft Λ α).symm
            (Polynomial.C (MvPolynomial.X a)) = MvPolynomial.X (some a)).symm
      intro d
      exact KoszulExact.decEq_irrel _ d _ h2
  exact key n _ _

/-- Translation `X ↦ X - x` as an algebra automorphism. -/
def translateEquiv {n : Type*} (x : n → Λ) : MvPolynomial n Λ ≃ₐ[Λ] MvPolynomial n Λ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (x i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (x i))
    (by ext i; simp) (by ext i; simp)

@[simp] theorem translateEquiv_X {n : Type*} (x : n → Λ) (i : n) :
    translateEquiv Λ x (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (x i) := by
  simp [translateEquiv]

@[simp] theorem translateEquiv_symm_apply {n : Type*} (x : n → Λ) (p : MvPolynomial n Λ) :
    (translateEquiv Λ x).symm p =
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (x i)) p := rfl

/-- **The translated variables `X_i - x_i` have Koszul syzygies.** -/
theorem koszulExact_X_sub_C {n : Type u} [Fintype n] [DecidableEq n] (x : n → Λ) :
    KoszulExact (MvPolynomial n Λ)
      (fun i => (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial n Λ)) :=
  KoszulExact.of_equiv (translateEquiv Λ x).toRingEquiv (Equiv.refl n) _ _
    (fun i => by simp) (koszulExact_X Λ n)

/-- The constant term after translating back is evaluation at `x`. -/
theorem constantCoeff_translate_symm {n : Type*} (x : n → Λ) (p : MvPolynomial n Λ) :
    MvPolynomial.constantCoeff ((translateEquiv Λ x).symm p) = MvPolynomial.eval x p := by
  rw [translateEquiv_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end Variables

end ArithCoh.Faltings.ResidueDuality
