module

public import RequestProject.Theta.Surface.LoopIntersection
public import RequestProject.Theta.Surface.LoopAreaAnalytic

/-!
# The three marking conditions from a normalized spanning basis (any genus)

Let `S` be a holomorphic atlas, `w : κ → holForms S` a family of forms and
`A : κ → (holForms S →ₗ ℂ)` functionals such that every form is `f = ∑ⱼ Aⱼ(f) • wⱼ`
(`Spans A w`). Let `α β : κ → (holForms S →ₗ ℂ)` be the period functionals of the A- and
B-loops of a candidate marking, with periods on the basis `α a (w j) = δ_{aj}`,
`β i (w j) = Ω i j`. Then the three analytic conditions (α), (β), (γ) of `SymplecticMarking`
are **statements on `Ω` and on the basis alone** (independent of the loops):

* `holoAlt_of_symm`: (α) `∑ᵢ (αᵢ f βᵢ g − βᵢ f αᵢ g) = 0` from the symmetry `Ω i j = Ω j i`;
* `innerEq_of_area`: (β) `⟨f, g⟩ = (i/2) ∑ᵢ (αᵢ f conj(βᵢ g) − βᵢ f conj(αᵢ g))` from the area
  identity on the basis `⟨w j, w k⟩ = (i/2)(conj Ω j k − Ω k j)`;
* `generates_of_lattice`: (γ) every chain functional is an integral combination of the `αᵢ, βᵢ`
  as soon as its values on the basis lie in `ℤ^κ + ℤ^κ Ω`.

This is the genus-free version of pair 0's `PairZeroFibreMarking1AnalyticReduction`.
-/

@[expose] public noncomputable section

open Set
open scoped ComplexConjugate

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.MarkingLift

open ArithCoh.Theta

variable {M : Type} [TopologicalSpace M] (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas M)
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every holomorphic form is the combination `∑ⱼ Aⱼ(f) • wⱼ`. -/
def Spans (A : κ → holForms S →ₗ[ℂ] ℂ) (w : κ → holForms S) : Prop :=
  ∀ f, f = ∑ j, A j f • w j

variable {S}

theorem apply_eq_sum {A : κ → holForms S →ₗ[ℂ] ℂ} {w : κ → holForms S} (hs : Spans S A w)
    (Λ : holForms S →ₗ[ℂ] ℂ) (f : holForms S) : Λ f = ∑ j, A j f * Λ (w j) := by
  conv_lhs => rw [hs f]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem formInner_sum_left [CompactSpace M] (P : ChartPartition S) (s : Finset κ) (a : κ → ℂ)
    (w : κ → holForms S) (g : holForms S) :
    formInner S P (∑ j ∈ s, a j • w j) g = ∑ j ∈ s, a j * formInner S P (w j) g := by
  induction s using Finset.induction_on with
  | empty => simpa using formInner_smul_left P 0 0 g
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, formInner_add_left, formInner_smul_left, ih]

theorem formInner_sum_right [CompactSpace M] (P : ChartPartition S) (s : Finset κ) (b : κ → ℂ)
    (w : κ → holForms S) (f : holForms S) :
    formInner S P f (∑ k ∈ s, b k • w k) = ∑ k ∈ s, conj (b k) * formInner S P f (w k) := by
  induction s using Finset.induction_on with
  | empty => simpa using formInner_smul_right P 0 f 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, formInner_add_right, formInner_smul_right, ih]

/-- **Sesquilinear expansion of the area pairing in a spanning family.** -/
theorem formInner_expand [CompactSpace M] {A : κ → holForms S →ₗ[ℂ] ℂ} {w : κ → holForms S}
    (hs : Spans S A w) (P : ChartPartition S) (f g : holForms S) :
    formInner S P f g = ∑ j, ∑ k, A j f * conj (A k g) * formInner S P (w j) (w k) := by
  have h : formInner S P f g = formInner S P (∑ j, A j f • w j) (∑ k, A k g • w k) := by
    rw [← hs f, ← hs g]
  rw [h, formInner_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [formInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

variable {A : κ → holForms S →ₗ[ℂ] ℂ} {w : κ → holForms S} (hs : Spans S A w)
variable {α β : κ → holForms S →ₗ[ℂ] ℂ} {Ω : Matrix κ κ ℂ}
variable (hαw : ∀ a j, α a (w j) = if a = j then 1 else 0) (hβw : ∀ i j, β i (w j) = Ω i j)

include hs hαw in
theorem alpha_eq (a : κ) (f : holForms S) : α a f = A a f := by
  rw [apply_eq_sum hs (α a) f]
  simp only [hαw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

include hs hβw in
theorem beta_eq (i : κ) (f : holForms S) : β i f = ∑ j, A j f * Ω i j := by
  rw [apply_eq_sum hs (β i) f]
  simp only [hβw]

include hs hαw hβw in
/-- **(α) from the symmetry of `Ω`.** -/
theorem holoAlt_of_symm (hsymm : ∀ i j, Ω i j = Ω j i) (f g : holForms S) :
    ∑ i, (α i f * β i g - β i f * α i g) = 0 := by
  simp only [alpha_eq hs hαw, beta_eq hs hβw]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm j i]
  ring

include hs hαw hβw in
/-- **(β) from the area identity on the basis.** -/
theorem innerEq_of_area [CompactSpace M]
    (harea : ∀ (P : ChartPartition S) (j k : κ),
      formInner S P (w j) (w k) = (Complex.I / 2) * (conj (Ω j k) - Ω k j))
    (P : ChartPartition S) (f g : holForms S) :
    formInner S P f g = (Complex.I / 2) *
      ∑ i, (α i f * conj (β i g) - β i f * conj (α i g)) := by
  have e1 : ∑ i, α i f * conj (β i g) = ∑ j, ∑ k, A j f * conj (A k g) * conj (Ω j k) := by
    simp only [alpha_eq hs hαw, beta_eq hs hβw, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have e2 : ∑ i, β i f * conj (α i g) = ∑ j, ∑ k, A j f * conj (A k g) * Ω k j := by
    simp only [alpha_eq hs hαw, beta_eq hs hβw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [formInner_expand hs, Finset.sum_sub_distrib, e1, e2, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [harea]
  ring

include hs hαw hβw in
/-- **(γ) from lattice values on the basis.** -/
theorem generates_of_lattice (Λ : holForms S →ₗ[ℂ] ℂ) (p q : κ → ℤ)
    (hl : ∀ j, Λ (w j) = (p j : ℂ) + ∑ i, (q i : ℂ) * Ω i j) (f : holForms S) :
    Λ f = ∑ i, ((p i : ℂ) * α i f + (q i : ℂ) * β i f) := by
  rw [apply_eq_sum hs Λ f]
  simp only [hl, alpha_eq hs hαw, beta_eq hs hβw, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-! ### Converses: the conditions on the basis are necessary -/

include hαw hβw in
theorem symm_of_holoAlt
    (h : ∀ f g : holForms S, ∑ i, (α i f * β i g - β i f * α i g) = 0) (a b : κ) :
    Ω a b = Ω b a := by
  have h1 := h (w a) (w b)
  simp only [hαw, hβw, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h1
  exact sub_eq_zero.mp h1

include hαw hβw in
theorem area_of_innerEq [CompactSpace M]
    (h : ∀ (P : ChartPartition S) (f g : holForms S), formInner S P f g = (Complex.I / 2) *
      ∑ i, (α i f * conj (β i g) - β i f * conj (α i g)))
    (P : ChartPartition S) (j k : κ) :
    formInner S P (w j) (w k) = (Complex.I / 2) * (conj (Ω j k) - Ω k j) := by
  rw [h P]
  simp only [hαw, hβw, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

include hαw hβw in
theorem lattice_of_generates (Λ : holForms S →ₗ[ℂ] ℂ) (p q : κ → ℤ)
    (h : ∀ f, Λ f = ∑ i, ((p i : ℂ) * α i f + (q i : ℂ) * β i f)) (j : κ) :
    Λ (w j) = (p j : ℂ) + ∑ i, (q i : ℂ) * Ω i j := by
  rw [h]
  simp only [hαw, hβw, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end ArithCoh.Jorgenson.Degeneration.MarkingLift
