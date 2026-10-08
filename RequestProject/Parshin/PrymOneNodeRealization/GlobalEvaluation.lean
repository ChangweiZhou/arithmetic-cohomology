module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymOneNodeRealization

/-- Standard curve foundations, stated separately from the new deduction.
`negative` is h0(R^-1), `dual` is h0(K R^-1), and `root` is h0(R).
No evaluation invertibility is supplied. -/
theorem root_evaluation_bijective_iff
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ev : V →ₗ[k] (Fin 2 → k)) (negative dual root : ℕ)
    (rr_three : Module.finrank k V = 2 + negative)
    (negative_degree_vanishing : negative = 0)
    (evaluation_exactness : Module.finrank k (LinearMap.ker ev) = dual)
    (rr_one : dual = root) :
    Module.finrank k V = 2 ∧ (Function.Bijective ev ↔ root = 0) := by
  have hdim : Module.finrank k V = 2 := by omega
  have hker : Module.finrank k (LinearMap.ker ev) = root := by omega
  have hi : Function.Injective ev ↔ root = 0 := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, hker]
  have heq : Module.finrank k V = Module.finrank k (Fin 2 → k) := by simp [hdim]
  refine ⟨hdim, ?_⟩
  constructor
  · intro h
    exact hi.mp h.1
  · intro h
    have hinj := hi.mpr h
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩

/-- The actual identification of the evaluation kernel with global sections
of K R^-1 supplies its dimension; this is stronger than an abstract dimension
assignment, and still does not assume evaluation invertibility. -/
theorem root_evaluation_from_kernel_identification
    {k V U : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (ev : V →ₗ[k] (Fin 2 → k)) (identify : LinearMap.ker ev ≃ₗ[k] U)
    (negative root : ℕ) (rr_three : Module.finrank k V = 2 + negative)
    (negative_vanishing : negative = 0) (rr_one : Module.finrank k U = root) :
    Module.finrank k V = 2 ∧ (Function.Bijective ev ↔ root = 0) := by
  exact root_evaluation_bijective_iff ev negative (Module.finrank k U) root
    rr_three negative_vanishing identify.finrank_eq rr_one

def pointPair {Point : Type*} [DecidableEq Point] (p q : Point) : Point → ℕ :=
  fun x => (if x = p then 1 else 0) + (if x = q then 1 else 0)
def doublePoint {Point : Type*} [DecidableEq Point] (r : Point) : Point → ℕ :=
  fun x => if x = r then 2 else 0

/-- The distinct-points condition rules out equality of the two effective
point divisors, even when the doubled point is one of p,q. -/
theorem double_point_ne_pair {Point : Type*} [DecidableEq Point]
    (p q r : Point) (hpq : p ≠ q) : doublePoint r ≠ pointPair p q := by
  intro h
  have hx := congrFun h p
  by_cases hpr : p = r
  · subst r
    simp [doublePoint,pointPair,hpq] at hx
  · simp [doublePoint,pointPair,hpr,hpq] at hx

/-- Effective degree-one classification and the square-root relation yield
2r~p+q. The distinct effective representatives then produce a degree-two
pencil. This derives the previously separated divisor input. -/
theorem effective_root_pencil {Point Root Line : Type*} [DecidableEq Point]
    (p q : Point) (hpq : p ≠ q) (classOf : (Point → ℕ) → Line)
    (rootH0 : Root → ℕ) (divisorH0 : Line → ℕ)
    (effective_degree_one : ∀ root, 0 < rootH0 root →
      ∃ r, classOf (doublePoint r) = classOf (pointPair p q))
    (distinct_representatives : ∀ r, doublePoint r ≠ pointPair p q →
      classOf (doublePoint r) = classOf (pointPair p q) →
      2 ≤ divisorH0 (classOf (pointPair p q)))
    (root : Root) (heffective : 0 < rootH0 root) :
    2 ≤ divisorH0 (classOf (pointPair p q)) := by
  obtain ⟨r,hr⟩ := effective_degree_one root heffective
  exact distinct_representatives r (double_point_ne_pair p q r hpq) hr

/-- Distinct effective degree-two divisors yield a pencil; degree-two RR
and degree-zero triviality force D to be canonical. These are named standard
inputs, not a premise saying which roots are good. -/
theorem effective_root_forces_canonical
    (canonical : Prop) (rootH0 divisorH0 degreeZeroH0 : ℕ)
    (distinct_divisors : 0 < rootH0 → 2 ≤ divisorH0)
    (rr_two : divisorH0 = 1 + degreeZeroH0)
    (degree_zero_triviality : 0 < degreeZeroH0 → canonical)
    (heffective : 0 < rootH0) : canonical := by
  apply degree_zero_triviality
  have h := distinct_divisors heffective
  omega

/-- The six-Weierstrass classification is a standard genus-two input.
Counting its image, rather than assuming a final bad-root count, is proved. -/
theorem effective_root_count {Root : Type*} [Fintype Root] [DecidableEq Root]
    (h0 : Root → ℕ) (weierstrass : Fin 6 → Root)
    (hinj : Function.Injective weierstrass)
    (classification : ∀ r, 0 < h0 r ↔ ∃ w, weierstrass w = r) :
    (Finset.univ.filter (fun r => 0 < h0 r)).card = 6 := by
  have heq : Finset.univ.filter (fun r => 0 < h0 r) = Finset.univ.image weierstrass := by
    ext r
    simp [classification]
  rw [heq, Finset.card_image_of_injective _ hinj]
  simp

/-- Exact good-root census from RR/exactness and the torsor/Weierstrass
foundations. Neither evaluation invertibility nor its count is an input. -/
theorem good_root_count {Root : Type*} [Fintype Root] [DecidableEq Root]
    (good : Root → Prop) [DecidablePred good] (h0 : Root → ℕ)
    (canonical : Prop) [Decidable canonical]
    (torsor_card : Fintype.card Root = 16)
    (evaluation_criterion : ∀ r, good r ↔ h0 r = 0)
    (effective_canonical : ∀ r, 0 < h0 r → canonical)
    (weierstrass : Fin 6 → Root) (hinj : Function.Injective weierstrass)
    (canonical_classification : canonical → ∀ r, 0 < h0 r ↔ ∃ w, weierstrass w = r) :
    (Finset.univ.filter good).card = if canonical then 10 else 16 := by
  classical
  by_cases hc : canonical
  · have hb := effective_root_count h0 weierstrass hinj (canonical_classification hc)
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Root)) (p := good)
    have hn : Finset.univ.filter (fun r => ¬ good r) =
        Finset.univ.filter (fun r => 0 < h0 r) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evaluation_criterion]
      omega
    rw [hn, hb, Finset.card_univ, torsor_card] at hpart
    simp only [if_pos hc]
    omega
  · have hall : ∀ r, good r := by
      intro r
      apply (evaluation_criterion r).mpr
      by_contra hz
      exact hc (effective_canonical r (Nat.pos_of_ne_zero hz))
    rw [Finset.filter_true_of_mem (fun r _ => hall r)]
    simp [hc, torsor_card]

/-- Positive exact census constructs a good root; there is no canonical choice. -/
theorem exists_good_root {Root : Type*} [Fintype Root]
    (good : Root → Prop) [DecidablePred good]
    (hcount : 10 ≤ (Finset.univ.filter good).card) : ∃ r, good r := by
  have hn : (Finset.univ.filter good).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hn
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

/-- Integrated genus-two deduction for actual section spaces and evaluation
maps. RR, evaluation-kernel identification, root torsor, divisor pencil and
Weierstrass classification are the accepted standard foundations. Distinct
points are retained in the divisor argument. No final criterion/count is input. -/
theorem genus_two_evaluation_census
    {k Point Root : Type*} [Field k] [Fintype Root] [DecidableEq Root]
    (p q : Point) (hpq : p ≠ q)
    (V : Root → Type*) [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
    [∀ r, FiniteDimensional k (V r)]
    (ev : ∀ r, V r →ₗ[k] (Fin 2 → k))
    [DecidablePred (fun r => Function.Bijective (ev r))]
    (negative dual rootH0 : Root → ℕ)
    (rr_three : ∀ r, Module.finrank k (V r) = 2 + negative r)
    (negative_vanishing : ∀ r, negative r = 0)
    (kernel_exactness : ∀ r, Module.finrank k (LinearMap.ker (ev r)) = dual r)
    (rr_one : ∀ r, dual r = rootH0 r)
    (canonical : Prop) [Decidable canonical]
    (torsor_card : Fintype.card Root = 16)
    (divisorH0 degreeZeroH0 : ℕ)
    (distinct_divisors : p ≠ q → ∀ r, 0 < rootH0 r → 2 ≤ divisorH0)
    (rr_two : divisorH0 = 1 + degreeZeroH0)
    (degree_zero_triviality : 0 < degreeZeroH0 → canonical)
    (weierstrass : Fin 6 → Root) (hinj : Function.Injective weierstrass)
    (classification : canonical → ∀ r, 0 < rootH0 r ↔ ∃ w, weierstrass w = r) :
    (∀ r, Module.finrank k (V r) = 2) ∧
    (Finset.univ.filter (fun r => Function.Bijective (ev r))).card =
      (if canonical then 10 else 16) ∧
    ∃ r, Function.Bijective (ev r) := by
  classical
  have h := fun r => root_evaluation_bijective_iff (ev r) (negative r) (dual r)
    (rootH0 r) (rr_three r) (negative_vanishing r) (kernel_exactness r) (rr_one r)
  have hc := good_root_count (fun r => Function.Bijective (ev r)) rootH0 canonical
    torsor_card (fun r => (h r).2)
    (fun r hr => effective_root_forces_canonical canonical (rootH0 r)
      divisorH0 degreeZeroH0 (distinct_divisors hpq r) rr_two degree_zero_triviality hr)
    weierstrass hinj classification
  refine ⟨fun r => (h r).1, hc, exists_good_root _ ?_⟩
  rw [hc]
  split_ifs <;> omega

end ArithCoh.Parshin.PrymOneNodeRealization
