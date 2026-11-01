module

public import RequestProject.Theta.Support.ReciprocityThetaMain
public import RequestProject.Theta.Support.ReciprocityThetaSecondMain
public import RequestProject.Theta.Surface.MarkingExistenceChain

/-!
# Abstract bilinear tools: genus from a normalized spanning family, reciprocity for symplectic
markings, and markings transported by `Sp(2g, ℤ)`

Genus-free statements on an arbitrary holomorphic atlas `S`, used to discharge or isolate the
analytic residuals of the tower Fay data (`Jorgenson/Degeneration/TowerFay2Analytic.lean`).

* **`genus_eq_card_of_spanning`**: if `w : κ → holForms S` spans (`f = Σⱼ Aⱼ(f) • wⱼ`) and is
  `A`-normalized (`A_a(w_j) = δ_{aj}`) then `genus S = card κ`.
* **`SymplecticMarking.thirdKindReciprocity_of_genus`**,
  **`SymplecticMarking.secondKindReciprocity_of_genus`**: a symplectic marking of rank `genus S`
  on a compact Hausdorff preconnected surface satisfies the reciprocity laws R2, R3 (via
  `toNondegChainMarking` and the theta proofs `NondegChainMarking.thirdKindReciprocity`,
  `secondKindReciprocity`).
* **`ChainMarking.ofTransform`**: closed chart loops whose period functionals are an integral
  symplectic change (`T ∈ Sp(2g, ℤ)`) of the periods of a chain marking `m'` form a chain
  marking (`PeriodMarking.transform`). This is the only way the conditions (α), (β), (γ) of a
  family of loops can be read off *another* marking: (α) and (β) are **not** determined by the
  periods of the loops against `m'` alone (they hold iff the integral change is symplectic).

**Circularity.** `NondegChainMarking` contains (α), (β), (γ) as *fields* (`ChainMarking`), so the
reciprocity laws can be applied to a fibre marking only once that marking has been built; they
cannot produce (α′), (β′) for Codex's loops.
-/

@[expose] public noncomputable section

open Set Complex Matrix

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.BilinearAbstract

open ArithCoh.Jorgenson.Surface ArithCoh.Theta.Reciprocity

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-! ### The genus from a normalized spanning family -/

/-- The coordinate map `f ↦ (A_j f)_j`. -/
def coordMap (A : κ → holForms S →ₗ[ℂ] ℂ) : holForms S →ₗ[ℂ] (κ → ℂ) := LinearMap.pi A

theorem coordMap_bijective (A : κ → holForms S →ₗ[ℂ] ℂ) (w : κ → holForms S)
    (hs : ∀ f, f = ∑ j, A j f • w j) (hA : ∀ a j, A a (w j) = if a = j then 1 else 0) :
    Function.Bijective (coordMap A) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [hs f]
    have h : ∀ j, A j f = 0 := fun j => congrFun hf j
    simp [h]
  · intro c
    refine ⟨∑ j, c j • w j, funext fun a => ?_⟩
    change A a (∑ j, c j • w j) = c a
    simp only [map_sum, map_smul, hA, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The genus of a surface with a normalized spanning family `w` is `card κ`.** -/
theorem genus_eq_card_of_spanning (A : κ → holForms S →ₗ[ℂ] ℂ) (w : κ → holForms S)
    (hs : ∀ f, f = ∑ j, A j f • w j) (hA : ∀ a j, A a (w j) = if a = j then 1 else 0) :
    genus S = Fintype.card κ := by
  unfold genus
  rw [(LinearEquiv.ofBijective (coordMap A) (coordMap_bijective A w hs hA)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-! ### Reciprocity for symplectic markings of rank `genus S` -/

section Reciprocity

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- **R2 for a symplectic marking of rank `genus S`.** -/
theorem _root_.ArithCoh.Theta.SymplecticMarking.thirdKindReciprocity_of_genus
    (m : SymplecticMarking S κ) (h : GenusEqMarkingCard S m) :
    ThirdKindReciprocity (m.toNondegChainMarking h) :=
  (m.toNondegChainMarking h).thirdKindReciprocity

/-- **R3 for a symplectic marking of rank `genus S`.** -/
theorem _root_.ArithCoh.Theta.SymplecticMarking.secondKindReciprocity_of_genus
    (m : SymplecticMarking S κ) (h : GenusEqMarkingCard S m) :
    SecondKindReciprocity (m.toNondegChainMarking h) :=
  (m.toNondegChainMarking h).secondKindReciprocity

end Reciprocity

/-! ### Transport of a chain marking by `Sp(2g, ℤ)` -/

/-- **Loops with a symplectic integral change of periods form a chain marking.** If
`P(a_i) = Σ_y T(inl i, y) • P'_y`, `P(b_i) = Σ_y T(inr i, y) • P'_y` with `P'` the period
functionals `(A'_i, B'_i)` of a chain marking `m'` and `T ∈ Sp(2g, ℤ)`, then `(a, b)` is a chain
marking. -/
def _root_.ArithCoh.Theta.ChainMarking.ofTransform (m' : ChainMarking S κ)
    (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (hT : T ∈ symplecticGroup κ ℤ) (a b : κ → ChartLoop S)
    (ha : ∀ i, chainIntegral S (a i) = (m'.toPeriodMarking.transform T hT).P (Sum.inl i))
    (hb : ∀ i, chainIntegral S (b i) = (m'.toPeriodMarking.transform T hT).P (Sum.inr i)) :
    ChainMarking S κ where
  a := a
  b := b
  holo_alt f g := by
    have h := (m'.toPeriodMarking.transform T hT).holo_alt f g
    simp only [symplPair, ← ha, ← hb] at h
    exact h
  inner_eq Q f g := by
    have h := (m'.toPeriodMarking.transform T hT).inner_eq Q f g
    simp only [symplPair, ← ha, ← hb] at h
    exact h
  generates γ := by
    obtain ⟨c, hc⟩ := (m'.toPeriodMarking.transform T hT).generates γ
    refine ⟨fun i => c (Sum.inl i), fun i => c (Sum.inr i), fun f => ?_⟩
    rw [hc, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [← ha, ← hb]

@[simp] theorem _root_.ArithCoh.Theta.ChainMarking.ofTransform_a (m' : ChainMarking S κ)
    (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (hT : T ∈ symplecticGroup κ ℤ) (a b : κ → ChartLoop S)
    (ha hb) : (m'.ofTransform T hT a b ha hb).a = a := rfl

@[simp] theorem _root_.ArithCoh.Theta.ChainMarking.ofTransform_b (m' : ChainMarking S κ)
    (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (hT : T ∈ symplecticGroup κ ℤ) (a b : κ → ChartLoop S)
    (ha hb) : (m'.ofTransform T hT a b ha hb).b = b := rfl

/-- The non-degenerate version. -/
def _root_.ArithCoh.Theta.NondegChainMarking.ofTransform (m' : NondegChainMarking S κ)
    (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (hT : T ∈ symplecticGroup κ ℤ) (a b : κ → ChartLoop S)
    (ha : ∀ i, chainIntegral S (a i) =
      (m'.toChainMarking.toPeriodMarking.transform T hT).P (Sum.inl i))
    (hb : ∀ i, chainIntegral S (b i) =
      (m'.toChainMarking.toPeriodMarking.transform T hT).P (Sum.inr i)) :
    NondegChainMarking S κ :=
  ⟨m'.toChainMarking.ofTransform T hT a b ha hb, m'.card_eq_genus⟩

end ArithCoh.Theta.BilinearAbstract
