module

public import RequestProject.Theta.Surface.MarkingExistenceLoops
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# T6 groundwork: chain markings, period markings and the `Sp(2g, ℤ)` action

THETA_PACKAGE_PLAN.md §"T6 route" splits the existence of a `SymplecticMarking` into a
*period* problem and a *realisation* problem. This file gives the interfaces and the purely
algebraic steps between them.

* `symplPair u v = Σᵢ (u (inl i) v (inr i) − u (inr i) v (inl i))`, the standard symplectic
  pairing on `κ ⊕ κ → ℂ`; `symplPair_eq_neg_dotProduct_J` identifies it with Mathlib's `J`, and
  `symplPair_mulVec`: it is invariant under every `T ∈ Matrix.symplecticGroup κ ℤ`.
* `ChainMarking S κ`: the weakened marking. Same fields (α), (β), (γ) as `SymplecticMarking`, but
  the loops are arbitrary closed chart loops (piecewise C¹, corners allowed), not embedded C¹
  loops. `SymplecticMarking.toChainMarking` forgets embeddedness.
* `PeriodMarking S κ`: a marking by period functionals `P : κ ⊕ κ → (holForms S →ₗ[ℂ] ℂ)`
  lying in the group of loop periods `loopPeriods S`. `ChainMarking.toPeriodMarking`;
  `PeriodMarking.toChainMarking` (on a nonempty preconnected `M`, via `mem_loopPeriods_iff`).
* `PeriodMarking.transform T hT`: the action of `Sp(2g, ℤ)`; (α), (β), (γ) are preserved.
* `EmbeddedRealisable S φ`: `φ` is the period functional of an embedded C¹ loop.
  `PeriodMarking.toSymplecticMarking`: a period marking all of whose `2·card κ` functionals are
  embedded-realisable is a `SymplecticMarking`. Together with `transform`: one chain marking and
  one symplectic change of basis making all basis classes embedded-realisable give a
  `SymplecticMarking` (`nonempty_symplecticMarking_of_transform`).
-/

@[expose] public noncomputable section

open Set Complex Matrix
open scoped ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

/-! ### The standard symplectic pairing -/

section Pairing

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- The standard symplectic pairing `Σᵢ (u (inl i) v (inr i) − u (inr i) v (inl i))`. -/
def symplPair (u v : κ ⊕ κ → ℂ) : ℂ :=
  ∑ i, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

theorem symplPair_eq_neg_dotProduct_J (u v : κ ⊕ κ → ℂ) :
    symplPair u v = -(u ⬝ᵥ (J κ ℂ *ᵥ v)) := by
  rw [J, fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, Function.comp_apply,
    zero_add, add_zero, symplPair, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_neg]
  ring

/-- An integer matrix, cast to `ℂ`. -/
def castMat (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  T.map (Int.castRingHom ℂ)

theorem castMat_J : castMat (J κ ℤ) = J κ ℂ := by
  rw [castMat]
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [J, h]

theorem castMat_mul (T T' : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) :
    castMat (T * T') = castMat T * castMat T' :=
  Matrix.map_mul

theorem castMat_one : castMat (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) = 1 := by
  rw [castMat]
  simp

theorem castMat_transpose (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) : castMat Tᵀ = (castMat T)ᵀ :=
  transpose_map

theorem castMat_symplectic {T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ} (hT : T ∈ symplecticGroup κ ℤ) :
    (castMat T)ᵀ * (J κ ℂ * castMat T) = J κ ℂ := by
  have h := (SymplecticGroup.mem_iff' (A := T)).1 hT
  have h' := congrArg castMat h
  rw [castMat_mul, castMat_mul, castMat_transpose, castMat_J] at h'
  rw [← Matrix.mul_assoc, h']

/-- `symplPair` is invariant under integral symplectic matrices. -/
theorem symplPair_mulVec {T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ} (hT : T ∈ symplecticGroup κ ℤ)
    (u v : κ ⊕ κ → ℂ) : symplPair (castMat T *ᵥ u) (castMat T *ᵥ v) = symplPair u v := by
  rw [symplPair_eq_neg_dotProduct_J, symplPair_eq_neg_dotProduct_J, mulVec_mulVec,
    ← vecMul_transpose (castMat T) u, dotProduct_mulVec, vecMul_vecMul, castMat_symplectic hT,
    ← dotProduct_mulVec]

theorem conj_castMat_mulVec (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (v : κ ⊕ κ → ℂ) :
    (fun x => conj ((castMat T *ᵥ v) x)) = castMat T *ᵥ fun x => conj (v x) := by
  funext x
  simp [mulVec, dotProduct, castMat, map_sum]

/-- Casting commutes with `vecMul`. -/
theorem cast_vecMul (c : κ ⊕ κ → ℤ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) :
    (fun x => ((c ᵥ* T) x : ℂ)) = (fun x => (c x : ℂ)) ᵥ* castMat T := by
  funext x
  simp [vecMul, dotProduct, castMat]

end Pairing

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-! ### Chain markings and period markings -/

/-- A marking by **closed chart loops** (piecewise C¹; no embeddedness): the fields (α), (β),
(γ) of `SymplecticMarking` verbatim. -/
structure ChainMarking (κ : Type w) [Fintype κ] where
  a : κ → ChartLoop S
  b : κ → ChartLoop S
  holo_alt : ∀ f g : holForms S,
    ∑ i, (chainIntegral S (a i) f * chainIntegral S (b i) g -
      chainIntegral S (b i) f * chainIntegral S (a i) g) = 0
  inner_eq : ∀ (P : ChartPartition S) (f g : holForms S),
    formInner S P f g = (I / 2) *
      ∑ i, (chainIntegral S (a i) f * conj (chainIntegral S (b i) g) -
        chainIntegral S (b i) f * conj (chainIntegral S (a i) g))
  generates : ∀ γ : ChartLoop S, ∃ m n : κ → ℤ, ∀ f : holForms S,
    chainIntegral S γ f = ∑ i, ((m i : ℂ) * chainIntegral S (a i) f +
      (n i : ℂ) * chainIntegral S (b i) f)

/-- A marking by **period functionals** in the group of loop periods: `P (inl i) = Aᵢ`,
`P (inr i) = Bᵢ`. -/
structure PeriodMarking (κ : Type w) [Fintype κ] where
  P : κ ⊕ κ → holForms S →ₗ[ℂ] ℂ
  mem : ∀ x, P x ∈ loopPeriods S
  holo_alt : ∀ f g : holForms S, symplPair (fun x => P x f) (fun x => P x g) = 0
  inner_eq : ∀ (Q : ChartPartition S) (f g : holForms S),
    formInner S Q f g = (I / 2) * symplPair (fun x => P x f) (fun x => conj (P x g))
  generates : ∀ γ : ChartLoop S, ∃ c : κ ⊕ κ → ℤ, ∀ f : holForms S,
    chainIntegral S γ f = ∑ x, (c x : ℂ) * P x f

/-- `φ` is the period functional of an embedded C¹ loop. -/
def EmbeddedRealisable (φ : holForms S →ₗ[ℂ] ℂ) : Prop :=
  ∃ γ : EmbeddedLoop S, chainIntegral S γ.toChartLoop = φ

variable {S}
variable {κ : Type w} [Fintype κ]

/-- Forget embeddedness. -/
def SymplecticMarking.toChainMarking (m : SymplecticMarking S κ) : ChainMarking S κ where
  a i := (m.a i).toChartLoop
  b i := (m.b i).toChartLoop
  holo_alt := m.holo_alt
  inner_eq := m.inner_eq
  generates := m.generates

/-- The period marking of a chain marking. -/
def ChainMarking.toPeriodMarking (m : ChainMarking S κ) : PeriodMarking S κ where
  P := Sum.elim (fun i => chainIntegral S (m.a i)) (fun i => chainIntegral S (m.b i))
  mem x := by
    rcases x with i | i
    · exact chainIntegral_mem_loopPeriods _
    · exact chainIntegral_mem_loopPeriods _
  holo_alt f g := m.holo_alt f g
  inner_eq Q f g := m.inner_eq Q f g
  generates γ := by
    obtain ⟨mm, nn, h⟩ := m.generates γ
    refine ⟨Sum.elim mm nn, fun f => ?_⟩
    rw [h, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl

namespace PeriodMarking

/-- A loop realising `P x` (on a nonempty preconnected surface). -/
def loop [PreconnectedSpace M] [Nonempty M] (p : PeriodMarking S κ) (x : κ ⊕ κ) : ChartLoop S :=
  (mem_loopPeriods_iff.1 (p.mem x)).choose

theorem chainIntegral_loop [PreconnectedSpace M] [Nonempty M] (p : PeriodMarking S κ)
    (x : κ ⊕ κ) : chainIntegral S (p.loop x) = p.P x :=
  (mem_loopPeriods_iff.1 (p.mem x)).choose_spec

/-- Realise a period marking by closed chart loops. -/
def toChainMarking [PreconnectedSpace M] [Nonempty M] (p : PeriodMarking S κ) :
    ChainMarking S κ where
  a i := p.loop (Sum.inl i)
  b i := p.loop (Sum.inr i)
  holo_alt f g := by
    simp only [chainIntegral_loop]
    exact p.holo_alt f g
  inner_eq Q f g := by
    simp only [chainIntegral_loop]
    exact p.inner_eq Q f g
  generates γ := by
    obtain ⟨c, hc⟩ := p.generates γ
    refine ⟨fun i => c (Sum.inl i), fun i => c (Sum.inr i), fun f => ?_⟩
    rw [hc, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [chainIntegral_loop]

/-- An embedded loop realising `P x`, given realisability. -/
def embLoop (p : PeriodMarking S κ) (h : ∀ x, EmbeddedRealisable S (p.P x)) (x : κ ⊕ κ) :
    EmbeddedLoop S :=
  (h x).choose

theorem chainIntegral_embLoop (p : PeriodMarking S κ) (h : ∀ x, EmbeddedRealisable S (p.P x))
    (x : κ ⊕ κ) : chainIntegral S (p.embLoop h x).toChartLoop = p.P x :=
  (h x).choose_spec

/-- **Reduction of T6 to realisation.** A period marking whose `2·card κ` functionals are all
periods of embedded C¹ loops is a symplectic marking. -/
def toSymplecticMarking (p : PeriodMarking S κ) (h : ∀ x, EmbeddedRealisable S (p.P x)) :
    SymplecticMarking S κ where
  a i := p.embLoop h (Sum.inl i)
  b i := p.embLoop h (Sum.inr i)
  holo_alt f g := by
    simp only [chainIntegral_embLoop]
    exact p.holo_alt f g
  inner_eq Q f g := by
    simp only [chainIntegral_embLoop]
    exact p.inner_eq Q f g
  generates γ := by
    obtain ⟨c, hc⟩ := p.generates γ
    refine ⟨fun i => c (Sum.inl i), fun i => c (Sum.inr i), fun f => ?_⟩
    rw [hc, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [chainIntegral_embLoop]

theorem toSymplecticMarking_A (p : PeriodMarking S κ) (h : ∀ x, EmbeddedRealisable S (p.P x))
    (i : κ) : (p.toSymplecticMarking h).A i = p.P (Sum.inl i) :=
  p.chainIntegral_embLoop h _

theorem toSymplecticMarking_B (p : PeriodMarking S κ) (h : ∀ x, EmbeddedRealisable S (p.P x))
    (i : κ) : (p.toSymplecticMarking h).B i = p.P (Sum.inr i) :=
  p.chainIntegral_embLoop h _

/-! ### The action of `Sp(2g, ℤ)` -/

variable [DecidableEq κ]

/-- The transformed functionals `P' x = Σ_y T x y • P y`. -/
def transformP (p : PeriodMarking S κ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (x : κ ⊕ κ) :
    holForms S →ₗ[ℂ] ℂ :=
  ∑ y, (T x y : ℂ) • p.P y

theorem transformP_vec (p : PeriodMarking S κ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ)
    (f : holForms S) : (fun x => p.transformP T x f) = castMat T *ᵥ fun y => p.P y f := by
  funext x
  simp [transformP, mulVec, dotProduct, castMat]

theorem transformP_mem (p : PeriodMarking S κ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (x : κ ⊕ κ) :
    p.transformP T x ∈ loopPeriods S := by
  refine AddSubgroup.sum_mem _ fun y _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (p.mem y) _

/-- **The `Sp(2g, ℤ)` action on period markings.** -/
def transform (p : PeriodMarking S κ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ)
    (hT : T ∈ symplecticGroup κ ℤ) : PeriodMarking S κ where
  P := p.transformP T
  mem := p.transformP_mem T
  holo_alt f g := by
    rw [transformP_vec, transformP_vec, symplPair_mulVec hT]
    exact p.holo_alt f g
  inner_eq Q f g := by
    rw [transformP_vec, p.inner_eq Q f g]
    have h := congrArg (fun v : κ ⊕ κ → ℂ => fun x => conj (v x)) (p.transformP_vec T g)
    simp only at h
    rw [h, conj_castMat_mulVec, symplPair_mulVec hT]
  generates γ := by
    obtain ⟨c, hc⟩ := p.generates γ
    refine ⟨c ᵥ* T⁻¹, fun f => ?_⟩
    have hinv : castMat T⁻¹ * castMat T = 1 := by
      rw [← castMat_mul, nonsing_inv_mul T (SymplecticGroup.symplectic_det hT), castMat_one]
    change chainIntegral S γ f =
      (fun x => ((c ᵥ* T⁻¹) x : ℂ)) ⬝ᵥ (fun x => p.transformP T x f)
    rw [hc, transformP_vec, cast_vecMul, dotProduct_mulVec, vecMul_vecMul, hinv, vecMul_one]
    rfl

theorem transform_P (p : PeriodMarking S κ) (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ)
    (hT : T ∈ symplecticGroup κ ℤ) (x : κ ⊕ κ) :
    (p.transform T hT).P x = ∑ y, (T x y : ℂ) • p.P y := rfl

end PeriodMarking

/-- **T6 from one chain marking and one good symplectic change of basis.** If some chain
marking `m` exists and some `T ∈ Sp(2g, ℤ)` makes every transformed period functional the
period of an embedded C¹ loop, then a `SymplecticMarking` exists. -/
theorem nonempty_symplecticMarking_of_transform [DecidableEq κ] (m : ChainMarking S κ)
    (T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ) (hT : T ∈ symplecticGroup κ ℤ)
    (h : ∀ x, EmbeddedRealisable S ((m.toPeriodMarking.transform T hT).P x)) :
    Nonempty (SymplecticMarking S κ) :=
  ⟨(m.toPeriodMarking.transform T hT).toSymplecticMarking h⟩

end ArithCoh.Theta
