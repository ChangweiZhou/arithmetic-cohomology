module

public import RequestProject.Jorgenson.Degeneration.TowerIntersectionSpike1
public import RequestProject.Theta.Surface.MarkingExistenceChain

/-!
# Route D endgame: a period marking from (S1) and a dual basis with standard cup matrix

`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`, §4.1 (lemma N8 `periodMarking_of_dualBasis`).

Setting: a compact connected surface `S`, closed chart loops `γ : κ ⊕ κ → ChartLoop S`
(A-loops `inl i`, B-loops `inr i`) with **(S1)** relative to `γ` (`SmoothExactRel S γ`), and a
**dual basis** (`DualBasis S γ`): closed `C^∞` real forms `ζ y` with

* `∫_{γ x} ζ y = δ_{xy}`;
* integral periods on every chart loop;
* standard cup matrix `∫ ζ x ∧ ζ y = stdCup x y` (`∫ ζ_{aᵢ} ∧ ζ_{bᵢ} = 1`).

Then the period functionals `chainIntegral S ∘ γ` form a `PeriodMarking`
(**`periodMarking_of_dualBasis`**). Proof:

* `Re (f dz) − Σ_x Re γ_x(f) ζ_x` has zero `γ`-periods, hence is exact by (S1)
  (`realPartForm_sub_exact`);
* so `Im ⟨f, g⟩ = ∫ Re f ∧ Re g = Σ stdCup Re Re` (`im_formInner_eq_std`), and the theta algebra
  `isRealAreaMatrix_of_im` gives (α) `holo_alt` and (β) `inner_eq`;
* (γ) `generates`: for a chart loop `δ`, with `c_x = ∫_δ ζ_x ∈ ℤ`, exactness gives
  `Re ∫_δ f = Σ c_x Re γ_x(f)`, and the same for `-i f`.

No Abel–Jacobi map modulo the lattice and no Hodge input is used (the Hodge input on the surface is
a *consequence* of (S1), `hodgeDecompositionExistsSmooth_of_smoothExactRel`).
-/

@[expose] public noncomputable section

open Set Complex Matrix
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDual

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

universe u

/-! ### The standard cup matrix -/

section Std

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The standard cup matrix** on `κ ⊕ κ`: `stdCup (inl i) (inr j) = δᵢⱼ`,
`stdCup (inr i) (inl j) = -δᵢⱼ`, `0` on the diagonal blocks. -/
def stdCup : κ ⊕ κ → κ ⊕ κ → ℝ
  | Sum.inl i, Sum.inr j => if i = j then 1 else 0
  | Sum.inr i, Sum.inl j => if i = j then -1 else 0
  | _, _ => 0

@[simp] theorem stdCup_inl_inl (i j : κ) : stdCup (Sum.inl i) (Sum.inl j) = 0 := rfl
@[simp] theorem stdCup_inr_inr (i j : κ) : stdCup (Sum.inr i) (Sum.inr j) = 0 := rfl
@[simp] theorem stdCup_inl_inr (i j : κ) :
    stdCup (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := rfl
@[simp] theorem stdCup_inr_inl (i j : κ) :
    stdCup (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := rfl

/-- `Σ_{x,y} stdCup x y u_x v_y` is the real symplectic pairing. -/
theorem sum_stdCup_real (u v : κ ⊕ κ → ℝ) :
    ∑ x, ∑ y, stdCup x y * u x * v y =
      ∑ i, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i)) := by
  simp only [Fintype.sum_sum_type, stdCup_inl_inl, stdCup_inr_inr, stdCup_inl_inr,
    stdCup_inr_inl, zero_mul, zero_add, add_zero, ite_mul, one_mul,
    neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `Σ_{x,y} stdCup x y u_x v_y = symplPair u v` (complex version). -/
theorem sum_stdCup_complex (u v : κ ⊕ κ → ℂ) :
    ∑ x, ∑ y, (stdCup x y : ℂ) * u x * v y = symplPair u v := by
  unfold symplPair
  simp only [Fintype.sum_sum_type, stdCup_inl_inl, stdCup_inr_inr, stdCup_inl_inr,
    stdCup_inr_inl, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
    apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_neg, ite_mul, one_mul,
    neg_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Std

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Linear combinations indexed by a finite type -/

namespace SmoothRealForm'

variable {K : Type} [Fintype K]

/-- `a − Σ_x c_x α_x`, for a finite index type (reindexing of `SmoothRealForm.comb`). -/
def combK (a : SmoothRealForm S) (c : K → ℝ) (α : K → SmoothRealForm S) : SmoothRealForm S :=
  SmoothRealForm.comb a (c ∘ (Fintype.equivFin K).symm) (α ∘ (Fintype.equivFin K).symm)

theorem combK_coeff (a : SmoothRealForm S) (c : K → ℝ) (α : K → SmoothRealForm S) (i : S.ι)
    (z : ℂ) : (combK a c α).coeff i z = a.coeff i z - ∑ x, c x • (α x).coeff i z := by
  rw [combK, SmoothRealForm.comb_coeff]
  congr 1
  exact (Fintype.equivFin K).symm.sum_comp (fun x => c x • (α x).coeff i z)

theorem combK_isClosedForm {a : SmoothRealForm S} (ha : a.IsClosedForm) (c : K → ℝ)
    {α : K → SmoothRealForm S} (hα : ∀ x, (α x).IsClosedForm) : (combK a c α).IsClosedForm :=
  SmoothRealForm.comb_isClosedForm ha _ fun _ => hα _

theorem chainPeriod_combK (a : SmoothRealForm S) (c : K → ℝ) (α : K → SmoothRealForm S) {m : ℕ}
    (C : ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain S m) :
    (combK a c α).chainPeriod C = a.chainPeriod C - ∑ x, c x * (α x).chainPeriod C := by
  rw [combK, SmoothRealForm.chainPeriod_comb]
  congr 1
  exact (Fintype.equivFin K).symm.sum_comp (fun x => c x * (α x).chainPeriod C)

theorem formWedge_combK_left [CompactSpace M] (P : ChartPartition S) (a : SmoothRealForm S)
    (c : K → ℝ) (α : K → SmoothRealForm S) (X : SmoothRealForm S) :
    formWedge S P (combK a c α) X = formWedge S P a X - ∑ x, c x * formWedge S P (α x) X := by
  rw [combK, formWedge_comb_left]
  congr 1
  exact (Fintype.equivFin K).symm.sum_comp (fun x => c x * formWedge S P (α x) X)

end SmoothRealForm'

open SmoothRealForm'

/-! ### Exact forms -/

/-- A form with a primitive (in the sense of `SmoothExactRel`) has zero periods on chart loops. -/
theorem chainPeriod_eq_zero_of_primitive (α : SmoothRealForm S) (φ : M → ℝ)
    (hφ : ∀ i, ∀ z ∈ (S.chart i).target, HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z) z)
    (δ : ChartLoop S) : α.chainPeriod δ.chain = 0 := by
  have h := sum_period_sub_re_chainIntegral_eq_zero α.coeff
    (fun i => (α.smooth i).continuousOn) 0 φ (fun i z hz => by
      have : ((0 : holForms S) : S.ι → ℂ → ℂ) i z = 0 := rfl
      rw [this, map_zero, sub_zero]
      exact hφ i z hz) δ
  have h0 : (chainIntegral S δ (0 : holForms S)).re = 0 := by simp
  rw [h0, sub_zero] at h
  exact h

/-- A primitive in the sense of `SmoothExactRel` is chart-smooth and `α = dφ`. -/
theorem exists_dForm_of_primitive (α : SmoothRealForm S) (φ : M → ℝ)
    (hφ : ∀ i, ∀ z ∈ (S.chart i).target, HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z) z) :
    ∃ hs : ChartSmooth S φ, ∀ i, ∀ z ∈ (S.chart i).target, α.coeff i z = (dForm φ hs).coeff i z := by
  have hsm : ChartSmooth S φ := fun i => by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen (S.chart i).open_target]
    refine ⟨fun z hz => (hφ i z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact (α.smooth i).congr fun z hz => (hφ i z hz).fderiv
  exact ⟨hsm, fun i z hz => (hφ i z hz).fderiv.symm⟩

/-! ### Dual bases -/

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable (S) in
/-- **A dual basis of closed forms for the loops `γ`, with standard cup matrix and integral
periods** (`TOWER_INTERSECTION_DESIGN.md` §4.1). -/
structure DualBasis (γ : κ ⊕ κ → ChartLoop S) where
  /-- The forms. -/
  ζ : κ ⊕ κ → SmoothRealForm S
  closed : ∀ y, (ζ y).IsClosedForm
  /-- Duality: `∫_{γ x} ζ y = δ_{xy}`. -/
  dual : ∀ x y, (ζ y).chainPeriod (γ x).chain = if x = y then 1 else 0
  /-- Integral periods on every chart loop. -/
  integral : ∀ y (δ : ChartLoop S), ∃ n : ℤ, (ζ y).chainPeriod δ.chain = n
  /-- A smooth chart partition computing the cup products. -/
  P : SmoothChartPartition S
  /-- **The cup matrix is standard.** -/
  cup : ∀ x y, formWedge S P.toChartPartition (ζ x) (ζ y) = stdCup x y

section Endgame

variable {γ : κ ⊕ κ → ChartLoop S}

/-- The real periods `Re γ_x(f)`. -/
abbrev rePer (γ : κ ⊕ κ → ChartLoop S) (f : holForms S) (x : κ ⊕ κ) : ℝ :=
  (chainIntegral S (γ x) f).re

/-- `Re (f dz) − Σ_x Re γ_x(f) ζ_x`. -/
def resid (D : DualBasis S γ) (f : holForms S) : SmoothRealForm S :=
  combK (realPartForm f).toSmooth (rePer γ f) D.ζ

theorem resid_isClosedForm (D : DualBasis S γ) (f : holForms S) : (resid D f).IsClosedForm :=
  combK_isClosedForm (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)) _ D.closed

theorem chainPeriod_resid (D : DualBasis S γ) (f : holForms S) (δ : ChartLoop S) :
    (resid D f).chainPeriod δ.chain =
      (chainIntegral S δ f).re - ∑ x, rePer γ f x * (D.ζ x).chainPeriod δ.chain := by
  rw [resid, chainPeriod_combK, chainPeriod_realPartForm_toSmooth]

theorem chainPeriod_resid_loops (D : DualBasis S γ) (f : holForms S) (y : κ ⊕ κ) :
    (resid D f).chainPeriod (γ y).chain = 0 := by
  rw [chainPeriod_resid]
  simp only [D.dual, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ y, if_pos (Finset.mem_univ _), sub_self]

/-- **`Re (f dz) − Σ_x Re γ_x(f) ζ_x` is exact under (S1).** -/
theorem realPartForm_sub_exact (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) (f : holForms S) :
    ∃ φ : M → ℝ, ∃ hφ : ChartSmooth S φ, ∀ i, ∀ z ∈ (S.chart i).target,
      (resid D f).coeff i z = (dForm φ hφ).coeff i z := by
  obtain ⟨φ, hφ⟩ := hS1 _ (resid_isClosedForm D f) (chainPeriod_resid_loops D f)
  obtain ⟨hs, h⟩ := exists_dForm_of_primitive _ φ hφ
  exact ⟨φ, hs, h⟩

/-- **The real periods of `f` on any chart loop** are the integral combination
`Σ_x (∫_δ ζ_x) Re γ_x(f)`. -/
theorem re_chainIntegral_eq (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) (f : holForms S)
    (δ : ChartLoop S) :
    (chainIntegral S δ f).re = ∑ x, rePer γ f x * (D.ζ x).chainPeriod δ.chain := by
  obtain ⟨φ, hφ⟩ := hS1 _ (resid_isClosedForm D f) (chainPeriod_resid_loops D f)
  have h := chainPeriod_eq_zero_of_primitive _ φ hφ δ
  rw [chainPeriod_resid, sub_eq_zero] at h
  exact h

variable [CompactSpace M] [T2Space M]

/-- `∫ Re (f dz) ∧ X = Σ_x Re γ_x(f) ∫ ζ_x ∧ X` for closed `X`. -/
theorem formWedge_realPartForm_expand' (hS1 : SmoothExactRel S γ) (D : DualBasis S γ)
    (f : holForms S) (X : SmoothRealForm S) (hX : X.IsClosedForm) :
    formWedge S D.P.toChartPartition (realPartForm f).toSmooth X =
      ∑ x, rePer γ f x * formWedge S D.P.toChartPartition (D.ζ x) X := by
  obtain ⟨φ, hφ, hex⟩ := realPartForm_sub_exact hS1 D f
  have h1 := formWedge_combK_left D.P.toChartPartition (realPartForm f).toSmooth (rePer γ f) D.ζ X
  rw [← resid, formWedge_congr_left _ X hex, formWedge_dForm_eq_zero D.P hφ X hX] at h1
  linarith

/-- **`Im ⟨f, g⟩ = Σ_{x,y} stdCup x y Re γ_x(f) Re γ_y(g)`.** -/
theorem im_formInner_eq_std (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) (f g : holForms S) :
    (formInner S D.P.toChartPartition f g).im =
      ∑ x, ∑ y, stdCup x y * rePer γ f x * rePer γ g y := by
  have hg := RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm g)
  rw [← formWedge_realPartForm, formWedge_realPartForm_expand' hS1 D f _ hg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [formWedge_antisymm, formWedge_realPartForm_expand' hS1 D g _ (D.closed x), mul_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [formWedge_antisymm, D.cup]
  ring

/-- The real area matrix in `Fin n` form (reindexing `κ ⊕ κ ≃ Fin n`). -/
theorem isRealAreaMatrix_std (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) :
    IsRealAreaMatrix (fun r => chainIntegral S (γ ((Fintype.equivFin (κ ⊕ κ)).symm r)))
      (fun r s => stdCup ((Fintype.equivFin (κ ⊕ κ)).symm r) ((Fintype.equivFin (κ ⊕ κ)).symm s)) := by
  set e := Fintype.equivFin (κ ⊕ κ)
  refine isRealAreaMatrix_of_im _ _ D.P.toChartPartition fun f g => ?_
  rw [im_formInner_eq_std hS1 D f g]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (e.symm.sum_comp (fun y => stdCup (e.symm r) y * rePer γ f (e.symm r) * rePer γ g y)).symm

theorem dot_std_eq (u v : κ ⊕ κ → ℂ) :
    (fun r => u ((Fintype.equivFin (κ ⊕ κ)).symm r)) ⬝ᵥ
      ((Matrix.of fun r s => stdCup ((Fintype.equivFin (κ ⊕ κ)).symm r)
        ((Fintype.equivFin (κ ⊕ κ)).symm s)).map ((↑) : ℝ → ℂ) *ᵥ
        fun s => v ((Fintype.equivFin (κ ⊕ κ)).symm s)) = symplPair u v := by
  set e := Fintype.equivFin (κ ⊕ κ)
  rw [← sum_stdCup_complex]
  simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

variable [PreconnectedSpace M] [Nonempty M]

/-- **(γ) for the loops of a dual basis.** -/
theorem generates_of_dualBasis (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) (δ : ChartLoop S) :
    ∃ c : κ ⊕ κ → ℤ, ∀ f : holForms S,
      chainIntegral S δ f = ∑ x, (c x : ℂ) * chainIntegral S (γ x) f := by
  choose c hc using fun x => D.integral x δ
  refine ⟨c, fun f => ?_⟩
  have hre := re_chainIntegral_eq hS1 D f δ
  have him := re_chainIntegral_eq hS1 D (-I • f) δ
  simp only [rePer, map_smul, smul_eq_mul, hc] at hre him
  apply Complex.ext
  · rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_re, mul_comm]
  · have h1 : ∀ w : ℂ, (-I * w).re = w.im := fun w => by simp [Complex.mul_re]
    simp only [h1] at him
    rw [him, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.mul_im, mul_comm]

/-- **Lemma N8 (`periodMarking_of_dualBasis`).** Under (S1) relative to `γ` and a dual basis with
standard cup matrix and integral periods, the period functionals of the loops `γ` form a
`PeriodMarking`. -/
theorem periodMarking_of_dualBasis (hS1 : SmoothExactRel S γ) (D : DualBasis S γ) :
    ∃ p : PeriodMarking S κ, ∀ x, p.P x = chainIntegral S (γ x) := by
  set e := Fintype.equivFin (κ ⊕ κ)
  obtain ⟨hβ, hα⟩ := isRealAreaMatrix_std hS1 D
  refine ⟨{ P := fun x => chainIntegral S (γ x)
            mem := fun x => chainIntegral_mem_loopPeriods (γ x)
            holo_alt := fun f g => ?_
            inner_eq := fun Q f g => ?_
            generates := generates_of_dualBasis hS1 D }, fun _ => rfl⟩
  · have h := hα f g
    rw [← dot_std_eq]
    exact h
  · rw [hβ Q f g, ← dot_std_eq (fun x => chainIntegral S (γ x) f)
      (fun x => conj (chainIntegral S (γ x) g))]
    rfl

end Endgame

end ArithCoh.Jorgenson.Degeneration.TowerDual
