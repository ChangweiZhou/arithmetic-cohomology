module

public import RequestProject.Jorgenson.Degeneration.TowerDualEndgame
public import RequestProject.Jorgenson.Degeneration.TowerFay3Data

/-!
# Route D (part (a), first step, on the base level): a dual basis of a marked surface

For a symplectic marking `m` of a compact surface `S` with (S1) relative to its loops and
`2 · card κ = 2 · genus S` (as on every `TowerFay3` level, `T.exact`), the real period map is
bijective (spike); the forms `ζ y = Re f_y` with `Re ∫_{γ x} f_y = δ_{xy}` are a **`DualBasis`**
of the marking loops for every smooth chart partition (**`dualBasis_of_marking`**):

* duality: by construction;
* integral periods on every chart loop: from (γ) `m.generates`;
* cup matrix `stdCup`: `∫ Re f ∧ Re g = Im ⟨f, g⟩` (`formWedge_realPartForm`), then (β)
  `m.inner_eq` and the real part of (α) `m.holo_alt` give
  `Im ⟨f, g⟩ = Σᵢ (Re Aᵢf Re Bᵢg − Re Bᵢf Re Aᵢg)` (`im_formInner_eq_marking`).

These are L's dual forms of `TOWER_INTERSECTION_DESIGN.md` §4.2 (old directions), before the
cut-off near the disks and the transfer to the fibre.
-/

@[expose] public noncomputable section

open Set Complex
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerDual


variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The bilinear relation of a marking for real parts**:
`Im ⟨f, g⟩ = Σᵢ (Re Aᵢf · Re Bᵢg − Re Bᵢf · Re Aᵢg)`. -/
theorem im_formInner_eq_marking (m : SymplecticMarking S κ) (P : ChartPartition S)
    (f g : holForms S) :
    (formInner S P f g).im = ∑ i, ((m.A i f).re * (m.B i g).re - (m.B i f).re * (m.A i g).re) := by
  have h1 := m.inner_eq P f g
  have h2 := congrArg Complex.re (m.holo_alt f g)
  simp only [Complex.re_sum, Complex.zero_re] at h2
  have hI : ∀ w : ℂ, ((I / 2) * w).im = w.re / 2 := fun w => by
    simp [Complex.mul_im]; ring
  have h2' : ∑ i, ((chainIntegral S (m.a i).toChartLoop f * chainIntegral S (m.b i).toChartLoop g -
      chainIntegral S (m.b i).toChartLoop f * chainIntegral S (m.a i).toChartLoop g).re / 2) = 0 := by
    rw [← Finset.sum_div, h2, zero_div]
  rw [h1, hI, Complex.re_sum, Finset.sum_div]
  rw [Finset.sum_congr rfl (g := fun i =>
      ((m.A i f).re * (m.B i g).re - (m.B i f).re * (m.A i g).re) -
      (chainIntegral S (m.a i).toChartLoop f * chainIntegral S (m.b i).toChartLoop g -
        chainIntegral S (m.b i).toChartLoop f * chainIntegral S (m.a i).toChartLoop g).re / 2)
    fun i _ => by
      simp only [SymplecticMarking.A_apply, SymplecticMarking.B_apply, Complex.sub_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring]
  rw [Finset.sum_sub_distrib, h2', sub_zero]

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- The real-period isomorphism of the marking loops. -/
def rePeriodEquiv (m : SymplecticMarking S κ) (hS1 : SmoothExactRel S (markingLoops m))
    (hcard : Fintype.card (κ ⊕ κ) = 2 * genus S) : holForms S ≃ₗ[ℝ] (κ ⊕ κ → ℝ) :=
  LinearEquiv.ofBijective (rePeriodMap (markingLoops m))
    ⟨rePeriodMap_injective _ hS1, rePeriodMap_surjective _ hS1 hcard⟩

/-- The holomorphic form with real marking periods `δ_y`. -/
def dualHol (m : SymplecticMarking S κ) (hS1 : SmoothExactRel S (markingLoops m))
    (hcard : Fintype.card (κ ⊕ κ) = 2 * genus S) (y : κ ⊕ κ) : holForms S :=
  (rePeriodEquiv m hS1 hcard).symm (Pi.single y 1)

theorem re_dualHol (m : SymplecticMarking S κ) (hS1 : SmoothExactRel S (markingLoops m))
    (hcard : Fintype.card (κ ⊕ κ) = 2 * genus S) (x y : κ ⊕ κ) :
    (chainIntegral S (markingLoops m x) (dualHol m hS1 hcard y)).re = if x = y then 1 else 0 := by
  have h := congrFun ((rePeriodEquiv m hS1 hcard).apply_symm_apply (Pi.single y 1)) x
  change rePeriodMap (markingLoops m) (dualHol m hS1 hcard y) x = _ at h
  rw [rePeriodMap_apply] at h
  rw [h, Pi.single_apply]

/-- **The dual basis of a marked surface** (Hodge from (S1)): `ζ y = Re f_y`. -/
def dualBasisOfMarking (m : SymplecticMarking S κ) (hS1 : SmoothExactRel S (markingLoops m))
    (hcard : Fintype.card (κ ⊕ κ) = 2 * genus S) (P : SmoothChartPartition S) :
    DualBasis S (markingLoops m) where
  ζ y := (realPartForm (dualHol m hS1 hcard y)).toSmooth
  closed y := RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm _)
  dual x y := by rw [chainPeriod_realPartForm_toSmooth, re_dualHol]
  integral y δ := by
    obtain ⟨a, b, hab⟩ := m.generates δ
    refine ⟨∑ i, (a i * (if Sum.inl i = y then 1 else 0) + b i * (if Sum.inr i = y then 1 else 0)),
      ?_⟩
    rw [chainPeriod_realPartForm_toSmooth, hab, Complex.re_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := re_dualHol m hS1 hcard (Sum.inl i) y
    have hb := re_dualHol m hS1 hcard (Sum.inr i) y
    change (chainIntegral S (m.a i).toChartLoop _).re = _ at ha
    change (chainIntegral S (m.b i).toChartLoop _).re = _ at hb
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, ha, hb]
  P := P
  cup x y := by
    rw [formWedge_realPartForm, im_formInner_eq_marking m]
    have ha := fun i z => re_dualHol m hS1 hcard (Sum.inl i) z
    have hb := fun i z => re_dualHol m hS1 hcard (Sum.inr i) z
    simp only [SymplecticMarking.A_apply, SymplecticMarking.B_apply]
    change ∑ i, ((chainIntegral S (markingLoops m (Sum.inl i)) _).re *
        (chainIntegral S (markingLoops m (Sum.inr i)) _).re -
      (chainIntegral S (markingLoops m (Sum.inr i)) _).re *
        (chainIntegral S (markingLoops m (Sum.inl i)) _).re) = _
    simp only [ha, hb]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [stdCup, Finset.sum_ite_eq, eq_comm] <;> split_ifs <;> simp

/-- The dual basis exists for every smooth chart partition. -/
theorem nonempty_dualBasis_of_marking (m : SymplecticMarking S κ)
    (hS1 : SmoothExactRel S (markingLoops m)) (hcard : Fintype.card (κ ⊕ κ) = 2 * genus S)
    (P : SmoothChartPartition S) : Nonempty (DualBasis S (markingLoops m)) :=
  ⟨dualBasisOfMarking m hS1 hcard P⟩

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
