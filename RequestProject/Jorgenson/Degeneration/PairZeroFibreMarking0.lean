module

public import RequestProject.Jorgenson.Degeneration.PairZeroSyncFay

/-!
# The eventual fibre marking `I₀` of the (2,1) pair: reduction

The member-0 base of `pairZeroSync pairZeroN₀` is `P¹` with `ι₀ = Empty`; its plumbed fibres
are the Tate tori `Fiber tateBase τ`. For `ι = Empty` all old-cycle fields of
`FibreMarkingInput` are vacuous, and the four remaining fields concern only the core circle
`coreLoop` (the A-loop) and the new B-loop `bNew`:

* `mkEmptyInput`: a `FibreMarkingInput` (any base with `ι = Empty`) from `bNew`, its crossing
  periods, and the three single-pair identities `HoloAlt₁`, `InnerEq₁`, `Generates₁`
  (`A f · B g − B f · A g = 0`, `⟨f, g⟩ = (i/2)(A f · conj B g − B f · conj A g)`, every closed
  chain period is `p A + q B`);
* `charA_inr_eq_zero`: the A-part of `char` at the new index is always `0` (NS along the core);
* `fibreChar_iff`: the characteristic identity of `I₀` holds iff `q(bNew) = 0`;
* **`pairZeroSyncFayCore_I₀Prop_iff`**: `I₀Prop` is *equivalent* to
  `∀ᶠ m, ∃ I : FibreMarkingInput …, q(I.bNew) = 0` (spin quadratic form of Codex's plumbed
  spin structure on the new B-loop), and `pairZeroSyncFayCore_I₀Prop_of`: it follows from
  `∀ᶠ m, ∃ bNew, crossing periods ∧ HoloAlt₁ ∧ InnerEq₁ ∧ Generates₁ ∧ q(bNew) = 0`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

section Generic

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := Empty) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
variable (m : ArithCoh.Theta.SymplecticMarking S Empty) (n : ℕ)

/-- The fibre atlas. -/
abbrev fibAtlas : FiniteHolAtlas (Fiber B (N.parameter n)) :=
  plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)

/-- The A-period functional (core circle). -/
abbrev coreA : ArithCoh.Theta.holForms (fibAtlas hcharts he₁ he₂ N n) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chainIntegral _
    (coreLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)).toChartLoop

/-- (α) for the single pair `(coreLoop, bNew)`. -/
def HoloAlt₁ (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n)) : Prop :=
  ∀ f g : ArithCoh.Theta.holForms (fibAtlas hcharts he₁ he₂ N n),
    coreA hcharts he₁ he₂ N n f * ArithCoh.Theta.chainIntegral _ bNew.toChartLoop g -
      ArithCoh.Theta.chainIntegral _ bNew.toChartLoop f * coreA hcharts he₁ he₂ N n g = 0

/-- (β) for the single pair `(coreLoop, bNew)`. -/
def InnerEq₁ (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n)) : Prop :=
  ∀ (Pt : ArithCoh.Theta.ChartPartition (fibAtlas hcharts he₁ he₂ N n))
    (f g : ArithCoh.Theta.holForms (fibAtlas hcharts he₁ he₂ N n)),
    ArithCoh.Theta.formInner _ Pt f g = (Complex.I / 2) *
      (coreA hcharts he₁ he₂ N n f * conj (ArithCoh.Theta.chainIntegral _ bNew.toChartLoop g) -
        ArithCoh.Theta.chainIntegral _ bNew.toChartLoop f * conj (coreA hcharts he₁ he₂ N n g))

/-- (γ) for the single pair `(coreLoop, bNew)`. -/
def Generates₁ (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n)) : Prop :=
  ∀ γ : ArithCoh.Theta.ChartLoop (fibAtlas hcharts he₁ he₂ N n), ∃ p q : ℤ, ∀ f,
    ArithCoh.Theta.chainIntegral _ γ f =
      (p : ℂ) * coreA hcharts he₁ he₂ N n f +
        (q : ℂ) * ArithCoh.Theta.chainIntegral _ bNew.toChartLoop f

/-- The crossing-period condition on `bNew`. -/
def CrossingPeriods (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n)) : Prop :=
  ∀ j, bNew.chain.integral (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j) =
    (N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n (Sum.inr ())).integral
      (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j)

/-- **A fibre-marking input for `ι = Empty`** from the new B-loop and its four genuine
conditions. -/
def mkEmptyInput (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n))
    (hcross : CrossingPeriods hcharts he₁ he₂ N D n bNew)
    (hα : HoloAlt₁ hcharts he₁ he₂ N n bNew) (hβ : InnerEq₁ hcharts he₁ he₂ N n bNew)
    (hγ : Generates₁ hcharts he₁ he₂ N n bNew) :
    FibreMarkingInput hcharts he₁ he₂ N D m n where
  aE i := i.elim
  bE i := i.elim
  bNew := bNew
  base_a i := i.elim
  base_b i := i.elim
  fay_a i := i.elim
  fay_b i := i.elim
  crossing_periods := hcross
  holo_alt f g := by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique]
    exact hα f g
  inner_eq Pt f g := by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique]
    exact hβ Pt f g
  generates γ := by
    obtain ⟨p, q, h⟩ := hγ γ
    refine ⟨fun _ => p, fun _ => q, fun f => ?_⟩
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique]
    exact h f

theorem mkEmptyInput_bNew (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas hcharts he₁ he₂ N n))
    (hcross : CrossingPeriods hcharts he₁ he₂ N D n bNew)
    (hα : HoloAlt₁ hcharts he₁ he₂ N n bNew) (hβ : InnerEq₁ hcharts he₁ he₂ N n bNew)
    (hγ : Generates₁ hcharts he₁ he₂ N n bNew) :
    (mkEmptyInput hcharts he₁ he₂ N D m n bNew hcross hα hβ hγ).bNew = bNew := rfl

/-- Conversely, every input gives the four single-pair conditions on its `bNew`. -/
theorem FibreMarkingInput.conditions₁ (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    CrossingPeriods hcharts he₁ he₂ N D n I.bNew ∧ HoloAlt₁ hcharts he₁ he₂ N n I.bNew ∧
      InnerEq₁ hcharts he₁ he₂ N n I.bNew ∧ Generates₁ hcharts he₁ he₂ N n I.bNew := by
  refine ⟨I.crossing_periods, fun f g => ?_, fun Pt f g => ?_, fun γ => ?_⟩
  · have h := I.holo_alt f g
    rwa [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique] at h
  · have h := I.inner_eq Pt f g
    rwa [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique] at h
  · obtain ⟨p, q, h⟩ := I.generates γ
    refine ⟨p (Sum.inr ()), q (Sum.inr ()), fun f => ?_⟩
    have h' := h f
    rwa [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_unique] at h'

end Generic

/-! ### The (2,1) pair -/

/-- The member-0 B-period data of the synchronized pair. -/
abbrev pzP₀ : FixedBPeriodData pairZeroN₀ (1 / 2) pairZero_hr₀ pairZero_hr1₀ :=
  pairZeroP₀ (1 / 2) pairZero_hr₀ pairZero_hr1₀

/-- The fibre atlas of the `m`-th member-0 fibre. -/
abbrev pzFib (m : ℕ) : FiniteHolAtlas (Fiber tateBase (pairZeroN₀.parameter m)) :=
  fibAtlas tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m

/-- Codex's plumbed spin structure on the `m`-th member-0 fibre. -/
abbrev pzSpin (m : ℕ) : SpinAtlas (pzFib m) :=
  plumbingSpinAtlas tateBase (pairZeroN₀.parameter m) tateP1Atlas tateP1Spin tateE1 tateE2
    tateP1_he₁ tateP1_he₂ tateP1_hcharts

/-- The spin quadratic form of `pzSpin m`. -/
abbrev pzQ (m : ℕ) (γ : ArithCoh.Theta.ImmersedLoop (pzFib m)) : ZMod 2 :=
  ArithCoh.Theta.spinQuadratic _ (spinCocycle (pzSpin m)) (spinData_spinCocycle (pzSpin m)) γ

/-- The fibre-marking inputs of the `m`-th member-0 fibre (the type of `I` in `I₀Prop`). -/
abbrev PZInput (m : ℕ) : Type :=
  FibreMarkingInput tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ tateP1EmptyMarking m

instance tateFiber_preconnected (τ : Parameter) : PreconnectedSpace (Fiber tateBase τ) := by
  haveI := tateFiber_connected τ
  infer_instance

/-- NS along the core: the A-part of `char` at the new index vanishes. -/
theorem charA_inr_eq_zero {m : ℕ} (I : PZInput m) : (I.char tateP1Spin).1 (Sum.inr ()) = 0 :=
  I.char_node tateP1Spin

theorem charB_inr {m : ℕ} (I : PZInput m) :
    (I.char tateP1Spin).2 (Sum.inr ()) = pzQ m I.bNew.toImmersedLoop := rfl

theorem zmod2_val_half_eq_zero_iff (a : ZMod 2) : ((a.val : ℝ) / 2 = 0) ↔ a = 0 := by
  constructor
  · intro h
    have h' : (a.val : ℝ) = 0 := by linarith
    have : a.val = 0 := by exact_mod_cast h'
    exact (ZMod.val_eq_zero a).mp this
  · rintro rfl; simp

/-- **The characteristic identity of `I₀` for one input is `q(bNew) = 0`.** -/
theorem fibreChar_iff {m : ℕ} (I : PZInput m) :
    ((pairZeroSync pairZeroN₀).pair.fibreα₀ =
        (fun j => (((I.char (pairZeroSync pairZeroN₀).pair.Q₀).1 j).val : ℝ) / 2) ∧
      (pairZeroSync pairZeroN₀).pair.fibreβ₀ =
        (fun j => (((I.char (pairZeroSync pairZeroN₀).pair.Q₀).2 j).val : ℝ) / 2)) ↔
      pzQ m I.bNew.toImmersedLoop = 0 := by
  change ((Sum.elim (fun e => e.elim) 0 : Empty ⊕ Unit → ℝ) =
        (fun j => (((I.char tateP1Spin).1 j).val : ℝ) / 2) ∧
      (Sum.elim (fun e => e.elim) 0 : Empty ⊕ Unit → ℝ) =
        (fun j => (((I.char tateP1Spin).2 j).val : ℝ) / 2)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h' := congrFun h (Sum.inr ())
    simp only [Sum.elim_inr, Pi.zero_apply] at h'
    rw [← charB_inr]
    exact (zmod2_val_half_eq_zero_iff _).mp h'.symm
  · intro hq
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rcases j with e | u
      · exact e.elim
      · cases u
        simp only [Sum.elim_inr, Pi.zero_apply]
        rw [charA_inr_eq_zero]; simp
    · rcases j with e | u
      · exact e.elim
      · cases u
        simp only [Sum.elim_inr, Pi.zero_apply]
        rw [charB_inr, hq]; simp

/-- **`I₀` is exactly: eventually some fibre-marking input has `q(bNew) = 0`.** -/
theorem pairZeroSyncFayCore_I₀Prop_iff :
    pairZeroSyncFayCore.I₀Prop ↔
      ∀ᶠ m in atTop, ∃ I : PZInput m, pzQ m I.bNew.toImmersedLoop = 0 := by
  unfold FayPairDataEvCore.I₀Prop
  constructor
  · intro h
    filter_upwards [h] with m ⟨I, hI⟩
    exact ⟨I, (fibreChar_iff I).mp hI⟩
  · intro h
    filter_upwards [h] with m ⟨I, hI⟩
    exact ⟨I, (fibreChar_iff I).mpr hI⟩

/-- **`I₀` from the single-pair conditions on a new B-loop with `q(bNew) = 0`.** -/
theorem pairZeroSyncFayCore_I₀Prop_of
    (h : ∀ᶠ m in atTop, ∃ bNew : ArithCoh.Theta.EmbeddedLoop (pzFib m),
      CrossingPeriods tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ m bNew ∧
      HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      pzQ m bNew.toImmersedLoop = 0) :
    pairZeroSyncFayCore.I₀Prop := by
  rw [pairZeroSyncFayCore_I₀Prop_iff]
  filter_upwards [h] with m ⟨bNew, hc, hα, hβ, hγ, hq⟩
  exact ⟨mkEmptyInput tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ tateP1EmptyMarking m
    bNew hc hα hβ hγ, hq⟩

/-- Conversely `I₀` gives such B-loops. -/
theorem exists_bNew_of_I₀Prop (h : pairZeroSyncFayCore.I₀Prop) :
    ∀ᶠ m in atTop, ∃ bNew : ArithCoh.Theta.EmbeddedLoop (pzFib m),
      CrossingPeriods tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ m bNew ∧
      HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m bNew ∧
      pzQ m bNew.toImmersedLoop = 0 := by
  rw [pairZeroSyncFayCore_I₀Prop_iff] at h
  filter_upwards [h] with m ⟨I, hI⟩
  obtain ⟨hc, hα, hβ, hγ⟩ := FibreMarkingInput.conditions₁ tateP1_hcharts tateP1_he₁ tateP1_he₂
    pairZeroN₀ pzP₀ tateP1EmptyMarking m I
  exact ⟨I.bNew, hc, hα, hβ, hγ, hI⟩

end ArithCoh.Jorgenson.Degeneration.PairZero
