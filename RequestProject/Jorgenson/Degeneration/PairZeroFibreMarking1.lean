module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0

/-!
# The eventual fibre marking `I₁` of the (2,1) pair: reduction

Member 1 of `pairZeroSync pairZeroN₀` is the marked flat torus (`torusBase 1`,
`torusBaseAtlas 1`, `ι₁ = Unit`, marking `syncMB₁ = torusMarking …`, Fay data
`syncN₁ = torusSeeds 1`, `syncP₁ = torusBPeriods 1 (1/2)`); its plumbed fibres have genus 2.

## Generic (any base with `ι = Unit`)

* `liftLoop`: an embedded loop of the base atlas whose chain is (the base reading of) a chain of
  the exterior atlas is an embedded loop of the exterior atlas; `toBaseLoop_liftLoop`.
* `HoloAlt₂`, `InnerEq₂`, `Generates₂`: the three analytic conditions (α), (β), (γ) of
  `SymplecticMarking` for the two pairs `(pushLoop aE, pushLoop bE)`, `(coreLoop, bNew)` of the
  genus-2 fibre, written out with two explicit terms; `CrossingPeriods₁`.
* `mkUnitInput`: a `FibreMarkingInput` from exterior loops `aE`, `bE`, `bNew`, the four
  old-cycle identities, `CrossingPeriods₁` and `HoloAlt₂ ∧ InnerEq₂ ∧ Generates₂`;
  conversely `FibreMarkingInput.conditions₂`.

## The torus (proved)

* `extALoop`, `extBLoop : EmbeddedLoop (extAtlas 1 one_pos)`: the base A- and B-loops of the torus,
  lying in the exterior, with chains **literally** Codex's `aChain`, `bChain`
  (`extALoop_chain`, `extBLoop_chain`), forgetting to `torusALoop`, `torusBLoop`
  (`toBaseLoop_extALoop`, `toBaseLoop_extBLoop`). Hence `base_a`, `base_b`, `fay_a`, `fay_b`
  hold (`pz1_base_a`, …).

## The reduction for the (2,1) pair

* `pz1_charOld`: for every input, the old part of `char` vanishes (the base spin structure
  `(true, true)` is `0` on `torusALoop`, `torusBLoop`);
* `pz1_charA_inr`: NS along the core;
* `fibreChar₁_iff`: the characteristic identity of `I₁` holds iff `q(bNew) = 0`;
* **`pairZeroSyncFayCore_I₁Prop_iff`**: `I₁Prop ↔ ∀ᶠ m, ∃ I : PZ1Input m, q(I.bNew) = 0`;
* **`pairZeroSyncFayCore_I₁Prop_of`**: `I₁Prop` follows from
  `∀ᶠ m, ∃ bNew, CrossingPeriods₁ ∧ HoloAlt₂ ∧ InnerEq₂ ∧ Generates₂ ∧ q(bNew) = 0`
  (with `aE = extALoop`, `bE = extBLoop`), and `exists_bNew_of_I₁Prop` is the converse.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

/-! ### Lifting base loops to the exterior atlas -/

section Lift

variable {X : Type} [TopologicalSpace X] (S : FiniteHolAtlas X) (U : TopologicalSpace.Opens X)
  (hU : Nonempty U)

/-- **An embedded loop of the base atlas running in `U` is an embedded loop of the open atlas**,
given a chain of the open atlas reading as its chain. -/
def liftLoop (γ : ArithCoh.Theta.EmbeddedLoop S) (C : ChartChain (openAtlas S U hU) γ.len)
    (hcl : C.finish = C.start) (hC : toBaseChain S U hU C = γ.chain) :
    ArithCoh.Theta.EmbeddedLoop (openAtlas S U hU) where
  len := γ.len
  chain := C
  closed := hcl
  regular k t ht := by
    have h := γ.regular k t ht
    rw [← hC] at h
    exact h
  velocity_join k := by
    have hz : C.curve k.castSucc 1 ∈
        (transition (openAtlas S U hU).chart (C.index k.castSucc) (C.index k.succ)).source := by
      refine ⟨C.mem _ (by simp), ?_⟩
      have h1 : ((openAtlas S U hU).chart (C.index k.castSucc)).symm (C.curve k.castSucc 1) ∈
          ((openAtlas S U hU).chart (C.index k.succ)).source := by
        rw [C.join k]
        exact ((openAtlas S U hU).chart _).map_target (C.mem _ (by simp))
      exact h1
    rw [openTransition_deriv S U hU _ _ hz]
    have h := γ.velocity_join k
    rw [← hC] at h
    exact h
  velocity_seam := by
    have hz : C.curve (Fin.last γ.len) 1 ∈
        (transition (openAtlas S U hU).chart (C.index (Fin.last γ.len)) (C.index 0)).source := by
      refine ⟨C.mem _ (by simp), ?_⟩
      have h1 : C.finish ∈ ((openAtlas S U hU).chart (C.index 0)).source := by
        rw [hcl]
        exact ((openAtlas S U hU).chart _).map_target (C.mem _ (by simp))
      exact h1
    rw [openTransition_deriv S U hU _ _ hz]
    have h := γ.velocity_seam
    rw [← hC] at h
    exact h
  injective k l s t hs ht h := by
    have hs' : s ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self hs
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self ht
    have h' := congrArg Subtype.val h
    rw [openChart_symm_val S U hU _ (C.mem k hs'), openChart_symm_val S U hU _ (C.mem l ht')] at h'
    have := γ.injective k l s t hs ht
    rw [← hC] at this
    exact this h'

@[simp] theorem liftLoop_chain (γ : ArithCoh.Theta.EmbeddedLoop S)
    (C : ChartChain (openAtlas S U hU) γ.len) (hcl : C.finish = C.start)
    (hC : toBaseChain S U hU C = γ.chain) : (liftLoop S U hU γ C hcl hC).chain = C := rfl

@[simp] theorem liftLoop_len (γ : ArithCoh.Theta.EmbeddedLoop S)
    (C : ChartChain (openAtlas S U hU) γ.len) (hcl : C.finish = C.start)
    (hC : toBaseChain S U hU C = γ.chain) : (liftLoop S U hU γ C hcl hC).len = γ.len := rfl

/-- **The lifted loop forgets back to the base loop.** -/
theorem toBaseLoop_liftLoop (γ : ArithCoh.Theta.EmbeddedLoop S)
    (C : ChartChain (openAtlas S U hU) γ.len) (hcl : C.finish = C.start)
    (hC : toBaseChain S U hU C = γ.chain) :
    toBaseLoop S U hU (liftLoop S U hU γ C hcl hC) = γ := by
  obtain ⟨⟨⟨len, chain, closed⟩, reg, vj, vs⟩, inj⟩ := γ
  dsimp only at C hcl hC
  subst hC
  rfl

end Lift

/-! ### The exterior A- and B-loops of the marked torus -/

theorem chartChain_ext {X : Type} [TopologicalSpace X] {S : FiniteHolAtlas X} {n : ℕ}
    {C C' : ChartChain S n} (hi : C.index = C'.index) (hc : C.curve = C'.curve) : C = C' := by
  obtain ⟨i, c, _, _, _⟩ := C
  obtain ⟨i', c', _, _, _⟩ := C'
  dsimp only at hi hc
  subst hi hc
  rfl

section TorusExterior

variable (b : ℝ) (hb : 0 < b)

theorem toBaseChain_aChain :
    toBaseChain (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty (aChain b hb) =
      (torusALoop b hb).chain := by
  have hi : (aChain b hb).index = (torusALoop b hb).chain.index := by
    funext k
    fin_cases k <;> rfl
  have hc : (aChain b hb).curve = (torusALoop b hb).chain.curve := by
    funext k t
    fin_cases k
    · change seg _ _ t = lineSeg _ _ t
      simp [seg, lineSeg, aW, aD, torusAData]
    · change seg _ _ t = lineSeg _ _ t
      simp only [seg, lineSeg, aW, aD, torusAData]
      push_cast
      ring
  exact chartChain_ext hi hc

theorem toBaseChain_bChain :
    toBaseChain (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty (bChain b hb) =
      (torusBLoop b hb).chain := by
  have hi : (bChain b hb).index = (torusBLoop b hb).chain.index := by
    funext k
    fin_cases k <;> rfl
  have hc : (bChain b hb).curve = (torusBLoop b hb).chain.curve := by
    funext k t
    fin_cases k
    · change seg _ _ t = lineSeg _ _ t
      simp [seg, lineSeg, bW, bD, torusBData]
    · change seg _ _ t = lineSeg _ _ t
      simp only [seg, lineSeg, bW, bD, torusBData]
      push_cast
      ring
  exact chartChain_ext hi hc

/-- **The torus A-loop in the exterior**: chain `aChain`. -/
def extALoop : ArithCoh.Theta.EmbeddedLoop (extAtlas b hb) :=
  liftLoop (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty (torusALoop b hb)
    (aChain b hb) (aChain_closed b hb) (toBaseChain_aChain b hb)

/-- **The torus B-loop in the exterior**: chain `bChain`. -/
def extBLoop : ArithCoh.Theta.EmbeddedLoop (extAtlas b hb) :=
  liftLoop (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty (torusBLoop b hb)
    (bChain b hb) (bChain_closed b hb) (toBaseChain_bChain b hb)

theorem extALoop_len : (extALoop b hb).len = 1 := rfl
theorem extBLoop_len : (extBLoop b hb).len = 1 := rfl
theorem extALoop_chain : (extALoop b hb).chain = aChain b hb := rfl
theorem extBLoop_chain : (extBLoop b hb).chain = bChain b hb := rfl

theorem toBaseLoop_extALoop :
    toBaseLoop (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty
      (extALoop b hb) = torusALoop b hb :=
  toBaseLoop_liftLoop _ _ _ _ _ _ _

theorem toBaseLoop_extBLoop :
    toBaseLoop (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty
      (extBLoop b hb) = torusBLoop b hb :=
  toBaseLoop_liftLoop _ _ _ _ _ _ _

end TorusExterior

/-! ### The single-`Unit` reduction (any base with `ι = Unit`) -/

section Generic

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := Unit) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
variable (m : ArithCoh.Theta.SymplecticMarking S Unit) (n : ℕ)

/-- The fibre atlas (`ι = Unit`). -/
abbrev fibAtlas₁ : FiniteHolAtlas (Fiber B (N.parameter n)) :=
  plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)

/-- The exterior atlas of the base. -/
abbrev extAt : FiniteHolAtlas B.exterior := openAtlas S B.exterior B.exterior_nonempty

/-- The period functional of an embedded loop of the fibre. -/
abbrev perF (γ : ArithCoh.Theta.EmbeddedLoop (fibAtlas₁ hcharts he₁ he₂ N n)) :
    ArithCoh.Theta.holForms (fibAtlas₁ hcharts he₁ he₂ N n) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chainIntegral _ γ.toChartLoop

/-- The pushed old loop. -/
abbrev pushF (γ : ArithCoh.Theta.EmbeddedLoop (extAt (S := S) (B := B))) :
    ArithCoh.Theta.EmbeddedLoop (fibAtlas₁ hcharts he₁ he₂ N n) :=
  pushLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) γ

/-- The core circle of the `n`-th fibre. -/
abbrev coreF : ArithCoh.Theta.EmbeddedLoop (fibAtlas₁ hcharts he₁ he₂ N n) :=
  coreLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)

variable (aE bE : ArithCoh.Theta.EmbeddedLoop (extAt (S := S) (B := B)))
variable (bNew : ArithCoh.Theta.EmbeddedLoop (fibAtlas₁ hcharts he₁ he₂ N n))

/-- (α) on the genus-2 fibre for the pairs `(push aE, push bE)`, `(core, bNew)`. -/
def HoloAlt₂ : Prop :=
  ∀ f g : ArithCoh.Theta.holForms (fibAtlas₁ hcharts he₁ he₂ N n),
    (perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n aE) f *
          perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n bE) g -
        perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n bE) f *
          perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n aE) g) +
      (perF hcharts he₁ he₂ N n (coreF hcharts he₁ he₂ N n) f *
          perF hcharts he₁ he₂ N n bNew g -
        perF hcharts he₁ he₂ N n bNew f *
          perF hcharts he₁ he₂ N n (coreF hcharts he₁ he₂ N n) g) = 0

/-- (β) on the genus-2 fibre. -/
def InnerEq₂ : Prop :=
  ∀ (Pt : ArithCoh.Theta.ChartPartition (fibAtlas₁ hcharts he₁ he₂ N n))
    (f g : ArithCoh.Theta.holForms (fibAtlas₁ hcharts he₁ he₂ N n)),
    ArithCoh.Theta.formInner _ Pt f g = (Complex.I / 2) *
      ((perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n aE) f *
            conj (perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n bE) g) -
          perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n bE) f *
            conj (perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n aE) g)) +
        (perF hcharts he₁ he₂ N n (coreF hcharts he₁ he₂ N n) f *
            conj (perF hcharts he₁ he₂ N n bNew g) -
          perF hcharts he₁ he₂ N n bNew f *
            conj (perF hcharts he₁ he₂ N n (coreF hcharts he₁ he₂ N n) g)))

/-- (γ) on the genus-2 fibre. -/
def Generates₂ : Prop :=
  ∀ γ : ArithCoh.Theta.ChartLoop (fibAtlas₁ hcharts he₁ he₂ N n), ∃ p₁ q₁ p₂ q₂ : ℤ, ∀ f,
    ArithCoh.Theta.chainIntegral _ γ f =
      ((p₁ : ℂ) * perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n aE) f +
          (q₁ : ℂ) * perF hcharts he₁ he₂ N n (pushF hcharts he₁ he₂ N n bE) f) +
        ((p₂ : ℂ) * perF hcharts he₁ he₂ N n (coreF hcharts he₁ he₂ N n) f +
          (q₂ : ℂ) * perF hcharts he₁ he₂ N n bNew f)

/-- The crossing-period condition on `bNew` (`ι = Unit`). -/
def CrossingPeriods₁ : Prop :=
  ∀ j, bNew.chain.integral (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j) =
    (N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n (Sum.inr ())).integral
      (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j)

theorem sum_unit_sum {M : Type} [AddCommMonoid M] (F : Unit ⊕ Unit → M) :
    ∑ i, F i = F (Sum.inl ()) + F (Sum.inr ()) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]

/-- **A fibre-marking input for `ι = Unit`.** -/
def mkUnitInput
    (hba : ∀ i, m.a i = toBaseLoop S B.exterior B.exterior_nonempty aE)
    (hbb : ∀ i, m.b i = toBaseLoop S B.exterior B.exterior_nonempty bE)
    (hfa : ∀ a, ∃ h : aE.len = N.oldSegments a, h ▸ aE.chain = N.oldA a)
    (hfb : ∀ i, ∃ h : bE.len = D.oldSegments i, h ▸ bE.chain = D.oldB i)
    (hcross : CrossingPeriods₁ hcharts he₁ he₂ N D n bNew)
    (hα : HoloAlt₂ hcharts he₁ he₂ N n aE bE bNew)
    (hβ : InnerEq₂ hcharts he₁ he₂ N n aE bE bNew)
    (hγ : Generates₂ hcharts he₁ he₂ N n aE bE bNew) :
    FibreMarkingInput hcharts he₁ he₂ N D m n where
  aE _ := aE
  bE _ := bE
  bNew := bNew
  base_a := hba
  base_b := hbb
  fay_a := hfa
  fay_b := hfb
  crossing_periods := hcross
  holo_alt f g := by
    rw [sum_unit_sum]
    exact hα f g
  inner_eq Pt f g := by
    rw [sum_unit_sum]
    exact hβ Pt f g
  generates γ := by
    obtain ⟨p₁, q₁, p₂, q₂, h⟩ := hγ γ
    refine ⟨Sum.elim (fun _ => p₁) (fun _ => p₂), Sum.elim (fun _ => q₁) (fun _ => q₂),
      fun f => ?_⟩
    rw [sum_unit_sum]
    exact h f

@[simp] theorem mkUnitInput_bNew (hba hbb hfa hfb hcross hα hβ hγ) :
    (mkUnitInput hcharts he₁ he₂ N D m n aE bE bNew hba hbb hfa hfb hcross hα hβ hγ).bNew =
      bNew := rfl

/-- Conversely, every input gives the conditions on its loops. -/
theorem FibreMarkingInput.conditions₂ (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    CrossingPeriods₁ hcharts he₁ he₂ N D n I.bNew ∧
      HoloAlt₂ hcharts he₁ he₂ N n (I.aE ()) (I.bE ()) I.bNew ∧
      InnerEq₂ hcharts he₁ he₂ N n (I.aE ()) (I.bE ()) I.bNew ∧
      Generates₂ hcharts he₁ he₂ N n (I.aE ()) (I.bE ()) I.bNew := by
  refine ⟨I.crossing_periods, fun f g => ?_, fun Pt f g => ?_, fun γ => ?_⟩
  · have h := I.holo_alt f g
    rw [sum_unit_sum] at h
    exact h
  · have h := I.inner_eq Pt f g
    rw [sum_unit_sum] at h
    exact h
  · obtain ⟨p, q, h⟩ := I.generates γ
    refine ⟨p (Sum.inl ()), q (Sum.inl ()), p (Sum.inr ()), q (Sum.inr ()), fun f => ?_⟩
    have h' := h f
    rw [sum_unit_sum] at h'
    exact h'

end Generic

/-! ### The (2,1) pair, member 1 -/

attribute [local instance] pzCS pzMan

/-- The Fay seeds of member 1 (`torusSeeds 1`). -/
abbrev pzN₁ : NormalizedSeedCollection (ι := Unit) (torusBase 1 one_pos) (torusBaseAtlas 1 one_pos)
    markedFirst markedSecond :=
  syncN₁ pairZeroN₀

/-- The B-period data of member 1 (`torusBPeriods 1 (1/2)`). -/
abbrev pzP₁ : FixedBPeriodData pzN₁ (1 / 2) pairZero_hr₁ pairZero_hr1₁ := syncP₁ pairZeroN₀

/-- The base marking of member 1. -/
abbrev pzMB₁ : ArithCoh.Theta.SymplecticMarking (torusBaseAtlas 1 one_pos) Unit :=
  syncMB₁ pairZeroN₀

/-- The fibre atlas of the `m`-th member-1 fibre (genus 2). -/
abbrev pz1Fib (m : ℕ) : FiniteHolAtlas (Fiber (torusBase 1 one_pos) (pzN₁.parameter m)) :=
  fibAtlas₁ (torusBaseAtlas_mem 1 one_pos) (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m

/-- Codex's plumbed spin structure on the `m`-th member-1 fibre. -/
abbrev pz1Spin (m : ℕ) : SpinAtlas (pz1Fib m) :=
  plumbingSpinAtlas (torusBase 1 one_pos) (pzN₁.parameter m) (torusBaseAtlas 1 one_pos)
    (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl
    (torusBaseAtlas_mem 1 one_pos)

/-- The spin quadratic form of `pz1Spin m`. -/
abbrev pz1Q (m : ℕ) (γ : ArithCoh.Theta.ImmersedLoop (pz1Fib m)) : ZMod 2 :=
  ArithCoh.Theta.spinQuadratic _ (spinCocycle (pz1Spin m)) (spinData_spinCocycle (pz1Spin m)) γ

/-- The fibre-marking inputs of the `m`-th member-1 fibre (the type of `I` in `I₁Prop`). -/
abbrev PZ1Input (m : ℕ) : Type :=
  FibreMarkingInput (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ pzP₁ pzMB₁ m

instance flatTorus_preconnected : PreconnectedSpace FlatTorus := by
  infer_instance

theorem pz1_base_a : ∀ i, pzMB₁.a i =
    toBaseLoop (torusBaseAtlas 1 one_pos) (torusBase 1 one_pos).exterior
      (torusBase 1 one_pos).exterior_nonempty (extALoop 1 one_pos) :=
  fun _ => (toBaseLoop_extALoop 1 one_pos).symm

theorem pz1_base_b : ∀ i, pzMB₁.b i =
    toBaseLoop (torusBaseAtlas 1 one_pos) (torusBase 1 one_pos).exterior
      (torusBase 1 one_pos).exterior_nonempty (extBLoop 1 one_pos) :=
  fun _ => (toBaseLoop_extBLoop 1 one_pos).symm

theorem pz1_fay_a : ∀ a, ∃ h : (extALoop 1 one_pos).len = pzN₁.oldSegments a,
    h ▸ (extALoop 1 one_pos).chain = pzN₁.oldA a :=
  fun _ => ⟨rfl, rfl⟩

theorem pz1_fay_b : ∀ i, ∃ h : (extBLoop 1 one_pos).len = pzP₁.oldSegments i,
    h ▸ (extBLoop 1 one_pos).chain = pzP₁.oldB i :=
  fun _ => ⟨rfl, rfl⟩

/-- On the old cycles the characteristic of every input is `0`. -/
theorem pz1_charOld {m : ℕ} (I : PZ1Input m) :
    ArithCoh.Jorgenson.Theta.restrictChar (I.char (torusMarkedSpin 1 one_pos true true)) = 0 :=
  I.restrictChar_char (torusMarkedSpin 1 one_pos true true) 0 (syncHε₁ pairZeroN₀)

/-- NS along the core. -/
theorem pz1_charA_inr {m : ℕ} (I : PZ1Input m) :
    (I.char (torusMarkedSpin 1 one_pos true true)).1 (Sum.inr ()) = 0 :=
  I.char_node (torusMarkedSpin 1 one_pos true true)

theorem pz1_charB_inr {m : ℕ} (I : PZ1Input m) :
    (I.char (torusMarkedSpin 1 one_pos true true)).2 (Sum.inr ()) =
      pz1Q m I.bNew.toImmersedLoop := rfl

/-- **The characteristic identity of `I₁` for one input is `q(bNew) = 0`.** -/
theorem fibreChar₁_iff {m : ℕ} (I : PZ1Input m) :
    ((pairZeroSync pairZeroN₀).pair.fibreα₁ =
        (fun j => (((I.char (pairZeroSync pairZeroN₀).pair.Q₁).1 j).val : ℝ) / 2) ∧
      (pairZeroSync pairZeroN₀).pair.fibreβ₁ =
        (fun j => (((I.char (pairZeroSync pairZeroN₀).pair.Q₁).2 j).val : ℝ) / 2)) ↔
      pz1Q m I.bNew.toImmersedLoop = 0 := by
  have hold := pz1_charOld I
  have hA : (I.char (torusMarkedSpin 1 one_pos true true)).1 (Sum.inl ()) = 0 :=
    congrFun (congrArg Prod.fst hold) ()
  have hB : (I.char (torusMarkedSpin 1 one_pos true true)).2 (Sum.inl ()) = 0 :=
    congrFun (congrArg Prod.snd hold) ()
  change ((Sum.elim 0 0 : Unit ⊕ Unit → ℝ) =
        (fun j => (((I.char (torusMarkedSpin 1 one_pos true true)).1 j).val : ℝ) / 2) ∧
      (Sum.elim 0 0 : Unit ⊕ Unit → ℝ) =
        (fun j => (((I.char (torusMarkedSpin 1 one_pos true true)).2 j).val : ℝ) / 2)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h' := congrFun h (Sum.inr ())
    simp only [Sum.elim_inr, Pi.zero_apply] at h'
    rw [← pz1_charB_inr]
    exact (zmod2_val_half_eq_zero_iff _).mp h'.symm
  · intro hq
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rcases j with u | u <;> cases u
      · simp only [Sum.elim_inl, Pi.zero_apply]; rw [hA]; simp
      · simp only [Sum.elim_inr, Pi.zero_apply]; rw [pz1_charA_inr]; simp
    · rcases j with u | u <;> cases u
      · simp only [Sum.elim_inl, Pi.zero_apply]; rw [hB]; simp
      · simp only [Sum.elim_inr, Pi.zero_apply]; rw [pz1_charB_inr, hq]; simp

/-- **`I₁` is exactly: eventually some fibre-marking input has `q(bNew) = 0`.** -/
theorem pairZeroSyncFayCore_I₁Prop_iff :
    pairZeroSyncFayCore.I₁Prop ↔
      ∀ᶠ m in atTop, ∃ I : PZ1Input m, pz1Q m I.bNew.toImmersedLoop = 0 := by
  unfold FayPairDataEvCore.I₁Prop
  constructor
  · intro h
    filter_upwards [h] with m ⟨I, hI⟩
    exact ⟨I, (fibreChar₁_iff I).mp hI⟩
  · intro h
    filter_upwards [h] with m ⟨I, hI⟩
    exact ⟨I, (fibreChar₁_iff I).mpr hI⟩

/-- Shorthands for the member-1 conditions with the old loops `extALoop`, `extBLoop`. -/
abbrev PZ1Crossing (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m)) : Prop :=
  CrossingPeriods₁ (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ pzP₁ m bNew

abbrev PZ1HoloAlt (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m)) : Prop :=
  HoloAlt₂ (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
    (extALoop 1 one_pos) (extBLoop 1 one_pos) bNew

abbrev PZ1InnerEq (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m)) : Prop :=
  InnerEq₂ (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
    (extALoop 1 one_pos) (extBLoop 1 one_pos) bNew

abbrev PZ1Generates (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m)) : Prop :=
  Generates₂ (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
    (extALoop 1 one_pos) (extBLoop 1 one_pos) bNew

/-- The member-1 input built on `extALoop`, `extBLoop` and a new B-loop. -/
def pz1Input (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m))
    (hc : PZ1Crossing m bNew) (hα : PZ1HoloAlt m bNew) (hβ : PZ1InnerEq m bNew)
    (hγ : PZ1Generates m bNew) : PZ1Input m :=
  mkUnitInput (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ pzP₁ pzMB₁ m
    (extALoop 1 one_pos) (extBLoop 1 one_pos) bNew pz1_base_a pz1_base_b pz1_fay_a pz1_fay_b
    hc hα hβ hγ

/-- **`I₁` from the conditions on a new B-loop with `q(bNew) = 0`.** -/
theorem pairZeroSyncFayCore_I₁Prop_of
    (h : ∀ᶠ m in atTop, ∃ bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m),
      PZ1Crossing m bNew ∧ PZ1HoloAlt m bNew ∧ PZ1InnerEq m bNew ∧ PZ1Generates m bNew ∧
      pz1Q m bNew.toImmersedLoop = 0) :
    pairZeroSyncFayCore.I₁Prop := by
  rw [pairZeroSyncFayCore_I₁Prop_iff]
  filter_upwards [h] with m ⟨bNew, hc, hα, hβ, hγ, hq⟩
  exact ⟨pz1Input m bNew hc hα hβ hγ, hq⟩

/-- In every input the old loops are `extALoop`, `extBLoop` (they are determined by `base_a`,
`base_b` and the injectivity of `toBaseLoop`). -/
theorem toBaseLoop_injective {X : Type} [TopologicalSpace X] (S : FiniteHolAtlas X)
    (U : TopologicalSpace.Opens X) (hU : Nonempty U) :
    Function.Injective (toBaseLoop S U hU) := by
  intro γ δ h
  have hlen : γ.len = δ.len := congrArg (fun x => x.len) h
  obtain ⟨⟨⟨lg, cg, clg⟩, rg, vjg, vsg⟩, ig⟩ := γ
  obtain ⟨⟨⟨ld, cd, cld⟩, rd, vjd, vsd⟩, id⟩ := δ
  dsimp only at hlen
  subst hlen
  have hc : toBaseChain S U hU cg = toBaseChain S U hU cd := by
    have := congrArg (fun x => x.toChartLoop) h
    simp only [toBaseLoop] at this
    exact (ArithCoh.Theta.ChartLoop.mk.inj this).2 |> eq_of_heq
  have hi : (toBaseChain S U hU cg).index = (toBaseChain S U hU cd).index :=
    congrArg (fun C => C.index) hc
  have hcu : (toBaseChain S U hU cg).curve = (toBaseChain S U hU cd).curve :=
    congrArg (fun C => C.curve) hc
  have hcc : cg = cd := chartChain_ext hi hcu
  subst hcc
  rfl

theorem PZ1Input.aE_eq {m : ℕ} (I : PZ1Input m) : I.aE () = extALoop 1 one_pos :=
  toBaseLoop_injective _ _ _ ((I.base_a ()).symm.trans (pz1_base_a ()))

theorem PZ1Input.bE_eq {m : ℕ} (I : PZ1Input m) : I.bE () = extBLoop 1 one_pos :=
  toBaseLoop_injective _ _ _ ((I.base_b ()).symm.trans (pz1_base_b ()))

/-- **Conversely**, `I₁` gives such new B-loops. -/
theorem exists_bNew_of_I₁Prop (h : pairZeroSyncFayCore.I₁Prop) :
    ∀ᶠ m in atTop, ∃ bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m),
      PZ1Crossing m bNew ∧ PZ1HoloAlt m bNew ∧ PZ1InnerEq m bNew ∧ PZ1Generates m bNew ∧
      pz1Q m bNew.toImmersedLoop = 0 := by
  rw [pairZeroSyncFayCore_I₁Prop_iff] at h
  filter_upwards [h] with m ⟨I, hI⟩
  obtain ⟨hc, hα, hβ, hγ⟩ := FibreMarkingInput.conditions₂ (torusBaseAtlas_mem 1 one_pos)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
    (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ pzP₁ pzMB₁ m I
  rw [I.aE_eq, I.bE_eq] at hα hβ hγ
  exact ⟨I.bNew, hc, hα, hβ, hγ, hI⟩

/-- **`I₁` is equivalent to the existence (eventually) of a new B-loop with the crossing
periods, the genus-2 conditions (α), (β), (γ) (old loops `extALoop`, `extBLoop`) and
`q(bNew) = 0`.** -/
theorem pairZeroSyncFayCore_I₁Prop_iff_bNew :
    pairZeroSyncFayCore.I₁Prop ↔
      ∀ᶠ m in atTop, ∃ bNew : ArithCoh.Theta.EmbeddedLoop (pz1Fib m),
        PZ1Crossing m bNew ∧ PZ1HoloAlt m bNew ∧ PZ1InnerEq m bNew ∧ PZ1Generates m bNew ∧
        pz1Q m bNew.toImmersedLoop = 0 :=
  ⟨exists_bNew_of_I₁Prop, pairZeroSyncFayCore_I₁Prop_of⟩

end ArithCoh.Jorgenson.Degeneration.PairZero
