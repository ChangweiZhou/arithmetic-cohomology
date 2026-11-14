module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Assembly
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticBasis
public import RequestProject.Jorgenson.Degeneration.FayCompletePlumbingForms
public import RequestProject.Jorgenson.Degeneration.FayBPeriodMatrix
public import RequestProject.Theta.Surface.LoopIntersection
public import RequestProject.Theta.Surface.ChordIntersection

/-!
# The genus-2 analytic conditions of member 1 as statements about Codex's Fay period matrix

On the `m`-th plumbed genus-2 fibre `pz1Fib m` of member 1 of the (2,1) pair:

* `pz1F`: Codex's `FixedNormalizedFirstKindBasis` for the torus base (`torusFirstKindBasis`,
  Liouville), so by `geometric_expansion` **the two Fay forms span the holomorphic forms**:
  `pz1_span : f = A₁(f) • w₁ + A₂(f) • w₂` (`w j = pz1W m j`, the junk-free Fay forms
  `N.form m j`, `A j = ` Codex's A-cycle `N.aCycles m j`);
* `pz1_chain_decomp`: every chain period functional is `A₁(f) ∫_C w₁ + A₂(f) ∫_C w₂`;
* the four marking loops have the periods `A₁`, `A₂`, `A₁ Ω₁• + A₂ Ω₂•`(rows of Codex's
  `bPeriodMatrix` `pz1Ω m`): `pz1_per_aE`, `pz1_per_core`, `pz1_per_bE`, `pz1_per_bNew`.

Hence the three conditions are **equivalent** to three statements about Codex's fixed chains and
forms, independent of the loop `pz1BNew`:
* (α) `PZ1HoloAlt m (pz1BNew m hb) ↔ PZ1PeriodSymm m` (`Ω₁₂ = Ω₂₁`);
* (β) `PZ1InnerEq m (pz1BNew m hb) ↔ PZ1AreaBasis m`
  (`⟨w_j, w_k⟩ = (i/2)(conj Ω_jk − Ω_kj)` for all chart partitions);
* (γ) `PZ1Generates m (pz1BNew m hb) ↔ PZ1LatticePeriods m` (the Fay period vector of every
  closed chart chain lies in `ℤ² + Ω ℤ²`).

**Main statement** `pairZeroSyncFayCore_I₁Prop_of_fay`: `I₁Prop` follows from these three, each
eventually in `m`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-- Codex's fixed normalized first-kind basis of the member-1 base. -/
def pz1F : FixedNormalizedFirstKindBasis (torusBase 1 one_pos) (torusBaseAtlas 1 one_pos)
    markedFirst markedSecond pzN₁.oldSegments pzN₁.oldA :=
  torusSeedsFirstKindBasis 1 one_pos

/-- Codex's normalized forms on the `m`-th fibre. -/
abbrev pz1Form (m : ℕ) (j : Unit ⊕ Unit) : Differential (pz1Fib m) ℂ :=
  pzN₁.form (torusBaseAtlas_mem 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
    (torusBaseAtlas_mem 1 one_pos markedSecond) m j

/-- The same forms as holomorphic forms. -/
abbrev pz1W (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (pz1Fib m) :=
  ArithCoh.Theta.differentialToHolForm _ (pz1Form m j)

/-- Codex's A-cycles of the `m`-th fibre. -/
abbrev pz1Acyc (m : ℕ) (j : Unit ⊕ Unit) :=
  pzN₁.aCycles (torusBaseAtlas_mem 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
    (torusBaseAtlas_mem 1 one_pos markedSecond) m j

/-- Codex's B-cycles of the `m`-th fibre. -/
abbrev pz1Bcyc (m : ℕ) (j : Unit ⊕ Unit) :=
  pzN₁.bCycles pzP₁ (torusBaseAtlas_mem 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
    (torusBaseAtlas_mem 1 one_pos markedSecond) m j

/-- The A-period functionals. -/
abbrev pz1A (m : ℕ) (j : Unit ⊕ Unit) : ArithCoh.Theta.holForms (pz1Fib m) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (pz1Acyc m j)

/-- Codex's B-period matrix of the `m`-th fibre (row = B-cycle, column = form). -/
abbrev pz1Ω (m : ℕ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  pzN₁.bPeriodMatrix pzP₁ (torusBaseAtlas_mem 1 one_pos)
    (torusBaseAtlas_mem 1 one_pos markedFirst) (torusBaseAtlas_mem 1 one_pos markedSecond) m

abbrev pzU₁ : Unit ⊕ Unit := Sum.inl ()
abbrev pzU₂ : Unit ⊕ Unit := Sum.inr ()

theorem pz1A_W (m : ℕ) (i j : Unit ⊕ Unit) : pz1A m i (pz1W m j) = if i = j then 1 else 0 := by
  rw [ArithCoh.Theta.chartChainIntegral_differentialToHolForm]
  exact pzN₁.a_periods _ _ _ m i j

/-! ### The Fay forms span -/

/-- **The two Fay forms span the holomorphic forms of the `m`-th fibre.** -/
theorem pz1_span (m : ℕ) (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    f = pz1A m pzU₁ f • pz1W m pzU₁ + pz1A m pzU₂ f • pz1W m pzU₂ := by
  have h := pzN₁.geometric_expansion pz1F (torusBaseAtlas_mem 1 one_pos)
    (torusBaseAtlas_mem 1 one_pos markedFirst) (torusBaseAtlas_mem 1 one_pos markedSecond) m
    (ArithCoh.Theta.holFormToDifferential _ f)
  rw [sum_unit_sum] at h
  simp only [NormalizedSeedCollection.geometricForm, ← map_smul, ← map_add] at h
  have hc := (classOf_eq_iff _ _).mp h
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ ((pz1Fib m).chart i).target
  · have h1 := hc i z hz
    change f.1 i z = pz1A m pzU₁ f * (pz1W m pzU₁).1 i z + pz1A m pzU₂ f * (pz1W m pzU₂).1 i z
    rw [ArithCoh.Theta.differentialToHolForm_apply_of_mem _ _ hz,
      ArithCoh.Theta.differentialToHolForm_apply_of_mem _ _ hz]
    exact h1
  · change f.1 i z = pz1A m pzU₁ f * (pz1W m pzU₁).1 i z + pz1A m pzU₂ f * (pz1W m pzU₂).1 i z
    rw [ArithCoh.Theta.holForms_eq_zero_off_target _ _ _ hz,
      ArithCoh.Theta.holForms_eq_zero_off_target _ _ _ hz,
      ArithCoh.Theta.holForms_eq_zero_off_target _ _ _ hz]
    ring

/-- **Every chain period functional is determined by its values on the Fay forms.** -/
theorem pz1_chain_decomp (m : ℕ) {k : ℕ} (C : ChartChain (pz1Fib m) k)
    (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    ArithCoh.Theta.chartChainIntegral _ C f =
      pz1A m pzU₁ f * C.integral (pz1Form m pzU₁) + pz1A m pzU₂ f * C.integral (pz1Form m pzU₂) := by
  conv_lhs => rw [pz1_span m f]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ArithCoh.Theta.chartChainIntegral_differentialToHolForm,
    ArithCoh.Theta.chartChainIntegral_differentialToHolForm]

/-! ### The periods of the four marking loops -/

theorem pz1_per_aE (m : ℕ) (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    perF (torusBaseAtlas_mem 1 one_pos)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
        (pushF (torusBaseAtlas_mem 1 one_pos)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m (extALoop 1 one_pos)) f =
      pz1A m pzU₁ f := rfl

theorem pz1_per_core (m : ℕ) (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    perF (torusBaseAtlas_mem 1 one_pos)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
        (coreF (torusBaseAtlas_mem 1 one_pos)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m) f =
      pz1A m pzU₂ f := rfl

theorem pz1_per_bE (m : ℕ) (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    perF (torusBaseAtlas_mem 1 one_pos)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m
        (pushF (torusBaseAtlas_mem 1 one_pos)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
          (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m (extBLoop 1 one_pos)) f =
      pz1A m pzU₁ f * pz1Ω m pzU₁ pzU₁ + pz1A m pzU₂ f * pz1Ω m pzU₁ pzU₂ :=
  pz1_chain_decomp m (pz1Bcyc m pzU₁) f

theorem pz1_per_bNew (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (f : ArithCoh.Theta.holForms (pz1Fib m)) :
    perF (torusBaseAtlas_mem 1 one_pos)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedFirst = _)
        (rfl : (torusBaseAtlas 1 one_pos).chart markedSecond = _) pzN₁ m (pz1BNew m hb) f =
      pz1A m pzU₁ f * pz1Ω m pzU₂ pzU₁ + pz1A m pzU₂ f * pz1Ω m pzU₂ pzU₂ := by
  change ArithCoh.Theta.chartChainIntegral _ (pz1BNew m hb).chain f = _
  rw [pz1_chain_decomp, pz1BNew_crossingPeriods m hb, pz1BNew_crossingPeriods m hb]
  rfl

theorem pz1_chainIntegral_W (m : ℕ) (γ : ArithCoh.Theta.ChartLoop (pz1Fib m)) (j : Unit ⊕ Unit) :
    ArithCoh.Theta.chainIntegral _ γ (pz1W m j) = γ.chain.integral (pz1Form m j) :=
  ArithCoh.Theta.chainIntegral_differentialToHolForm _ γ _

/-! ### The residual statements on Codex's fixed chains and forms -/

/-- (α′) **Symmetry of Codex's B-period matrix** of the `m`-th fibre. -/
def PZ1PeriodSymm (m : ℕ) : Prop := pz1Ω m pzU₁ pzU₂ = pz1Ω m pzU₂ pzU₁

/-- (β′) **The area identity on the Fay basis**: `⟨w_j, w_k⟩ = (i/2)(conj Ω_jk − Ω_kj)` for every
chart partition. -/
def PZ1AreaBasis (m : ℕ) : Prop :=
  ∀ (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) (j k : Unit ⊕ Unit),
    ArithCoh.Theta.formInner _ Pt (pz1W m j) (pz1W m k) =
      (Complex.I / 2) * (conj (pz1Ω m j k) - pz1Ω m k j)

/-- (γ′) **Fay periods of closed chains are lattice vectors**: the period vector
`(∫_γ w_j)_j` of every closed chart chain lies in `ℤ² + Ω ℤ²`. -/
def PZ1LatticePeriods (m : ℕ) : Prop :=
  ∀ γ : ArithCoh.Theta.ChartLoop (pz1Fib m), ∃ p q : Unit ⊕ Unit → ℤ, ∀ j,
    γ.chain.integral (pz1Form m j) =
      (p j : ℂ) + ((q pzU₁ : ℂ) * pz1Ω m pzU₁ j + (q pzU₂ : ℂ) * pz1Ω m pzU₂ j)

/-! ### (α) -/

theorem pz1_holoAlt_of_symm (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1PeriodSymm m) : PZ1HoloAlt m (pz1BNew m hb) := by
  intro f g
  rw [pz1_per_aE, pz1_per_aE, pz1_per_bE, pz1_per_bE, pz1_per_core, pz1_per_core,
    pz1_per_bNew m hb, pz1_per_bNew m hb]
  unfold PZ1PeriodSymm at h
  linear_combination (pz1A m pzU₁ f * pz1A m pzU₂ g - pz1A m pzU₂ f * pz1A m pzU₁ g) * h

theorem pz1_symm_of_holoAlt (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1HoloAlt m (pz1BNew m hb)) : PZ1PeriodSymm m := by
  have h1 := h (pz1W m pzU₁) (pz1W m pzU₂)
  rw [pz1_per_aE, pz1_per_aE, pz1_per_bE, pz1_per_bE, pz1_per_core, pz1_per_core,
    pz1_per_bNew m hb, pz1_per_bNew m hb] at h1
  simp only [pz1A_W, if_true, reduceCtorEq, if_false] at h1
  unfold PZ1PeriodSymm
  linear_combination h1

/-- **(α) is exactly the symmetry of Codex's period matrix.** -/
theorem pz1_holoAlt_iff (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    PZ1HoloAlt m (pz1BNew m hb) ↔ PZ1PeriodSymm m :=
  ⟨pz1_symm_of_holoAlt m hb, pz1_holoAlt_of_symm m hb⟩

/-! ### (β) -/

theorem pz1_inner_expand (m : ℕ) (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m))
    (f g : ArithCoh.Theta.holForms (pz1Fib m)) :
    ArithCoh.Theta.formInner _ Pt f g =
      pz1A m pzU₁ f * conj (pz1A m pzU₁ g) * ArithCoh.Theta.formInner _ Pt (pz1W m pzU₁) (pz1W m pzU₁) +
      pz1A m pzU₁ f * conj (pz1A m pzU₂ g) * ArithCoh.Theta.formInner _ Pt (pz1W m pzU₁) (pz1W m pzU₂) +
      pz1A m pzU₂ f * conj (pz1A m pzU₁ g) * ArithCoh.Theta.formInner _ Pt (pz1W m pzU₂) (pz1W m pzU₁) +
      pz1A m pzU₂ f * conj (pz1A m pzU₂ g) * ArithCoh.Theta.formInner _ Pt (pz1W m pzU₂) (pz1W m pzU₂) := by
  conv_lhs => rw [pz1_span m f, pz1_span m g]
  rw [ArithCoh.Theta.formInner_add_left, ArithCoh.Theta.formInner_add_right,
    ArithCoh.Theta.formInner_add_right, ArithCoh.Theta.formInner_smul_left,
    ArithCoh.Theta.formInner_smul_left, ArithCoh.Theta.formInner_smul_left,
    ArithCoh.Theta.formInner_smul_left, ArithCoh.Theta.formInner_smul_right,
    ArithCoh.Theta.formInner_smul_right, ArithCoh.Theta.formInner_smul_right,
    ArithCoh.Theta.formInner_smul_right]
  ring

theorem pz1_innerEq_of_area (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1AreaBasis m) : PZ1InnerEq m (pz1BNew m hb) := by
  intro Pt f g
  rw [pz1_inner_expand, h, h, h, h, pz1_per_aE, pz1_per_aE, pz1_per_bE, pz1_per_bE, pz1_per_core,
    pz1_per_core, pz1_per_bNew m hb, pz1_per_bNew m hb]
  simp only [map_add, map_mul]
  ring

theorem pz1_area_of_innerEq (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1InnerEq m (pz1BNew m hb)) : PZ1AreaBasis m := by
  intro Pt j k
  rw [h Pt, pz1_per_aE, pz1_per_aE, pz1_per_bE, pz1_per_bE, pz1_per_core, pz1_per_core,
    pz1_per_bNew m hb, pz1_per_bNew m hb]
  rcases j with ⟨⟩ | ⟨⟩ <;> rcases k with ⟨⟩ | ⟨⟩ <;>
    simp only [pz1A_W, if_true, reduceCtorEq, if_false, map_add, map_mul, map_one, map_zero] <;>
    ring

/-- **(β) is exactly the area identity on the Fay basis.** -/
theorem pz1_innerEq_iff (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    PZ1InnerEq m (pz1BNew m hb) ↔ PZ1AreaBasis m :=
  ⟨pz1_area_of_innerEq m hb, pz1_innerEq_of_area m hb⟩

/-! ### (γ) -/

theorem pz1_generates_of_lattice (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1LatticePeriods m) : PZ1Generates m (pz1BNew m hb) := by
  intro γ
  obtain ⟨p, q, hpq⟩ := h γ
  refine ⟨p pzU₁, q pzU₁, p pzU₂, q pzU₂, fun f => ?_⟩
  change ArithCoh.Theta.chartChainIntegral _ γ.chain f = _
  rw [pz1_chain_decomp, hpq, hpq, pz1_per_aE, pz1_per_bE, pz1_per_core, pz1_per_bNew m hb]
  ring

theorem pz1_lattice_of_generates (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (h : PZ1Generates m (pz1BNew m hb)) : PZ1LatticePeriods m := by
  intro γ
  obtain ⟨p₁, q₁, p₂, q₂, hpq⟩ := h γ
  refine ⟨Sum.elim (fun _ => p₁) (fun _ => p₂), Sum.elim (fun _ => q₁) (fun _ => q₂), fun j => ?_⟩
  have h1 := hpq (pz1W m j)
  rw [pz1_chainIntegral_W, pz1_per_aE, pz1_per_bE, pz1_per_core, pz1_per_bNew m hb] at h1
  rw [h1]
  rcases j with ⟨⟩ | ⟨⟩ <;>
    simp only [pz1A_W, if_true, reduceCtorEq, if_false, Sum.elim_inl, Sum.elim_inr] <;> ring

/-- **(γ) is exactly: Fay periods of closed chains are lattice vectors.** -/
theorem pz1_generates_iff (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    PZ1Generates m (pz1BNew m hb) ↔ PZ1LatticePeriods m :=
  ⟨pz1_lattice_of_generates m hb, pz1_generates_of_lattice m hb⟩

/-- **(β′) needs only one partition and three entries**: the `(pzU₂, pzU₁)` entry follows from the
`(pzU₁, pzU₂)` entry by Hermitian symmetry, and the area pairing does not depend on the partition. -/
theorem pz1_area_of_three (m : ℕ) (Pt₀ : ArithCoh.Theta.ChartPartition (pz1Fib m))
    (h11 : ArithCoh.Theta.formInner _ Pt₀ (pz1W m pzU₁) (pz1W m pzU₁) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₁ pzU₁) - pz1Ω m pzU₁ pzU₁))
    (h12 : ArithCoh.Theta.formInner _ Pt₀ (pz1W m pzU₁) (pz1W m pzU₂) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₁ pzU₂) - pz1Ω m pzU₂ pzU₁))
    (h22 : ArithCoh.Theta.formInner _ Pt₀ (pz1W m pzU₂) (pz1W m pzU₂) =
      (Complex.I / 2) * (conj (pz1Ω m pzU₂ pzU₂) - pz1Ω m pzU₂ pzU₂)) :
    PZ1AreaBasis m := by
  intro Pt j k
  rw [ArithCoh.Theta.formInner_indep _ Pt Pt₀]
  rcases j with ⟨⟩ | ⟨⟩ <;> rcases k with ⟨⟩ | ⟨⟩
  · exact h11
  · exact h12
  · rw [ArithCoh.Theta.formInner_conj_symm, h12]
    simp only [map_mul, map_sub, map_div₀, Complex.conj_I, Complex.conj_conj, map_ofNat]
    ring
  · exact h22

/-! ### The reduction -/

theorem pz1HoloAltB_of (m : ℕ) (h : PZ1PeriodSymm m) : PZ1HoloAltB m :=
  fun hb => pz1_holoAlt_of_symm m hb h

theorem pz1InnerEqB_of (m : ℕ) (h : PZ1AreaBasis m) : PZ1InnerEqB m :=
  fun hb => pz1_innerEq_of_area m hb h

theorem pz1GeneratesB_of (m : ℕ) (h : PZ1LatticePeriods m) : PZ1GeneratesB m :=
  fun hb => pz1_generates_of_lattice m hb h

/-- **`I₁` from three statements about Codex's Fay forms and chains on the `m`-th fibre**:
symmetry of the B-period matrix (α′), the area identity on the Fay basis (β′), and lattice
periods of closed chains (γ′), each eventually in `m`. -/
theorem pairZeroSyncFayCore_I₁Prop_of_fay
    (hα : ∀ᶠ m in atTop, PZ1PeriodSymm m) (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m)
    (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) :
    pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_analytic (hα.mono pz1HoloAltB_of) (hβ.mono pz1InnerEqB_of)
    (hγ.mono pz1GeneratesB_of)

end ArithCoh.Jorgenson.Degeneration.PairZero
