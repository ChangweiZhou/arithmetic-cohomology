module

public import RequestProject.Jorgenson.Gluing.NuclearOperators

/-!
# The trace norm on nuclear operators (gluing route, B6 / `hdd`, item T3)

`NuclearOperators` defines nuclear operators through presentations
`A = ∑ |x i⟩⟨y i|` with `∑ ‖x i‖ ‖y i‖ < ∞` (`NuclearRep`), but no norm. Here the **trace norm**
is the infimum of the presentation costs:

  `traceNorm A = ⨅ r : NuclearRep ℕ A, ∑' i, ‖r.x i‖ * ‖r.y i‖`

(the projective-tensor norm; on a Hilbert space it equals `∑ sᵢ(A)`, but we never need singular
values). For a non-nuclear `A` the infimum is over the empty type and `traceNorm A = 0`; all
estimates below assume nuclearity where it matters.

* `NuclearRep.cost`, `NuclearRep.traceNorm_le` (any presentation, any index type, bounds the
  trace norm), `IsNuclear.le_traceNorm`, `IsNuclear.exists_rep_lt`.
* `IsNuclear.abs_trace_le`: `|Tr A| ≤ ‖A‖₁`; `IsNuclear.opNorm_le_traceNorm`: `‖A‖ ≤ ‖A‖₁`.
* `traceNorm_add_le`, `traceNorm_smul` (`‖c • A‖₁ = |c| ‖A‖₁`, unconditionally),
  `traceNorm_neg`, `traceNorm_sub_le`, `traceNorm_zero`.
* Ideal estimates: `IsNuclear.traceNorm_comp_left_le` (`‖B ∘ A‖₁ ≤ ‖B‖ ‖A‖₁`),
  `IsNuclear.traceNorm_comp_right_le` (`‖A ∘ B‖₁ ≤ ‖A‖₁ ‖B‖`).
* Hilbert–Schmidt: `hsNorm C = √(hsNormSq C b₀)`, `hsNorm_sq_eq_tsum`, `hsNorm_adjoint`,
  `IsHilbertSchmidt.traceNorm_comp_le` (`‖C ∘ D‖₁ ≤ ‖C‖_HS ‖D‖_HS`),
  `IsHilbertSchmidt.traceNorm_adjoint_comp_le` (`‖P* ∘ Q‖₁ ≤ ‖P‖_HS ‖Q‖_HS`).
* Continuity of the trace: `IsNuclear.abs_trace_sub_le` (`|Tr A − Tr B| ≤ ‖A − B‖₁`),
  `tendsto_trace_of_tendsto_traceNorm` (`‖Aₙ‖₁ → 0 ⇒ Tr Aₙ → 0`),
  `tendsto_trace_of_tendsto_traceNorm_sub`, `tendsto_opNorm_of_tendsto_traceNorm_sub`.
* Resolvent differences: `inv_sub_inv_eq` (`L_f − L_c = −L_f (N_f − N_c) L_c` for a left inverse
  `L_f` of `N_f` and a right inverse `L_c` of `N_c`), `traceNorm_inv_sub_inv_le`
  (`‖L_f − L_c‖₁ ≤ ‖L_f‖ ‖N_f − N_c‖₁ ‖L_c‖`), and the same for `ContinuousLinearEquiv`s.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Nuclear

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-! ### Presentation costs and the trace norm -/

namespace NuclearRep

variable {ι : Type*} {A : E →L[ℝ] F}

/-- The cost `∑ ‖x i‖ ‖y i‖` of a nuclear presentation. -/
def cost (r : NuclearRep ι A) : ℝ := ∑' i, ‖r.x i‖ * ‖r.y i‖

theorem hasSum_cost (r : NuclearRep ι A) : HasSum (fun i => ‖r.x i‖ * ‖r.y i‖) r.cost :=
  r.summable.hasSum

theorem cost_nonneg (r : NuclearRep ι A) : 0 ≤ r.cost :=
  tsum_nonneg fun _ => by positivity

/-- Reindexing a presentation along its countable support into `ℕ` keeps its cost. -/
theorem exists_nat_cost_eq (r : NuclearRep ι A) : ∃ r' : NuclearRep ℕ A, r'.cost = r.cost := by
  classical
  let s := Function.support fun i => ‖r.x i‖ * ‖r.y i‖
  have hs : s.Countable := r.summable.countable_support
  haveI : Encodable s := hs.toEncodable
  let e : s → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  have hfun : (fun n => ‖Function.extend e (fun a : s => r.x a) 0 n‖ *
      ‖Function.extend e (fun a : s => r.y a) 0 n‖) =
      Function.extend e (fun a : s => ‖r.x a‖ * ‖r.y a‖) 0 := by
    funext n
    by_cases h : ∃ a, e a = n
    · obtain ⟨a, rfl⟩ := h
      simp only [he.extend_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero, mul_zero]
  have hcost : HasSum (fun n => ‖Function.extend e (fun a : s => r.x a) 0 n‖ *
      ‖Function.extend e (fun a : s => r.y a) 0 n‖) r.cost := by
    rw [hfun, hasSum_extend_zero he]
    exact (hasSum_subtype_iff_of_support_subset subset_rfl).2 r.hasSum_cost
  refine ⟨⟨Function.extend e (fun a : s => r.x a) 0, Function.extend e (fun a : s => r.y a) 0,
    hcost.summable, fun v => ?_⟩, hcost.tsum_eq⟩
  have hfun' : (fun n => ⟪Function.extend e (fun a : s => r.y a) 0 n, v⟫_ℝ •
      Function.extend e (fun a : s => r.x a) 0 n) =
      Function.extend e (fun a : s => ⟪r.y a, v⟫_ℝ • r.x a) 0 := by
    funext n
    by_cases h : ∃ a, e a = n
    · obtain ⟨a, rfl⟩ := h
      simp only [he.extend_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]
  rw [hfun', hasSum_extend_zero he]
  have hsub : Function.support (fun i => ⟪r.y i, v⟫_ℝ • r.x i) ⊆ s := by
    intro i hi
    by_contra h
    exact hi (r.term_eq_zero_of_not_mem_support h v)
  exact (hasSum_subtype_iff_of_support_subset hsub).2 (r.hasSum v)

end NuclearRep

/-- The **trace norm** `‖A‖₁ = inf ∑ ‖x i‖ ‖y i‖` over nuclear presentations
`A = ∑ |x i⟩⟨y i|`. It is `0` for non-nuclear `A` (empty infimum). -/
def traceNorm (A : E →L[ℝ] F) : ℝ := ⨅ r : NuclearRep ℕ A, r.cost

theorem traceNorm_nonneg (A : E →L[ℝ] F) : 0 ≤ traceNorm A :=
  Real.iInf_nonneg fun r => r.cost_nonneg

theorem traceNorm_of_not_isNuclear {A : E →L[ℝ] F} (hA : ¬ IsNuclear A) : traceNorm A = 0 := by
  haveI : IsEmpty (NuclearRep ℕ A) := not_nonempty_iff.1 hA
  exact Real.iInf_of_isEmpty _

theorem bddBelow_cost (A : E →L[ℝ] F) :
    BddBelow (Set.range fun r : NuclearRep ℕ A => r.cost) :=
  ⟨0, by rintro _ ⟨r, rfl⟩; exact r.cost_nonneg⟩

/-- Any presentation, with any index type, bounds the trace norm. -/
theorem NuclearRep.traceNorm_le {ι : Type*} {A : E →L[ℝ] F} (r : NuclearRep ι A) :
    traceNorm A ≤ r.cost := by
  obtain ⟨r', h⟩ := r.exists_nat_cost_eq
  exact (ciInf_le (bddBelow_cost A) r').trans h.le

namespace IsNuclear

variable {A A' : E →L[ℝ] F}

theorem le_traceNorm (hA : IsNuclear A) {c : ℝ} (h : ∀ r : NuclearRep ℕ A, c ≤ r.cost) :
    c ≤ traceNorm A := by
  haveI : Nonempty (NuclearRep ℕ A) := hA
  exact le_ciInf h

/-- An almost optimal presentation. -/
theorem exists_rep_lt (hA : IsNuclear A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : NuclearRep ℕ A, r.cost < traceNorm A + ε := by
  haveI : Nonempty (NuclearRep ℕ A) := hA
  exact exists_lt_of_ciInf_lt (f := fun r : NuclearRep ℕ A => r.cost) (lt_add_of_pos_right _ hε)

/-- Transfer of a per-presentation estimate `‖B‖₁ ≤ c · cost r` to `‖B‖₁ ≤ c ‖A‖₁`. -/
theorem traceNorm_le_mul {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {B : X →L[ℝ] Y} (hA : IsNuclear A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r : NuclearRep ℕ A, traceNorm B ≤ c * r.cost) : traceNorm B ≤ c * traceNorm A := by
  change traceNorm B ≤ c * ⨅ r : NuclearRep ℕ A, r.cost
  rw [Real.mul_iInf_of_nonneg hc]
  haveI : Nonempty (NuclearRep ℕ A) := hA
  exact le_ciInf h

end IsNuclear

/-! ### Trace and operator norm are dominated by the trace norm -/

theorem NuclearRep.abs_trace_le {ι : Type*} {A : E →L[ℝ] E} (r : NuclearRep ι A) :
    |trace A| ≤ r.cost := by
  have hb : ∀ i, ‖⟪r.y i, r.x i⟫_ℝ‖ ≤ ‖r.x i‖ * ‖r.y i‖ := fun i => by
    rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _
  have hs : Summable fun i => ‖⟪r.y i, r.x i⟫_ℝ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb r.summable
  rw [r.trace_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb r.summable)

theorem NuclearRep.opNorm_le {ι : Type*} {A : E →L[ℝ] F} (r : NuclearRep ι A) :
    ‖A‖ ≤ r.cost := by
  refine A.opNorm_le_bound r.cost_nonneg fun v => ?_
  have hb : ∀ i, ‖⟪r.y i, v⟫_ℝ • r.x i‖ ≤ ‖r.x i‖ * ‖r.y i‖ * ‖v‖ := fun i => by
    rw [norm_smul, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (r.y i) v
    have h0 := norm_nonneg (r.x i)
    nlinarith
  have hs' : Summable fun i => ‖r.x i‖ * ‖r.y i‖ * ‖v‖ := r.summable.mul_right _
  have hs : Summable fun i => ‖⟪r.y i, v⟫_ℝ • r.x i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs'
  rw [r.apply_eq v]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hs').trans_eq ?_)
  rw [tsum_mul_right]; rfl

/-- `|Tr A| ≤ ‖A‖₁`. -/
theorem IsNuclear.abs_trace_le {A : E →L[ℝ] E} (hA : IsNuclear A) : |trace A| ≤ traceNorm A :=
  hA.le_traceNorm fun r => r.abs_trace_le

/-- `‖A‖ ≤ ‖A‖₁`. -/
theorem IsNuclear.opNorm_le_traceNorm {A : E →L[ℝ] F} (hA : IsNuclear A) : ‖A‖ ≤ traceNorm A :=
  hA.le_traceNorm fun r => r.opNorm_le

/-! ### Norm axioms -/

theorem traceNorm_zero : traceNorm (0 : E →L[ℝ] F) = 0 := by
  refine le_antisymm ?_ (traceNorm_nonneg _)
  let r : NuclearRep ℕ (0 : E →L[ℝ] F) := ⟨fun _ => 0, fun _ => 0, by simp, fun v => by simp⟩
  refine r.traceNorm_le.trans_eq ?_
  simp [NuclearRep.cost, r]

/-- The presentation of `A + A'` obtained by concatenation. -/
def NuclearRep.add {A A' : E →L[ℝ] F} (r : NuclearRep ℕ A) (r' : NuclearRep ℕ A') :
    NuclearRep (ℕ ⊕ ℕ) (A + A') :=
  ⟨Sum.elim r.x r'.x, Sum.elim r.y r'.y, by
    refine Summable.sum _ ?_ ?_
    · simpa [Function.comp_def] using r.summable
    · simpa [Function.comp_def] using r'.summable, fun v => by
    refine HasSum.sum ?_ ?_
    · simpa [Function.comp_def] using r.hasSum v
    · simpa [Function.comp_def] using r'.hasSum v⟩

theorem NuclearRep.cost_add {A A' : E →L[ℝ] F} (r : NuclearRep ℕ A) (r' : NuclearRep ℕ A') :
    (r.add r').cost = r.cost + r'.cost := by
  refine (HasSum.sum ?_ ?_).tsum_eq
  · simpa [Function.comp_def, NuclearRep.add] using r.hasSum_cost
  · simpa [Function.comp_def, NuclearRep.add] using r'.hasSum_cost

/-- **Triangle inequality** `‖A + A'‖₁ ≤ ‖A‖₁ + ‖A'‖₁`. -/
theorem traceNorm_add_le {A A' : E →L[ℝ] F} (hA : IsNuclear A) (hA' : IsNuclear A') :
    traceNorm (A + A') ≤ traceNorm A + traceNorm A' := by
  have h1 : ∀ (r : NuclearRep ℕ A) (r' : NuclearRep ℕ A'),
      traceNorm (A + A') ≤ r.cost + r'.cost := fun r r' =>
    (r.add r').traceNorm_le.trans_eq (r.cost_add r')
  have h2 : ∀ r' : NuclearRep ℕ A', traceNorm (A + A') - r'.cost ≤ traceNorm A := fun r' =>
    hA.le_traceNorm fun r => by linarith [h1 r r']
  have h3 : traceNorm (A + A') - traceNorm A ≤ traceNorm A' :=
    hA'.le_traceNorm fun r' => by linarith [h2 r']
  linarith

theorem traceNorm_smul_le {A : E →L[ℝ] F} (hA : IsNuclear A) (c : ℝ) :
    traceNorm (c • A) ≤ |c| * traceNorm A := by
  refine hA.traceNorm_le_mul (B := c • A) (abs_nonneg c) fun r => ?_
  let r' : NuclearRep ℕ (c • A) :=
    ⟨fun i => c • r.x i, r.y, by simpa [norm_smul, mul_assoc] using r.summable.mul_left ‖c‖,
      fun v => by simpa [smul_comm c] using (r.hasSum v).const_smul c⟩
  refine r'.traceNorm_le.trans_eq ?_
  have : HasSum (fun i => ‖r'.x i‖ * ‖r'.y i‖) (|c| * r.cost) := by
    simpa [r', norm_smul, mul_assoc] using r.hasSum_cost.mul_left |c|
  exact this.tsum_eq

/-- **Homogeneity** `‖c • A‖₁ = |c| ‖A‖₁` (no hypothesis: both sides vanish for non-nuclear
`A`, `c ≠ 0`). -/
theorem traceNorm_smul (c : ℝ) (A : E →L[ℝ] F) : traceNorm (c • A) = |c| * traceNorm A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [traceNorm_zero]
  by_cases hA : IsNuclear A
  · refine le_antisymm (traceNorm_smul_le hA c) ?_
    have h := traceNorm_smul_le (hA.smul c) c⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.2 hc
    calc |c| * traceNorm A ≤ |c| * (|c|⁻¹ * traceNorm (c • A)) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = traceNorm (c • A) := by field_simp
  · have hcA : ¬ IsNuclear (c • A) := fun h => hA (by
      simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹)
    rw [traceNorm_of_not_isNuclear hA, traceNorm_of_not_isNuclear hcA, mul_zero]

theorem traceNorm_neg (A : E →L[ℝ] F) : traceNorm (-A) = traceNorm A := by
  simpa using traceNorm_smul (-1) A

theorem traceNorm_sub_le {A A' : E →L[ℝ] F} (hA : IsNuclear A) (hA' : IsNuclear A') :
    traceNorm (A - A') ≤ traceNorm A + traceNorm A' := by
  simpa [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le hA hA'.neg

theorem traceNorm_sub_comm (A A' : E →L[ℝ] F) : traceNorm (A - A') = traceNorm (A' - A) := by
  rw [← neg_sub, traceNorm_neg]

/-! ### Ideal estimates -/

/-- `‖B ∘ A‖₁ ≤ ‖B‖ ‖A‖₁`. -/
theorem IsNuclear.traceNorm_comp_left_le {A : E →L[ℝ] F} (hA : IsNuclear A) (B : F →L[ℝ] G) :
    traceNorm (B.comp A) ≤ ‖B‖ * traceNorm A := by
  refine hA.traceNorm_le_mul (B := B.comp A) (norm_nonneg B) fun r => ?_
  have hb : ∀ i, ‖B (r.x i)‖ * ‖r.y i‖ ≤ ‖B‖ * (‖r.x i‖ * ‖r.y i‖) := fun i => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
  have hs : Summable fun i => ‖B (r.x i)‖ * ‖r.y i‖ :=
    Summable.of_nonneg_of_le (fun i => by positivity) hb (r.summable.mul_left ‖B‖)
  let r' : NuclearRep ℕ (B.comp A) :=
    ⟨fun i => B (r.x i), r.y, hs, fun v => by simpa using B.hasSum (r.hasSum v)⟩
  refine r'.traceNorm_le.trans ?_
  refine (hs.tsum_le_tsum hb (r.summable.mul_left ‖B‖)).trans_eq ?_
  rw [tsum_mul_left]; rfl

/-- `‖A ∘ B‖₁ ≤ ‖A‖₁ ‖B‖`. -/
theorem IsNuclear.traceNorm_comp_right_le {A : E →L[ℝ] F} (hA : IsNuclear A) (B : G →L[ℝ] E) :
    traceNorm (A.comp B) ≤ traceNorm A * ‖B‖ := by
  rw [mul_comm]
  refine hA.traceNorm_le_mul (B := A.comp B) (norm_nonneg B) fun r => ?_
  have hb : ∀ i, ‖r.x i‖ * ‖ContinuousLinearMap.adjoint B (r.y i)‖ ≤
      ‖B‖ * (‖r.x i‖ * ‖r.y i‖) := fun i => by
    calc ‖r.x i‖ * ‖ContinuousLinearMap.adjoint B (r.y i)‖
        ≤ ‖r.x i‖ * (‖B‖ * ‖r.y i‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine ((ContinuousLinearMap.adjoint B).le_opNorm _).trans_eq ?_
          rw [LinearIsometryEquiv.norm_map]
      _ = ‖B‖ * (‖r.x i‖ * ‖r.y i‖) := by ring
  have hs : Summable fun i => ‖r.x i‖ * ‖ContinuousLinearMap.adjoint B (r.y i)‖ :=
    Summable.of_nonneg_of_le (fun i => by positivity) hb (r.summable.mul_left ‖B‖)
  let r' : NuclearRep ℕ (A.comp B) :=
    ⟨r.x, fun i => ContinuousLinearMap.adjoint B (r.y i), hs, fun v => by
      simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
      exact r.hasSum (B v)⟩
  refine r'.traceNorm_le.trans ?_
  refine (hs.tsum_le_tsum hb (r.summable.mul_left ‖B‖)).trans_eq ?_
  rw [tsum_mul_left]; rfl

/-! ### Hilbert–Schmidt operators -/

/-- The Hilbert–Schmidt norm `‖C‖_HS = √(∑ k ‖C bₖ‖²)` (chosen basis; basis independent by
`hsNormSq_congr`). It is `0` if `C` is not Hilbert–Schmidt. -/
def hsNorm (C : E →L[ℝ] F) : ℝ := Real.sqrt (hsNormSq C (stdBasis E)).toReal

theorem hsNorm_nonneg (C : E →L[ℝ] F) : 0 ≤ hsNorm C := Real.sqrt_nonneg _

theorem hsNorm_sq_eq_tsum {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : hsNorm C ^ 2 = ∑' k, ‖C (b k)‖ ^ 2 := by
  have h := (IsHilbertSchmidt.iff_basis C b).1 hC
  rw [hsNorm, Real.sq_sqrt ENNReal.toReal_nonneg, hsNormSq_congr C (stdBasis E) b, hsNormSq,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp

theorem hsNorm_eq_sqrt_tsum {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : hsNorm C = Real.sqrt (∑' k, ‖C (b k)‖ ^ 2) := by
  rw [← hsNorm_sq_eq_tsum hC b, Real.sqrt_sq (hsNorm_nonneg C)]

theorem hsNorm_adjoint (C : E →L[ℝ] F) : hsNorm (ContinuousLinearMap.adjoint C) = hsNorm C := by
  rw [hsNorm, hsNorm, hsNormSq_eq_adjoint C (stdBasis E) (stdBasis F)]

/-- Cauchy–Schwarz for square-summable families. -/
theorem tsum_mul_le_sqrt_tsum_mul_sqrt_tsum {κ : Type*} {f g : κ → ℝ}
    (hf2 : Summable fun k => f k ^ 2) (hg2 : Summable fun k => g k ^ 2) :
    ∑' k, f k * g k ≤ Real.sqrt (∑' k, f k ^ 2) * Real.sqrt (∑' k, g k ^ 2) := by
  refine tsum_le_of_sum_le' (by positivity) fun s => ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (hf2.sum_le_tsum s fun k _ => sq_nonneg _))
    (Real.sqrt_le_sqrt (hg2.sum_le_tsum s fun k _ => sq_nonneg _)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- **HS · HS is trace class with `‖C ∘ D‖₁ ≤ ‖C‖_HS ‖D‖_HS`.** -/
theorem IsHilbertSchmidt.traceNorm_comp_le {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {C : H →L[ℝ] V} {D : V →L[ℝ] H} (hC : IsHilbertSchmidt C)
    (hD : IsHilbertSchmidt D) : traceNorm (C.comp D) ≤ hsNorm C * hsNorm D := by
  let f := stdBasis H
  refine (IsHilbertSchmidt.compRep hC hD f).traceNorm_le.trans ?_
  rw [hsNorm_eq_sqrt_tsum hC f, ← hsNorm_adjoint D, hsNorm_eq_sqrt_tsum hD.adjoint f]
  exact tsum_mul_le_sqrt_tsum_mul_sqrt_tsum (hC.summable_sq f) (hD.adjoint.summable_sq f)

/-- `‖P* ∘ Q‖₁ ≤ ‖P‖_HS ‖Q‖_HS` for Hilbert–Schmidt `P, Q : B → H`. -/
theorem IsHilbertSchmidt.traceNorm_adjoint_comp_le {P Q : E →L[ℝ] F} (hP : IsHilbertSchmidt P)
    (hQ : IsHilbertSchmidt Q) :
    traceNorm ((ContinuousLinearMap.adjoint P).comp Q) ≤ hsNorm P * hsNorm Q := by
  simpa [hsNorm_adjoint] using hP.adjoint.traceNorm_comp_le hQ

theorem IsHilbertSchmidt.isNuclear_adjoint_comp {P Q : E →L[ℝ] F} (hP : IsHilbertSchmidt P)
    (hQ : IsHilbertSchmidt Q) : IsNuclear ((ContinuousLinearMap.adjoint P).comp Q) :=
  hP.adjoint.isNuclear_comp hQ

/-! ### Continuity of the trace in the trace norm -/

/-- `|Tr A − Tr A'| ≤ ‖A − A'‖₁`: the trace is `1`-Lipschitz for the trace norm. -/
theorem IsNuclear.abs_trace_sub_le {A A' : E →L[ℝ] E} (hA : IsNuclear A) (hA' : IsNuclear A') :
    |trace A - trace A'| ≤ traceNorm (A - A') := by
  rw [← hA.trace_sub hA']; exact (hA.sub hA').abs_trace_le

/-- **Dominated-convergence form**: if `‖Aₙ‖₁ → 0` (with `Aₙ` eventually nuclear), then
`Tr Aₙ → 0`. -/
theorem tendsto_trace_of_tendsto_traceNorm {α : Type*} {l : Filter α} {A : α → E →L[ℝ] E}
    (hA : ∀ᶠ n in l, IsNuclear (A n)) (h : Tendsto (fun n => traceNorm (A n)) l (𝓝 0)) :
    Tendsto (fun n => trace (A n)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hA] with n hn
  rw [Real.norm_eq_abs]; exact hn.abs_trace_le

/-- **Continuity of the trace**: `‖Aₙ − A‖₁ → 0` implies `Tr Aₙ → Tr A`. -/
theorem tendsto_trace_of_tendsto_traceNorm_sub {α : Type*} {l : Filter α} {A : α → E →L[ℝ] E}
    {A₀ : E →L[ℝ] E} (hA : ∀ᶠ n in l, IsNuclear (A n)) (hA₀ : IsNuclear A₀)
    (h : Tendsto (fun n => traceNorm (A n - A₀)) l (𝓝 0)) :
    Tendsto (fun n => trace (A n)) l (𝓝 (trace A₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hA] with n hn
  rw [Real.norm_eq_abs]; exact hn.abs_trace_sub_le hA₀

/-- Trace-norm convergence implies operator-norm convergence. -/
theorem tendsto_opNorm_of_tendsto_traceNorm_sub {α : Type*} {l : Filter α}
    {A : α → E →L[ℝ] F} {A₀ : E →L[ℝ] F} (hA : ∀ᶠ n in l, IsNuclear (A n)) (hA₀ : IsNuclear A₀)
    (h : Tendsto (fun n => traceNorm (A n - A₀)) l (𝓝 0)) : Tendsto A l (𝓝 A₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hA] with n hn
  exact (hn.sub hA₀).opNorm_le_traceNorm

/-- The trace is continuous at a nuclear `A₀` along any filter on nuclear operators converging in
trace norm; sequential form with an explicit dominating sequence. -/
theorem tendsto_trace_of_traceNorm_sub_le {α : Type*} {l : Filter α} {A : α → E →L[ℝ] E}
    {A₀ : E →L[ℝ] E} {g : α → ℝ} (hA : ∀ᶠ n in l, IsNuclear (A n)) (hA₀ : IsNuclear A₀)
    (hle : ∀ᶠ n in l, traceNorm (A n - A₀) ≤ g n) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun n => trace (A n)) l (𝓝 (trace A₀)) :=
  tendsto_trace_of_tendsto_traceNorm_sub hA hA₀
    (squeeze_zero' (Eventually.of_forall fun _ => traceNorm_nonneg _) hle hg)

/-! ### Resolvent differences -/

/-- **Resolvent-difference identity.** If `L_f` is a left inverse of `N_f` and `L_c` a right
inverse of `N_c`, then `L_f − L_c = −L_f (N_f − N_c) L_c`. -/
theorem inv_sub_inv_eq {Nf Nc : E →L[ℝ] F} {Lf Lc : F →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ F) :
    Lf - Lc = -(Lf.comp ((Nf - Nc).comp Lc)) := by
  ext v
  have h1 : Lf (Nf (Lc v)) = Lc v := by
    simpa using congrArg (fun T : E →L[ℝ] E => T (Lc v)) hf
  have h2 : Nc (Lc v) = v := by simpa using congrArg (fun T : F →L[ℝ] F => T v) hc
  simp [h1, h2]

theorem isNuclear_inv_sub_inv {Nf Nc : E →L[ℝ] F} {Lf Lc : F →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ F) (hN : IsNuclear (Nf - Nc)) :
    IsNuclear (Lf - Lc) := by
  rw [inv_sub_inv_eq hf hc]; exact ((hN.comp_right Lc).comp_left Lf).neg

/-- `‖L_f − L_c‖₁ ≤ ‖L_f‖ ‖N_f − N_c‖₁ ‖L_c‖`. -/
theorem traceNorm_inv_sub_inv_le {Nf Nc : E →L[ℝ] F} {Lf Lc : F →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ F) (hN : IsNuclear (Nf - Nc)) :
    traceNorm (Lf - Lc) ≤ ‖Lf‖ * traceNorm (Nf - Nc) * ‖Lc‖ := by
  rw [inv_sub_inv_eq hf hc, traceNorm_neg, mul_assoc]
  exact ((hN.comp_right Lc).traceNorm_comp_left_le Lf).trans
    (mul_le_mul_of_nonneg_left (hN.traceNorm_comp_right_le Lc) (norm_nonneg _))

theorem abs_trace_inv_sub_inv_le {Nf Nc Lf Lc : E →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ E) (hN : IsNuclear (Nf - Nc)) :
    |trace (Lf - Lc)| ≤ ‖Lf‖ * traceNorm (Nf - Nc) * ‖Lc‖ :=
  (isNuclear_inv_sub_inv hf hc hN).abs_trace_le.trans (traceNorm_inv_sub_inv_le hf hc hN)

/-- The resolvent-difference identity for invertible operators:
`N_f⁻¹ − N_c⁻¹ = −N_f⁻¹ (N_f − N_c) N_c⁻¹`. -/
theorem symm_sub_symm_eq (Nf Nc : E ≃L[ℝ] F) :
    (Nf.symm : F →L[ℝ] E) - (Nc.symm : F →L[ℝ] E) =
      -((Nf.symm : F →L[ℝ] E).comp (((Nf : E →L[ℝ] F) - (Nc : E →L[ℝ] F)).comp
        (Nc.symm : F →L[ℝ] E))) :=
  inv_sub_inv_eq (by ext; simp) (by ext; simp)

theorem traceNorm_symm_sub_symm_le (Nf Nc : E ≃L[ℝ] F)
    (hN : IsNuclear ((Nf : E →L[ℝ] F) - (Nc : E →L[ℝ] F))) :
    traceNorm ((Nf.symm : F →L[ℝ] E) - (Nc.symm : F →L[ℝ] E)) ≤
      ‖(Nf.symm : F →L[ℝ] E)‖ * traceNorm ((Nf : E →L[ℝ] F) - (Nc : E →L[ℝ] F)) *
        ‖(Nc.symm : F →L[ℝ] E)‖ :=
  traceNorm_inv_sub_inv_le (by ext; simp) (by ext; simp) hN

end ArithCoh.Jorgenson.Gluing.Nuclear
