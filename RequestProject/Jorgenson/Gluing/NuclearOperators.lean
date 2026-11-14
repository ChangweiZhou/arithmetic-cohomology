module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# A minimal nuclear (trace-class) operator library (gluing route, item B5)

Mathlib has no trace class. This file provides exactly what the gluing route of
`docs/Jorgenson/DESIGN_SPIKE_C3C4.md` (§2.2(b), item B5) needs to pass from the Krein formula
`G − G_D = P R⁻¹ P*` to `Tr(G − G_D) = Tr(R⁻¹ R′)`: real Hilbert spaces, nuclear operators as
norm-summable sums of rank-ones, a basis-independent trace, the two-sided ideal property,
cyclicity, and Hilbert–Schmidt operators with `Tr(CD) = Tr(DC)`.

All spaces are real, complete inner product spaces (no separability is needed: summable
families have countable support).

* `NuclearRep ι A`: a presentation `A v = ∑ i, ⟪y i, v⟫ • x i` with `∑ ‖x i‖ ‖y i‖ < ∞`.
  `IsNuclear A`: such a presentation exists (indexed by `ℕ`; `IsNuclear.of_rep` reindexes any
  index type through the countable support).
* `NuclearRep.hasSum_diag`: for *every* Hilbert basis `b`,
  `∑ k, ⟪b k, A (b k)⟫ = ∑ i, ⟪y i, x i⟫` (absolutely convergent). Hence
  `trace A := ∑' k, ⟪b₀ k, A (b₀ k)⟫` (a fixed chosen basis `b₀ = stdBasis E`) satisfies
  `trace_eq_tsum_basis` (basis independence) and `NuclearRep.trace_eq` (presentation
  independence).
* Finite rank: `isNuclear_finiteSum`, `trace_finiteSum` (`Tr(∑ |xᵢ⟩⟨yᵢ|) = ∑ ⟪yᵢ, xᵢ⟫`);
  in finite dimension every operator is nuclear and `trace` is `LinearMap.trace`.
* Ideal: `IsNuclear.comp_left`, `IsNuclear.comp_right`, `add`, `smul`, `neg`, `sub`; `trace` is
  linear on nuclear operators.
* Cyclicity: `trace_comp_comm` — `Tr(A ∘ B) = Tr(B ∘ A)` for `A : E →L F` nuclear and
  `B : F →L E` bounded.
* Hilbert–Schmidt: `hsNormSq C b = ∑ k, ‖C (b k)‖²` (in `ℝ≥0∞`), `hsNormSq_eq_adjoint`
  (`= ∑ ‖C* e_j‖²` for any basis `e` of the target), hence basis independence;
  `IsHilbertSchmidt`, its ideal properties, and `IsHilbertSchmidt.isNuclear_comp`,
  `IsHilbertSchmidt.trace_comp_comm`: for `C : H →L V` and `D : V →L H` Hilbert–Schmidt,
  `C ∘ D` and `D ∘ C` are nuclear and `Tr(C ∘ D) = Tr(D ∘ C)`.
* `IsNuclear.summable_abs_diag`: the diagonal of a nuclear operator is absolutely summable in
  any basis (used to show `P` is Hilbert–Schmidt when `P R⁻¹ P*` is trace class).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal NNReal
open Filter

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Nuclear

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-! ### Bessel-type estimate -/

/-- `∑ k |⟪y, b k⟫ ⟪b k, x⟫| ≤ ‖y‖ ‖x‖` for an orthonormal family (finite sums). -/
theorem sum_abs_inner_mul_inner_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℝ b) (x y : E)
    (s : Finset κ) : ∑ k ∈ s, |⟪y, b k⟫_ℝ * ⟪b k, x⟫_ℝ| ≤ ‖y‖ * ‖x‖ := by
  have h1 : ∑ k ∈ s, |⟪y, b k⟫_ℝ * ⟪b k, x⟫_ℝ| =
      ∑ k ∈ s, |⟪b k, y⟫_ℝ| * |⟪b k, x⟫_ℝ| := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul, real_inner_comm]
  rw [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  have hy : ∑ k ∈ s, |⟪b k, y⟫_ℝ| ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using hb.sum_inner_products_le y (s := s)
  have hx : ∑ k ∈ s, |⟪b k, x⟫_ℝ| ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using hb.sum_inner_products_le x (s := s)
  have := mul_le_mul (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

theorem summable_abs_inner_mul_inner {κ : Type*} {b : κ → E} (hb : Orthonormal ℝ b) (x y : E) :
    Summable (fun k => |⟪y, b k⟫_ℝ * ⟪b k, x⟫_ℝ|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_inner_mul_inner_le hb x y)

theorem tsum_abs_inner_mul_inner_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℝ b) (x y : E) :
    ∑' k, |⟪y, b k⟫_ℝ * ⟪b k, x⟫_ℝ| ≤ ‖y‖ * ‖x‖ :=
  (summable_abs_inner_mul_inner hb x y).tsum_le_of_sum_le (sum_abs_inner_mul_inner_le hb x y)

/-! ### Nuclear presentations -/

/-- A nuclear presentation of `A : E →L[ℝ] F`: `A v = ∑ i, ⟪y i, v⟫ • x i`, with
`∑ ‖x i‖ ‖y i‖ < ∞`, i.e. `A = ∑ |x i⟩⟨y i|` with norm-summable rank-one terms. -/
structure NuclearRep (ι : Type*) (A : E →L[ℝ] F) where
  /-- The output vectors. -/
  x : ι → F
  /-- The input functionals (as vectors, via the inner product). -/
  y : ι → E
  summable : Summable fun i => ‖x i‖ * ‖y i‖
  hasSum : ∀ v, HasSum (fun i => ⟪y i, v⟫_ℝ • x i) (A v)

/-- `A` is nuclear (trace class): it has a nuclear presentation, indexed by `ℕ`. -/
def IsNuclear (A : E →L[ℝ] F) : Prop := Nonempty (NuclearRep ℕ A)

namespace NuclearRep

variable {ι : Type*} {A : E →L[ℝ] F}

theorem apply_eq (r : NuclearRep ι A) (v : E) : A v = ∑' i, ⟪r.y i, v⟫_ℝ • r.x i :=
  (r.hasSum v).tsum_eq.symm

theorem term_eq_zero_of_not_mem_support (r : NuclearRep ι A) {i : ι}
    (hi : i ∉ Function.support fun i => ‖r.x i‖ * ‖r.y i‖) (v : E) :
    ⟪r.y i, v⟫_ℝ • r.x i = 0 := by
  simp only [Function.mem_support, ne_eq, not_not, mul_eq_zero, norm_eq_zero] at hi
  rcases hi with h | h <;> simp [h]

/-- Reindex a presentation along its (countable) support into `ℕ`. -/
def toNat (r : NuclearRep ι A) : NuclearRep ℕ A := by
  classical
  let s := Function.support fun i => ‖r.x i‖ * ‖r.y i‖
  have hs : s.Countable := r.summable.countable_support
  haveI : Encodable s := hs.toEncodable
  let e : s → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  refine
    { x := Function.extend e (fun a : s => r.x a) 0
      y := Function.extend e (fun a : s => r.y a) 0
      summable := ?_
      hasSum := ?_ }
  · have hfun : (fun n => ‖Function.extend e (fun a : s => r.x a) 0 n‖ *
        ‖Function.extend e (fun a : s => r.y a) 0 n‖) =
        Function.extend e (fun a : s => ‖r.x a‖ * ‖r.y a‖) 0 := by
      funext n
      by_cases h : ∃ a, e a = n
      · obtain ⟨a, rfl⟩ := h
        simp only [he.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero, mul_zero]
    rw [hfun]
    exact ((hasSum_extend_zero he).2 (r.summable.subtype s).hasSum).summable
  · intro v
    have hfun : (fun n => ⟪Function.extend e (fun a : s => r.y a) 0 n, v⟫_ℝ •
        Function.extend e (fun a : s => r.x a) 0 n) =
        Function.extend e (fun a : s => ⟪r.y a, v⟫_ℝ • r.x a) 0 := by
      funext n
      by_cases h : ∃ a, e a = n
      · obtain ⟨a, rfl⟩ := h
        simp only [he.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]
    rw [hfun, hasSum_extend_zero he]
    have hsub : Function.support (fun i => ⟪r.y i, v⟫_ℝ • r.x i) ⊆ s := by
      intro i hi
      by_contra h
      exact hi (r.term_eq_zero_of_not_mem_support h v)
    exact (hasSum_subtype_iff_of_support_subset hsub).2 (r.hasSum v)

/-- `∑ i, ⟪y i, x i⟫` converges absolutely. -/
theorem summable_inner {A : E →L[ℝ] E} (r : NuclearRep ι A) :
    Summable fun i => ⟪r.y i, r.x i⟫_ℝ :=
  Summable.of_norm_bounded r.summable fun i => by
    rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _

/-- **The trace formula.** For a nuclear presentation and *any* Hilbert basis `b`,
`∑ k, ⟪b k, A (b k)⟫ = ∑ i, ⟪y i, x i⟫`. -/
theorem hasSum_diag {A : E →L[ℝ] E} (r : NuclearRep ι A) {κ : Type*}
    (b : HilbertBasis κ ℝ E) :
    HasSum (fun k => ⟪b k, A (b k)⟫_ℝ) (∑' i, ⟪r.y i, r.x i⟫_ℝ) := by
  set f : ι × κ → ℝ := fun p => ⟪r.y p.1, b p.2⟫_ℝ * ⟪b p.2, r.x p.1⟫_ℝ with hf
  have hfib : ∀ i, Summable fun k => |f (i, k)| := fun i =>
    summable_abs_inner_mul_inner b.orthonormal (r.x i) (r.y i)
  have habs : Summable fun p => |f p| := by
    refine (summable_prod_of_nonneg (fun p => abs_nonneg (f p))).2 ⟨hfib, ?_⟩
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k => abs_nonneg _)
      (fun i => ?_) r.summable
    rw [mul_comm]
    exact tsum_abs_inner_mul_inner_le b.orthonormal (r.x i) (r.y i)
  have hsum : Summable f := habs.of_abs
  -- swap the order: the product family over `κ × ι`
  have hsum' : Summable (f ∘ Prod.swap) :=
    (Equiv.prodComm κ ι).summable_iff.2 hsum
  have hdiag : ∀ k, HasSum (fun i => (f ∘ Prod.swap) (k, i)) ⟪b k, A (b k)⟫_ℝ := by
    intro k
    have := ((innerSL ℝ (b k)).hasSum (r.hasSum (b k)))
    simp only [innerSL_apply_apply, inner_smul_right] at this
    simpa [hf, mul_comm] using this
  have htot : HasSum (f ∘ Prod.swap) (∑' i, ⟪r.y i, r.x i⟫_ℝ) := by
    have h1 : HasSum f (∑' i, ∑' k, f (i, k)) := by
      have := hsum.hasSum
      rwa [hsum.tsum_prod] at this
    have h2 : ∀ i, ∑' k, f (i, k) = ⟪r.y i, r.x i⟫_ℝ := fun i =>
      b.tsum_inner_mul_inner (r.y i) (r.x i)
    simp only [h2] at h1
    exact (Equiv.prodComm κ ι).hasSum_iff.2 h1
  exact htot.prod_fiberwise hdiag

end NuclearRep

/-! ### The trace -/

/-- The index set of the chosen Hilbert basis of `E`. -/
def StdIndex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Set E :=
  Classical.choose (exists_hilbertBasis ℝ E)

/-- A fixed (chosen) Hilbert basis of `E`; the trace does not depend on it
(`trace_eq_tsum_basis`). -/
def stdBasis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    HilbertBasis (StdIndex E) ℝ E :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ E))

/-- The trace `Tr A = ∑' k, ⟪b₀ k, A (b₀ k)⟫` in the chosen basis `b₀ = stdBasis E`. For
nuclear `A` this is absolutely convergent and basis independent. -/
def trace (A : E →L[ℝ] E) : ℝ := ∑' k, ⟪stdBasis E k, A (stdBasis E k)⟫_ℝ

namespace NuclearRep

variable {ι : Type*} {A : E →L[ℝ] E}

/-- Presentation independence: `Tr A = ∑ i, ⟪y i, x i⟫` for any nuclear presentation. -/
theorem trace_eq (r : NuclearRep ι A) : trace A = ∑' i, ⟪r.y i, r.x i⟫_ℝ :=
  (r.hasSum_diag (stdBasis E)).tsum_eq

end NuclearRep

namespace IsNuclear

theorem of_rep {ι : Type*} {A : E →L[ℝ] F} (r : NuclearRep ι A) : IsNuclear A := ⟨r.toNat⟩

/-- The diagonal of a nuclear operator in any Hilbert basis sums to its trace. -/
theorem hasSum_diag {A : E →L[ℝ] E} (hA : IsNuclear A) {κ : Type*} (b : HilbertBasis κ ℝ E) :
    HasSum (fun k => ⟪b k, A (b k)⟫_ℝ) (trace A) := by
  obtain ⟨r⟩ := hA
  rw [r.trace_eq]; exact r.hasSum_diag b

/-- **Basis independence of the trace.** -/
theorem trace_eq_tsum_basis {A : E →L[ℝ] E} (hA : IsNuclear A) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : trace A = ∑' k, ⟪b k, A (b k)⟫_ℝ :=
  (hA.hasSum_diag b).tsum_eq.symm

/-- The diagonal of a nuclear operator is absolutely summable in every basis. -/
theorem summable_abs_diag {A : E →L[ℝ] E} (hA : IsNuclear A) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : Summable fun k => |⟪b k, A (b k)⟫_ℝ| :=
  (hA.hasSum_diag b).summable.abs

theorem zero : IsNuclear (0 : E →L[ℝ] F) :=
  of_rep (ι := Empty) ⟨Empty.elim, Empty.elim, summable_empty, fun v => by
    simp⟩

/-- Left ideal: `B ∘ A` is nuclear for `A` nuclear and `B` bounded. -/
theorem comp_left {A : E →L[ℝ] F} (hA : IsNuclear A) (B : F →L[ℝ] G) :
    IsNuclear (B.comp A) := by
  obtain ⟨r⟩ := hA
  refine of_rep (ι := ℕ) ⟨fun i => B (r.x i), r.y, ?_, fun v => ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (r.summable.mul_left ‖B‖)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
  · simpa using B.hasSum (r.hasSum v)

/-- Right ideal: `A ∘ B` is nuclear for `A` nuclear and `B` bounded. -/
theorem comp_right {A : E →L[ℝ] F} (hA : IsNuclear A) (B : G →L[ℝ] E) :
    IsNuclear (A.comp B) := by
  obtain ⟨r⟩ := hA
  refine of_rep (ι := ℕ) ⟨r.x, fun i => ContinuousLinearMap.adjoint B (r.y i), ?_, fun v => ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (r.summable.mul_left ‖B‖)
    calc ‖r.x i‖ * ‖ContinuousLinearMap.adjoint B (r.y i)‖
        ≤ ‖r.x i‖ * (‖B‖ * ‖r.y i‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine ((ContinuousLinearMap.adjoint B).le_opNorm _).trans_eq ?_
          rw [LinearIsometryEquiv.norm_map]
      _ = ‖B‖ * (‖r.x i‖ * ‖r.y i‖) := by ring
  · simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
    exact r.hasSum (B v)

theorem add {A A' : E →L[ℝ] F} (hA : IsNuclear A) (hA' : IsNuclear A') :
    IsNuclear (A + A') := by
  obtain ⟨r⟩ := hA
  obtain ⟨r'⟩ := hA'
  refine of_rep (ι := ℕ ⊕ ℕ) ⟨Sum.elim r.x r'.x, Sum.elim r.y r'.y, ?_, fun v => ?_⟩
  · refine Summable.sum _ ?_ ?_
    · simpa [Function.comp_def] using r.summable
    · simpa [Function.comp_def] using r'.summable
  · refine HasSum.sum ?_ ?_
    · simpa [Function.comp_def] using r.hasSum v
    · simpa [Function.comp_def] using r'.hasSum v

theorem smul {A : E →L[ℝ] F} (hA : IsNuclear A) (c : ℝ) : IsNuclear (c • A) := by
  obtain ⟨r⟩ := hA
  refine of_rep (ι := ℕ) ⟨fun i => c • r.x i, r.y, ?_, fun v => ?_⟩
  · simpa [norm_smul, mul_assoc] using r.summable.mul_left ‖c‖
  · simpa [smul_comm c] using (r.hasSum v).const_smul c

theorem neg {A : E →L[ℝ] F} (hA : IsNuclear A) : IsNuclear (-A) := by
  simpa using hA.smul (-1)

theorem sub {A A' : E →L[ℝ] F} (hA : IsNuclear A) (hA' : IsNuclear A') :
    IsNuclear (A - A') := by
  simpa [sub_eq_add_neg] using hA.add hA'.neg

theorem trace_add {A A' : E →L[ℝ] E} (hA : IsNuclear A) (hA' : IsNuclear A') :
    trace (A + A') = trace A + trace A' := by
  have := (hA.hasSum_diag (stdBasis E)).add (hA'.hasSum_diag (stdBasis E))
  simp only [← inner_add_right] at this
  exact ((hA.add hA').hasSum_diag (stdBasis E)).unique (by simpa using this)

theorem trace_smul {A : E →L[ℝ] E} (hA : IsNuclear A) (c : ℝ) :
    trace (c • A) = c * trace A := by
  have := (hA.hasSum_diag (stdBasis E)).mul_left c
  simp only [← inner_smul_right] at this
  exact ((hA.smul c).hasSum_diag (stdBasis E)).unique (by simpa using this)

theorem trace_sub {A A' : E →L[ℝ] E} (hA : IsNuclear A) (hA' : IsNuclear A') :
    trace (A - A') = trace A - trace A' := by
  have := (hA.hasSum_diag (stdBasis E)).sub (hA'.hasSum_diag (stdBasis E))
  simp only [← inner_sub_right] at this
  exact ((hA.sub hA').hasSum_diag (stdBasis E)).unique (by simpa using this)

/-- **Cyclicity.** `Tr(A ∘ B) = Tr(B ∘ A)` for `A : E →L F` nuclear and `B : F →L E` bounded. -/
theorem trace_comp_comm {A : E →L[ℝ] F} (hA : IsNuclear A) (B : F →L[ℝ] E) :
    trace (A.comp B) = trace (B.comp A) := by
  obtain ⟨r⟩ := hA
  let r₁ : NuclearRep ℕ (A.comp B) :=
    ⟨r.x, fun i => ContinuousLinearMap.adjoint B (r.y i), by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        (r.summable.mul_left ‖B‖)
      calc ‖r.x i‖ * ‖ContinuousLinearMap.adjoint B (r.y i)‖
          ≤ ‖r.x i‖ * (‖B‖ * ‖r.y i‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine ((ContinuousLinearMap.adjoint B).le_opNorm _).trans_eq ?_
            rw [LinearIsometryEquiv.norm_map]
        _ = ‖B‖ * (‖r.x i‖ * ‖r.y i‖) := by ring,
      fun v => by
        simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
        exact r.hasSum (B v)⟩
  let r₂ : NuclearRep ℕ (B.comp A) :=
    ⟨fun i => B (r.x i), r.y, by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        (r.summable.mul_left ‖B‖)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _),
      fun v => by simpa using B.hasSum (r.hasSum v)⟩
  rw [r₁.trace_eq, r₂.trace_eq]
  simp [r₁, r₂, ContinuousLinearMap.adjoint_inner_left]

end IsNuclear

/-! ### Finite rank -/

/-- The finite-rank operator `v ↦ ∑ i, ⟪y i, v⟫ • x i`. -/
def finiteSum {ι : Type*} [Fintype ι] (x : ι → F) (y : ι → E) : E →L[ℝ] F :=
  ∑ i, (innerSL ℝ (y i)).smulRight (x i)

theorem finiteSum_apply {ι : Type*} [Fintype ι] (x : ι → F) (y : ι → E) (v : E) :
    finiteSum x y v = ∑ i, ⟪y i, v⟫_ℝ • x i := by
  simp [finiteSum]

/-- A finite-rank presentation. -/
def finiteSumRep {ι : Type*} [Fintype ι] (x : ι → F) (y : ι → E) :
    NuclearRep ι (finiteSum x y) :=
  ⟨x, y, (hasSum_fintype _).summable, fun v => by
    rw [finiteSum_apply]; exact hasSum_fintype _⟩

theorem isNuclear_finiteSum {ι : Type*} [Fintype ι] (x : ι → F) (y : ι → E) :
    IsNuclear (finiteSum x y) :=
  IsNuclear.of_rep (finiteSumRep x y)

/-- **Trace of a finite-rank operator**: `Tr(∑ |xᵢ⟩⟨yᵢ|) = ∑ ⟪yᵢ, xᵢ⟫`. -/
theorem trace_finiteSum {ι : Type*} [Fintype ι] (x : ι → E) (y : ι → E) :
    trace (finiteSum x y) = ∑ i, ⟪y i, x i⟫_ℝ := by
  rw [(finiteSumRep x y).trace_eq, tsum_fintype]; rfl

/-- In finite dimension every operator is nuclear. -/
theorem isNuclear_of_finiteDimensional [FiniteDimensional ℝ E] (A : E →L[ℝ] F) :
    IsNuclear A := by
  let b := stdOrthonormalBasis ℝ E
  have : A = finiteSum (fun i => A (b i)) (fun i => b i) := by
    ext v
    rw [finiteSum_apply]
    conv_lhs => rw [← b.sum_repr' v]
    simp [map_sum, map_smul]
  rw [this]; exact isNuclear_finiteSum _ _

/-- In finite dimension the trace is the algebraic trace. -/
theorem trace_eq_linearMap_trace [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    trace A = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
  let b := stdOrthonormalBasis ℝ E
  rw [(isNuclear_of_finiteDimensional A).trace_eq_tsum_basis b.toHilbertBasis, tsum_fintype,
    LinearMap.trace_eq_sum_inner _ b]
  simp

/-! ### Hilbert–Schmidt operators -/

/-- Parseval in `ℝ≥0∞`: `‖x‖² = ∑ j, ⟪e j, x⟫²`. -/
theorem ofReal_norm_sq_eq_tsum {ι : Type*} (e : HilbertBasis ι ℝ F) (x : F) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' j, ENNReal.ofReal (⟪e j, x⟫_ℝ ^ 2) := by
  have hs : Summable fun j => ⟪x, e j⟫_ℝ * ⟪e j, x⟫_ℝ := e.summable_inner_mul_inner x x
  have heq : (fun j => ⟪x, e j⟫_ℝ * ⟪e j, x⟫_ℝ) = fun j => ⟪e j, x⟫_ℝ ^ 2 := by
    funext j; rw [real_inner_comm, sq]
  rw [heq] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs, ← real_inner_self_eq_norm_sq,
    ← e.tsum_inner_mul_inner x x, heq]

/-- The squared Hilbert–Schmidt norm `∑ k, ‖C (b k)‖²` in a Hilbert basis `b` (in `ℝ≥0∞`). -/
def hsNormSq (C : E →L[ℝ] F) {κ : Type*} (b : HilbertBasis κ ℝ E) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (‖C (b k)‖ ^ 2)

/-- `∑ k ‖C bₖ‖² = ∑ j ‖C* eⱼ‖²` for Hilbert bases `b` of the source and `e` of the target. -/
theorem hsNormSq_eq_adjoint (C : E →L[ℝ] F) {κ ι : Type*} (b : HilbertBasis κ ℝ E)
    (e : HilbertBasis ι ℝ F) :
    hsNormSq C b = hsNormSq (ContinuousLinearMap.adjoint C) e := by
  unfold hsNormSq
  simp_rw [ofReal_norm_sq_eq_tsum e, ofReal_norm_sq_eq_tsum b (ContinuousLinearMap.adjoint C _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun k => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Basis independence of the Hilbert–Schmidt norm. -/
theorem hsNormSq_congr (C : E →L[ℝ] F) {κ κ' : Type*} (b : HilbertBasis κ ℝ E)
    (b' : HilbertBasis κ' ℝ E) : hsNormSq C b = hsNormSq C b' := by
  rw [hsNormSq_eq_adjoint C b (stdBasis F), hsNormSq_eq_adjoint C b' (stdBasis F)]

theorem hsNormSq_comp_left_le (C : E →L[ℝ] F) (B : F →L[ℝ] G) {κ : Type*}
    (b : HilbertBasis κ ℝ E) :
    hsNormSq (B.comp C) b ≤ ENNReal.ofReal (‖B‖ ^ 2) * hsNormSq C b := by
  unfold hsNormSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact B.le_opNorm _

/-- `C` is Hilbert–Schmidt: `∑ k ‖C bₖ‖² < ∞` (in one, equivalently every, Hilbert basis). -/
def IsHilbertSchmidt (C : E →L[ℝ] F) : Prop := hsNormSq C (stdBasis E) ≠ ⊤

namespace IsHilbertSchmidt

theorem iff_basis (C : E →L[ℝ] F) {κ : Type*} (b : HilbertBasis κ ℝ E) :
    IsHilbertSchmidt C ↔ hsNormSq C b ≠ ⊤ := by
  rw [IsHilbertSchmidt, hsNormSq_congr C (stdBasis E) b]

theorem adjoint_iff (C : E →L[ℝ] F) :
    IsHilbertSchmidt (ContinuousLinearMap.adjoint C) ↔ IsHilbertSchmidt C := by
  rw [IsHilbertSchmidt, IsHilbertSchmidt, hsNormSq_eq_adjoint C (stdBasis E) (stdBasis F)]

theorem adjoint {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) :
    IsHilbertSchmidt (ContinuousLinearMap.adjoint C) := (adjoint_iff C).2 hC

theorem summable_sq {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : Summable fun k => ‖C (b k)‖ ^ 2 := by
  have h := ENNReal.summable_toReal ((iff_basis C b).1 hC)
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h

theorem comp_left {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) (B : F →L[ℝ] G) :
    IsHilbertSchmidt (B.comp C) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    (hsNormSq_comp_left_le C B (stdBasis E))

theorem comp_right {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) (B : G →L[ℝ] E) :
    IsHilbertSchmidt (C.comp B) := by
  rw [← adjoint_iff, ContinuousLinearMap.adjoint_comp]
  exact hC.adjoint.comp_left _

/-- A nuclear presentation of `C ∘ D` from a Hilbert basis of the middle space. -/
def compRep {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {C : H →L[ℝ] V} {D : V →L[ℝ] H} (hC : IsHilbertSchmidt C) (hD : IsHilbertSchmidt D)
    {κ : Type*} (f : HilbertBasis κ ℝ H) :
    NuclearRep κ (C.comp D) where
  x j := C (f j)
  y j := ContinuousLinearMap.adjoint D (f j)
  summable := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((hC.summable_sq f).add (hD.adjoint.summable_sq f))
    have h1 := norm_nonneg (C (f j))
    have h2 := norm_nonneg (ContinuousLinearMap.adjoint D (f j))
    nlinarith [sq_nonneg (‖C (f j)‖ - ‖ContinuousLinearMap.adjoint D (f j)‖)]
  hasSum v := by
    have h := C.hasSum (f.hasSum_repr (D v))
    simp only [HilbertBasis.repr_apply_apply, map_smul] at h
    simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply] using h

/-- **HS · HS is nuclear.** -/
theorem isNuclear_comp {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {C : H →L[ℝ] V} {D : V →L[ℝ] H} (hC : IsHilbertSchmidt C) (hD : IsHilbertSchmidt D) :
    IsNuclear (C.comp D) :=
  IsNuclear.of_rep (compRep hC hD (stdBasis H))

/-- **Cyclicity for Hilbert–Schmidt operators**: `Tr(C ∘ D) = Tr(D ∘ C)`. -/
theorem trace_comp_comm {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {C : H →L[ℝ] V} {D : V →L[ℝ] H} (hC : IsHilbertSchmidt C) (hD : IsHilbertSchmidt D) :
    trace (C.comp D) = trace (D.comp C) := by
  rw [(compRep hC hD (stdBasis H)).trace_eq,
    (isNuclear_comp hD hC).trace_eq_tsum_basis (stdBasis H)]
  refine tsum_congr fun j => ?_
  simp [compRep, ContinuousLinearMap.adjoint_inner_left]

end IsHilbertSchmidt

/-- A positivity criterion: if `T` is nuclear and `c ‖K v‖² ≤ ⟪v, T v⟫` for all `v` (`c > 0`),
then `K` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_le_inner {T : E →L[ℝ] E} (hT : IsNuclear T) (K : E →L[ℝ] F)
    {c : ℝ} (hc : 0 < c) (hle : ∀ v, c * ‖K v‖ ^ 2 ≤ ⟪v, T v⟫_ℝ) : IsHilbertSchmidt K := by
  let b := stdBasis E
  have hnn : ∀ k, 0 ≤ ⟪b k, T (b k)⟫_ℝ / c := fun k =>
    div_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans (hle _)) hc.le
  have hsum : Summable fun k => ⟪b k, T (b k)⟫_ℝ / c := (hT.hasSum_diag b).summable.div_const c
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k, ⟪b k, T (b k)⟫_ℝ / c))
    ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact hle _

end ArithCoh.Jorgenson.Gluing.Nuclear
