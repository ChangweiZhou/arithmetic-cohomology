module

public import RequestProject.Jorgenson.Gluing.KerForm

/-!
# Hilbert–Schmidt criteria for the Poisson operator `P(λ)` (gluing route, B6 / `hdd`)

The operator whose Hilbert–Schmidt property drives the Krein trace identity
(`Krein.ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs`) is the **Poisson operator**
`P(λ) = ι ∘ E(λ) : B → H` of a closed form `F` (`Krein.ClosedForm.P`): the `λ`-harmonic extension
of a boundary datum, viewed in the ambient `L²` space. With `P(λ)` Hilbert–Schmidt,
`G_λ − G_{D,λ} = P R⁻¹ P*` and `R′(λ) = P* P` are nuclear and
`Tr(G_λ − G_{D,λ}) = Tr(R(λ)⁻¹ R′(λ))`.

This file reduces the Hilbert–Schmidt property of `P(λ)` to **diagonal sums of DtN differences**,
which for the collar annulus are explicit (`HilbertSchmidtAnnulus`).

* Generalities: `hsNormSq_mono`, `IsHilbertSchmidt.of_norm_le`, `hsNormSq_add_le`,
  `IsHilbertSchmidt.add`, `.smul`, `.sub`.
* **Variational mass bound** (`ClosedForm.norm_P_sq_le`, `KerClosedForm.mass_E_le`): for
  `s, t > 0`, `(t − s) ‖P(t) φ‖² ≤ ⟪(R(t) − R(s)) φ, φ⟫` (and the same with the mass form of a
  `KerClosedForm`). This is the Dirichlet principle at `s` tested on `E(t) φ`; no derivative in `λ`.
* **HS from a diagonal sum** (`ClosedForm.isHilbertSchmidt_P_of_diag`): if, in some Hilbert basis
  `b` of `B`, `Σ_k ⟪(R(t) − R(s)) b_k, b_k⟫ < ∞` (`0 < s < t`), then `P(t)` is Hilbert–Schmidt.
  Conversely (`ClosedForm.isNuclear_R_sub`) `R(t) − R(s) = (t − s) P(s)* P(t)` is nuclear when
  `P(s)` and `P(t)` are Hilbert–Schmidt.
* **`λ`-independence** (`ClosedForm.P_sub_eq`, `ClosedForm.isHilbertSchmidt_P_of_P`):
  `P(t) − P(s) = (s − t) G_{D,t} P(s)`, so HS at one `λ > 0` gives HS at every `λ > 0`.
* **Splitting** (`massSq`, `hsNormSq_P_eq_massSq_add`, `isHilbertSchmidt_P_iff_massSq`): for a
  `KerClosedSplitting` of `F` into an outside and an annulus piece,
  `‖P(t) φ‖² = m_out(E_out φ) + m_ann(E_ann φ)`, hence
  `P(t)` HS ⟺ both piece mass sums `Σ_k m(E b_k, E b_k)` are finite.
  `KerClosedForm.massSq_ne_top_of_diag` bounds a piece mass sum by the diagonal sum of its own DtN
  difference.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
  ArithCoh.Jorgenson.Gluing.KerForm

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.HilbertSchmidt

/-! ### Generalities on Hilbert–Schmidt operators -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem hsNormSq_mono {C D : E →L[ℝ] F} (h : ∀ v, ‖C v‖ ≤ ‖D v‖) {κ : Type*}
    (b : HilbertBasis κ ℝ E) : hsNormSq C b ≤ hsNormSq D b :=
  ENNReal.tsum_le_tsum fun _ =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h _) 2)

theorem _root_.ArithCoh.Jorgenson.Gluing.Nuclear.IsHilbertSchmidt.of_norm_le {C D : E →L[ℝ] F} (hD : IsHilbertSchmidt D)
    (h : ∀ v, ‖C v‖ ≤ ‖D v‖) : IsHilbertSchmidt C :=
  ne_top_of_le_ne_top hD (hsNormSq_mono h _)

theorem hsNormSq_add_le (C D : E →L[ℝ] F) {κ : Type*} (b : HilbertBasis κ ℝ E) :
    hsNormSq (C + D) b ≤ 2 * hsNormSq C b + 2 * hsNormSq D b := by
  unfold hsNormSq
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ContinuousLinearMap.add_apply]
  have h := norm_add_le (C (b k)) (D (b k))
  have h0 := norm_nonneg (C (b k) + D (b k))
  have h1 := norm_nonneg (C (b k))
  have h2 := norm_nonneg (D (b k))
  have h3 : ‖C (b k) + D (b k)‖ ^ 2 ≤ (‖C (b k)‖ + ‖D (b k)‖) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖C (b k)‖ - ‖D (b k)‖)]

theorem _root_.ArithCoh.Jorgenson.Gluing.Nuclear.IsHilbertSchmidt.add {C D : E →L[ℝ] F} (hC : IsHilbertSchmidt C)
    (hD : IsHilbertSchmidt D) : IsHilbertSchmidt (C + D) :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hC, ENNReal.mul_ne_top (by simp) hD⟩)
    (hsNormSq_add_le C D _)

theorem _root_.ArithCoh.Jorgenson.Gluing.Nuclear.IsHilbertSchmidt.smul {C : E →L[ℝ] F} (hC : IsHilbertSchmidt C) (c : ℝ) :
    IsHilbertSchmidt (c • C) := by
  have e : c • C = (c • ContinuousLinearMap.id ℝ F).comp C := by ext v; simp
  rw [e]; exact hC.comp_left _

theorem _root_.ArithCoh.Jorgenson.Gluing.Nuclear.IsHilbertSchmidt.sub {C D : E →L[ℝ] F} (hC : IsHilbertSchmidt C)
    (hD : IsHilbertSchmidt D) : IsHilbertSchmidt (C - D) := by
  rw [sub_eq_add_neg, show -D = (-1 : ℝ) • D by simp]
  exact hC.add (hD.smul _)

/-- **HS from a diagonal bound**: if `c ‖C v‖² ≤ ⟪T v, v⟫` (`c > 0`) and the diagonal of `T` in
the Hilbert basis `b` has finite (`ℝ≥0∞`) sum, then `C` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_diag {C : E →L[ℝ] F} {T : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hle : ∀ v, c * ‖C v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) {κ : Type*} (b : HilbertBasis κ ℝ E)
    (h : ∑' k, ENNReal.ofReal ⟪T (b k), b k⟫_ℝ ≠ ⊤) : IsHilbertSchmidt C := by
  rw [IsHilbertSchmidt.iff_basis C b]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c⁻¹)) h) ?_
  unfold hsNormSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ hc]
  exact hle _

end General

/-! ### The closed-form Poisson operator -/

section Closed

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (F : ClosedForm V B H)

/-- **Variational mass bound**: `(t − s) ‖P(t) φ‖² ≤ ⟪(R(t) − R(s)) φ, φ⟫` for `s, t > 0`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.norm_P_sq_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (φ : B) :
    (t - s) * ‖F.P t φ‖ ^ 2 ≤ ⟪(F.R t - F.R s) φ, φ⟫_ℝ := by
  have h1 : ⟪F.R s φ, φ⟫_ℝ ≤ F.qt s (F.E t φ) (F.E t φ) := by
    rw [F.R_of_pos hs]
    exact CollarDtN.inner_dtn_le (F.toFormData s hs) φ (F.γ_E ht φ)
  have h2 := F.inner_R ht φ φ
  rw [F.qt_sub_qt t s] at h2
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, h2, F.P_eq ht,
    ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
  linarith

/-- **`P(t)` is Hilbert–Schmidt if the diagonal of `R(t) − R(s)` is summable** (`0 < s < t`). -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.isHilbertSchmidt_P_of_diag {s t : ℝ} (hs : 0 < s) (hst : s < t) {κ : Type*}
    (b : HilbertBasis κ ℝ B) (h : ∑' k, ENNReal.ofReal ⟪(F.R t - F.R s) (b k), b k⟫_ℝ ≠ ⊤) :
    IsHilbertSchmidt (F.P t) :=
  isHilbertSchmidt_of_diag (sub_pos.2 hst) (F.norm_P_sq_le hs (hs.trans hst)) b h

/-- `P(t) − P(s) = (s − t) G_{D,t} P(s)` (`G_{D,t}` the Dirichlet resolvent at `t`). -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.P_sub_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    F.P t - F.P s = (s - t) • ((F.toFormData t ht).dirichletResolvent.comp (F.P s)) := by
  ext φ
  set S := F.toFormData t ht
  have hu : F.E t φ - F.E s φ ∈ S.V₀ := F.γ_E_sub ht hs φ
  have hspec : S.dirichletResolvent ((s - t) • F.P s φ) = S.ι (F.E t φ - F.E s φ) := by
    refine S.dirichletResolvent_spec (u := ⟨_, hu⟩) _ fun v => ?_
    have hv : F.γ (v : V) = 0 := v.2
    change F.qt t (F.E t φ - F.E s φ) v = _
    rw [map_sub, ContinuousLinearMap.sub_apply, F.E_harmonic ht φ hv, F.qt_sub_qt t s,
      F.E_harmonic hs φ hv, F.P_eq hs, real_inner_smul_left]
    change (0 : ℝ) - (0 + (t - s) * ⟪F.ι (F.E s φ), F.ι v⟫_ℝ) =
      (s - t) * ⟪F.ι (F.E s φ), F.ι v⟫_ℝ
    ring
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ← map_smul, hspec, F.P_eq ht, F.P_eq hs]
  change F.ι (F.E t φ) - F.ι (F.E s φ) = F.ι (F.E t φ - F.E s φ)
  rw [map_sub]

/-- **`λ`-independence of the Hilbert–Schmidt property** of `P(λ)` (`λ > 0`). -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.isHilbertSchmidt_P_of_P {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P s)) : IsHilbertSchmidt (F.P t) := by
  have e : F.P t = F.P s + (s - t) • ((F.toFormData t ht).dirichletResolvent.comp (F.P s)) := by
    rw [← F.P_sub_eq hs ht]; abel
  rw [e]
  exact hP.add ((hP.comp_left _).smul _)

/-- `R(t) − R(s) = (t − s) P(s)* P(t)` is nuclear when `P` is Hilbert–Schmidt at `s` (hence at
every `λ > 0`). -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.isNuclear_R_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P s)) : IsNuclear (F.R t - F.R s) := by
  rw [F.dtn_sub ht hs]
  exact (hP.adjoint.isNuclear_comp (F.isHilbertSchmidt_P_of_P hs ht hP)).smul _

end Closed

/-! ### Kernel-closed pieces and splittings -/

section Ker

variable {V B : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- **Variational mass bound for a `KerClosedForm`**:
`(t − s) m(E(t) φ, E(t) φ) ≤ ⟪(R(t) − R(s)) φ, φ⟫` for `s, t > 0`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.KerForm.KerClosedForm.mass_E_le (G : KerClosedForm V B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (φ : B) : (t - s) * G.m (G.E t φ) (G.E t φ) ≤ ⟪(G.R t - G.R s) φ, φ⟫_ℝ := by
  have h1 := G.inner_R_le hs φ (G.γ_E ht φ)
  have h2 := G.inner_R ht φ φ
  rw [G.qt_apply] at h1 h2
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, h2]
  linarith

/-- The **mass sum** `Σ_k m(E(t) b_k, E(t) b_k)` of a piece in a Hilbert basis `b` of `B`
(the squared Hilbert–Schmidt norm of its Poisson operator). -/
def massSq (G : KerClosedForm V B) (t : ℝ) {κ : Type*} (b : HilbertBasis κ ℝ B) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (G.m (G.E t (b k)) (G.E t (b k)))

/-- A piece mass sum is bounded by `(t − s)⁻¹ ×` the diagonal sum of `R(t) − R(s)`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.KerForm.KerClosedForm.massSq_le_diag (G : KerClosedForm V B) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) {κ : Type*} (b : HilbertBasis κ ℝ B) :
    massSq G t b ≤
      ENNReal.ofReal (t - s)⁻¹ * ∑' k, ENNReal.ofReal ⟪(G.R t - G.R s) (b k), b k⟫_ℝ := by
  have hc : 0 < t - s := sub_pos.2 hst
  unfold massSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ hc]
  exact G.mass_E_le hs (hs.trans hst) _

theorem _root_.ArithCoh.Jorgenson.Gluing.KerForm.KerClosedForm.massSq_ne_top_of_diag (G : KerClosedForm V B) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) {κ : Type*} (b : HilbertBasis κ ℝ B)
    (h : ∑' k, ENNReal.ofReal ⟪(G.R t - G.R s) (b k), b k⟫_ℝ ≠ ⊤) : massSq G t b ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (G.massSq_le_diag hs hst b)

variable {H Vo Va : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]

theorem _root_.ArithCoh.Jorgenson.Gluing.KerForm.KerClosedForm.ofClosedForm_E (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) :
    (KerClosedForm.ofClosedForm F).E t = F.E t := by
  rw [KerClosedForm.E_of_pos _ ht, F.E_of_pos ht, KerClosedForm.ofClosedForm_toKerFormData F ht,
    KerFormData.ofFormData_ext]

/-- **`‖P(t) φ‖² = m_out(E_out φ) + m_ann(E_ann φ)`** for a splitting of the surface form. -/
theorem norm_P_sq_eq_split {F : ClosedForm V B H} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {t : ℝ} (ht : 0 < t) (φ : B) :
    ‖F.P t φ‖ ^ 2 = Fo.m (Fo.E t φ) (Fo.E t φ) + Fa.m (Fa.E t φ) (Fa.E t φ) := by
  have ho := (X.toKerSplitting ht).ext_out φ
  have ha := (X.toKerSplitting ht).ext_ann φ
  rw [← KerClosedForm.E_of_pos, ← KerClosedForm.E_of_pos, KerClosedForm.ofClosedForm_E F ht]
    at ho ha
  change X.ρo _ = _ at ho
  change X.ρa _ = _ at ha
  rw [F.P_eq ht, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq,
    ← KerClosedForm.ofClosedForm_m_apply, X.m_split, ho, ha]

/-- **`‖P(t)‖²_HS = mass sum of the outside piece + mass sum of the annulus piece`.** -/
theorem hsNormSq_P_eq_massSq_add {F : ClosedForm V B H} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {t : ℝ} (ht : 0 < t) {κ : Type*} (b : HilbertBasis κ ℝ B) :
    hsNormSq (F.P t) b = massSq Fo t b + massSq Fa t b := by
  unfold hsNormSq massSq
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  rw [norm_P_sq_eq_split X ht, ENNReal.ofReal_add (Fo.m_nonneg _) (Fa.m_nonneg _)]

/-- **Reduction of the HS property of `P(λ)` to the two pieces.** -/
theorem isHilbertSchmidt_P_iff_massSq {F : ClosedForm V B H} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {t : ℝ} (ht : 0 < t) {κ : Type*} (b : HilbertBasis κ ℝ B) :
    IsHilbertSchmidt (F.P t) ↔ massSq Fo t b ≠ ⊤ ∧ massSq Fa t b ≠ ⊤ := by
  rw [IsHilbertSchmidt.iff_basis _ b, hsNormSq_P_eq_massSq_add X ht b, ENNReal.add_ne_top]

end Ker

end ArithCoh.Jorgenson.Gluing.HilbertSchmidt
