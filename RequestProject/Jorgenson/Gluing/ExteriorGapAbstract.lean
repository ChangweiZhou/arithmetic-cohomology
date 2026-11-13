module

public import RequestProject.Jorgenson.Gluing.DirichletConcreteIso

/-!
# The uniform gap through a cut: the abstract layer (T6, (i), R2)

A closed form split along a cut, `KerClosedSplitting F Fo Fa` (`q = q° ∘ ρo + qᵃ ∘ ρa`,
`m = m° ∘ ρo + mᵃ ∘ ρa`, common trace `φ = γ u`), into an exterior piece `Fo` and a cap piece `Fa`.
The IMS-against-a-fixed-reference route is circular (ROADMAP, "Uniform gap: status"); here the gap
is produced **through the trace coupling at the cut** instead.

**Gap from the cut** (`KerClosedSplitting.gap_of_cut`). Let `D : B → ℝ` be any function on the
trace space (in the application: the Dirichlet-to-Neumann energy of the *semi-infinite* NS cylinder,
a fixed object). Suppose

* (Ext) `c₀ (m°(v) + ‖γ v‖²) ≤ q°(v) + D(γ v)` for every exterior element `v` — coercivity of the
  exterior form **plus the boundary energy `D`**;
* (CapD) `D(γ w) ≤ qᵃ(w)` for every cap element `w` — the cap DtN dominates `D`;
* (CapM) `mᵃ(w) ≤ C (qᵃ(w) + ‖γ w‖²)` for every cap element `w`;
* `q° ≥ 0`, `qᵃ ≥ 0`.

Then `min c₀ 1 / (2 (1 + C)) · m(u) ≤ q(u)` for every `u`. Every constant is explicit, so the gap
is uniform over any family with uniform `c₀`, `C` and one `D`.

**The cap mass bound from a zero-trace gap** (`KerClosedForm.capMass_of_gap`): (CapM) holds with
`C = (4/δ + 2)(1 + K)` as soon as `qᵃ ≥ 0`, `δ mᵃ ≤ qᵃ` on `ker γ` (the committed cap Poincaré
inequality, `δ = 1/64`) and every trace `φ` has *some* extension `S φ` with
`qᵃ(Sφ) + mᵃ(Sφ) ≤ K ‖φ‖²` (a uniform extension).

**Transplant through an exterior isometry** (`KerClosedSplitting.transplant`): for two split forms
and a `KerIso` of their exterior pieces, every `u` of the first with `ρa u = 0` has a partner `v` of
the second with the same `q` and `m` (glue the image of `ρo u` with the zero cap). Hence a gap of the
second form is a gap of the first on `{ρa = 0}` (`gap_of_transplant`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.DirichletConcrete

variable {V Vo Va B : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-! ### Elementary inequalities for nonnegative symmetric forms -/

/-- `Q(a − b) ≤ 2 Q(a) + 2 Q(b)` for a symmetric bilinear form that is `≥ 0` on the diagonal. -/
theorem diag_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, Q u v = Q v u) (hn : ∀ u, 0 ≤ Q u u) (a b : E) :
    Q (a - b) (a - b) ≤ 2 * Q a a + 2 * Q b b := by
  have h := hn (a + b)
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply] at h ⊢
  rw [hs b a] at h ⊢
  linarith

/-- `Q(a + b) ≤ 2 Q(a) + 2 Q(b)` for a symmetric bilinear form that is `≥ 0` on the diagonal. -/
theorem diag_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, Q u v = Q v u) (hn : ∀ u, 0 ≤ Q u u) (a b : E) :
    Q (a + b) (a + b) ≤ 2 * Q a a + 2 * Q b b := by
  have h := diag_sub_le Q hs hn a (-b)
  simpa using h

/-! ### The cap mass bound -/

/-- **(CapM) from the zero-trace gap and a bounded extension.** -/
theorem KerClosedForm.capMass_of_gap (Fa : KerClosedForm Va B) {δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) (hqa : ∀ w, 0 ≤ Fa.q w w)
    (hgap : ∀ w, Fa.γ w = 0 → δ * Fa.m w w ≤ Fa.q w w)
    (S : B → Va) (hSγ : ∀ φ, Fa.γ (S φ) = φ)
    (hSK : ∀ φ, Fa.q (S φ) (S φ) + Fa.m (S φ) (S φ) ≤ K * ‖φ‖ ^ 2) (w : Va) :
    Fa.m w w ≤ (4 / δ + 2) * (1 + K) * (Fa.q w w + ‖Fa.γ w‖ ^ 2) := by
  set φ := Fa.γ w
  set s := S φ
  have hz : Fa.γ (w - s) = 0 := by rw [map_sub, hSγ, sub_self]
  have hq1 := diag_sub_le Fa.q Fa.q_symm hqa w s
  have hm1 := diag_add_le Fa.m Fa.m_symm Fa.m_nonneg (w - s) s
  simp only [sub_add_cancel] at hm1
  have hg := hgap _ hz
  have hS := hSK φ
  have hqs := hqa s
  have hms := Fa.m_nonneg s
  have hqw := hqa w
  have hφ : 0 ≤ ‖φ‖ ^ 2 := sq_nonneg _
  -- `2 m(w − s) ≤ (4/δ) (q(w) + q(s))`
  have hδi : 0 < 4 / δ := by positivity
  have hmws : 2 * Fa.m (w - s) (w - s) ≤ (4 / δ) * (Fa.q w w + Fa.q s s) := by
    have e : (4 / δ) * (Fa.q w w + Fa.q s s) = (2 * (2 * Fa.q w w + 2 * Fa.q s s)) / δ := by
      field_simp; ring
    rw [e, le_div_iff₀ hδ]; linarith
  have hqsK : Fa.q s s ≤ K * ‖φ‖ ^ 2 := by linarith
  have hmsK : Fa.m s s ≤ K * ‖φ‖ ^ 2 := by linarith
  have key : Fa.m w w ≤ (4 / δ) * (Fa.q w w + K * ‖φ‖ ^ 2) + 2 * (K * ‖φ‖ ^ 2) := by
    have : (4 / δ) * (Fa.q w w + Fa.q s s) ≤ (4 / δ) * (Fa.q w w + K * ‖φ‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hδi.le; linarith
    linarith
  have hKq : (4 / δ) * Fa.q w w ≤ (4 / δ + 2) * (1 + K) * Fa.q w w := by
    apply mul_le_mul_of_nonneg_right _ hqw; nlinarith
  have hKφ : ((4 / δ) * K + 2 * K) * ‖φ‖ ^ 2 ≤ (4 / δ + 2) * (1 + K) * ‖φ‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hφ; nlinarith
  nlinarith

/-! ### The gap through the cut -/

namespace KerClosedSplitting

variable {F : KerClosedForm V B} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}

/-- The explicit gap constant `min c₀ 1 / (2 (1 + C))`. -/
def cutGap (c₀ C : ℝ) : ℝ := min c₀ 1 / (2 * (1 + C))

theorem cutGap_pos {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 0 ≤ C) : 0 < cutGap c₀ C := by
  unfold cutGap
  have := lt_min hc₀ one_pos
  positivity

/-- **The gap through the cut.** -/
theorem gap_of_cut (X : KerClosedSplitting F Fo Fa) (D : B → ℝ) {c₀ C : ℝ} (hc₀ : 0 < c₀)
    (hC : 0 ≤ C) (hqo : ∀ v, 0 ≤ Fo.q v v) (hqa : ∀ w, 0 ≤ Fa.q w w)
    (hext : ∀ v, c₀ * (Fo.m v v + ‖Fo.γ v‖ ^ 2) ≤ Fo.q v v + D (Fo.γ v))
    (hD : ∀ w, D (Fa.γ w) ≤ Fa.q w w)
    (hmass : ∀ w, Fa.m w w ≤ C * (Fa.q w w + ‖Fa.γ w‖ ^ 2)) (u : V) :
    cutGap c₀ C * F.m u u ≤ F.q u u := by
  have hq := X.q_split u u
  have hm := X.m_split u u
  have hγo := X.γo u
  have hγa := X.γa u
  set qo := Fo.q (X.ρo u) (X.ρo u)
  set qa := Fa.q (X.ρa u) (X.ρa u)
  set mo := Fo.m (X.ρo u) (X.ρo u)
  set ma := Fa.m (X.ρa u) (X.ρa u)
  set p := ‖F.γ u‖ ^ 2
  have e1 := hext (X.ρo u)
  have e2 := hD (X.ρa u)
  have e3 := hmass (X.ρa u)
  rw [hγo] at e1
  rw [hγa] at e2 e3
  have hqo' := hqo (X.ρo u)
  have hqa' := hqa (X.ρa u)
  have hmo := Fo.m_nonneg (X.ρo u)
  have hp : 0 ≤ p := sq_nonneg _
  set μ := min c₀ 1
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hμc : μ ≤ c₀ := min_le_left _ _
  have hμ0 : 0 < μ := lt_min hc₀ one_pos
  -- `μ (mo + p + qa) ≤ 2 q`
  have h2q : μ * (mo + p + qa) ≤ 2 * F.q u u := by
    have a1 : μ * (mo + p) ≤ c₀ * (mo + p) := mul_le_mul_of_nonneg_right hμc (by positivity)
    have a2 : μ * qa ≤ qa := by nlinarith
    rw [hq]; nlinarith
  -- `m ≤ (1 + C)(mo + p + qa)`
  have hmle : F.m u u ≤ (1 + C) * (mo + p + qa) := by
    rw [hm]; nlinarith
  unfold cutGap
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hC1 : 0 < 1 + C := by linarith
  calc μ * F.m u u ≤ μ * ((1 + C) * (mo + p + qa)) := mul_le_mul_of_nonneg_left hmle hμ0.le
    _ = (1 + C) * (μ * (mo + p + qa)) := by ring
    _ ≤ (1 + C) * (2 * F.q u u) := mul_le_mul_of_nonneg_left h2q hC1.le
    _ = F.q u u * (2 * (1 + C)) := by ring

/-- **The gap through the cut, with (CapM) from the zero-trace gap and a bounded extension.** -/
theorem gap_of_cut_ext (X : KerClosedSplitting F Fo Fa) (D : B → ℝ) {c₀ δ K : ℝ} (hc₀ : 0 < c₀)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hqo : ∀ v, 0 ≤ Fo.q v v) (hqa : ∀ w, 0 ≤ Fa.q w w)
    (hext : ∀ v, c₀ * (Fo.m v v + ‖Fo.γ v‖ ^ 2) ≤ Fo.q v v + D (Fo.γ v))
    (hD : ∀ w, D (Fa.γ w) ≤ Fa.q w w)
    (hgap : ∀ w, Fa.γ w = 0 → δ * Fa.m w w ≤ Fa.q w w)
    (S : B → Va) (hSγ : ∀ φ, Fa.γ (S φ) = φ)
    (hSK : ∀ φ, Fa.q (S φ) (S φ) + Fa.m (S φ) (S φ) ≤ K * ‖φ‖ ^ 2) (u : V) :
    cutGap c₀ ((4 / δ + 2) * (1 + K)) * F.m u u ≤ F.q u u :=
  gap_of_cut X D hc₀ (by positivity) hqo hqa hext hD
    (KerClosedForm.capMass_of_gap Fa hδ hK hqa hgap S hSγ hSK) u

/-! ### Transplant through an exterior isometry -/

variable {V' Vo' Va' B' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup Vo'] [InnerProductSpace ℝ Vo'] [CompleteSpace Vo']
  [NormedAddCommGroup Va'] [InnerProductSpace ℝ Va'] [CompleteSpace Va']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
  {F' : KerClosedForm V' B'} {Fo' : KerClosedForm Vo' B'} {Fa' : KerClosedForm Va' B'}

/-- **Transplant**: an element with zero cap part has a partner with equal `q` and `m`. -/
theorem transplant (X : KerClosedSplitting F Fo Fa) (X' : KerClosedSplitting F' Fo' Fa')
    (I : KerIso Fo Fo') {u : V} (hu : X.ρa u = 0) :
    ∃ v : V', F'.q v v = F.q u u ∧ F'.m v v = F.m u u := by
  have hγ : F.γ u = 0 := by rw [← X.γa u, hu, map_zero]
  have hγo : Fo.γ (X.ρo u) = 0 := by rw [X.γo]; exact hγ
  obtain ⟨v, hv1, hv2⟩ := X'.glue_out (I.T (X.ρo u)) (I.γ_T _ hγo)
  refine ⟨v, ?_, ?_⟩
  · rw [X'.q_split, X.q_split, hv1, hv2, hu, I.q_T _ _ hγo hγo]; simp
  · rw [X'.m_split, X.m_split, hv1, hv2, hu, I.m_T _ _ hγo hγo]; simp

/-- **A gap transplants**: a gap of the second form holds on `{ρa = 0}` of the first. -/
theorem gap_of_transplant (X : KerClosedSplitting F Fo Fa) (X' : KerClosedSplitting F' Fo' Fa')
    (I : KerIso Fo Fo') {δ : ℝ} (hgap : ∀ v, δ * F'.m v v ≤ F'.q v v) {u : V}
    (hu : X.ρa u = 0) : δ * F.m u u ≤ F.q u u := by
  obtain ⟨v, hq, hm⟩ := transplant X X' I hu
  rw [← hq, ← hm]; exact hgap v

end KerClosedSplitting

end ArithCoh.Jorgenson.Gluing.ExteriorGap
