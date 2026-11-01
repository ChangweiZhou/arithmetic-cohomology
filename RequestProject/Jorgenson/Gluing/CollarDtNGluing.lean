module

public import RequestProject.Jorgenson.Gluing.KreinForm

/-!
# Additivity of the Dirichlet-to-Neumann operator under gluing (gluing route, B4b/B6 interface)

Abstract functional analysis on top of `Gluing/KreinForm.lean`. A form `a` on `V` with
trace `γ : V → B` is **split along the cut** into an *outside* piece `(V_out, a_out, γ_out)` and
an *annulus* piece `(V_ann, a_ann, γ_ann)` (`FormSplitting`) when

* restriction maps `ρ_out : V → V_out`, `ρ_ann : V → V_ann` are compatible with the traces
  (`γ_out ∘ ρ_out = γ = γ_ann ∘ ρ_ann`);
* `a(u, v) = a_out(ρ_out u, ρ_out v) + a_ann(ρ_ann u, ρ_ann v)`;
* a piece with zero trace can be extended by zero across the cut (`glue_out`, `glue_ann`).

Then (`FormSplitting.ext_ann`, `ext_out`) the harmonic extension restricts on each piece to that
piece's harmonic extension, and (`FormSplitting.dtn_eq`)

  `R = N_out + N_ann`,   `N_out = dtn(V_out)`, `N_ann = dtn(V_ann)`.

The same at the level of the λ-family of closed forms (`ClosedSplitting.R_eq`):
`R(λ) = N_out(λ) + N_ann(λ)` for every `λ > 0`.

**Identification criterion** (`dtn_eq_of_dirichlet_principle`). The DtN operator is
characterized by the Dirichlet principle (`inner_dtn_le`:
`⟪R φ, φ⟫ = a(Eφ, Eφ) ≤ a(w, w)` whenever `γ w = φ`): a symmetric bounded `N` with
`⟪N φ, φ⟫ ≤ a(w, w)` for all `w` with `γ w = φ`, attained by some `w_φ`, *is* `R`.
This is the interface through which the explicit per-mode annulus blocks
(`CollarDtNMode`, `NSCylinderDtN.annulusDtN`) identify `N_ann`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open Krein

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### The Dirichlet principle and the identification criterion -/

section DirichletPrinciple

variable (S : FormData V B H)

/-- `a(E φ + w₀, E φ + w₀) = a(E φ, E φ) + a(w₀, w₀)` for `w₀ ∈ V₀`. -/
theorem a_ext_add (φ : B) {w : V} (hw : S.γ w = 0) :
    S.a (S.ext φ + w) (S.ext φ + w) = S.a (S.ext φ) (S.ext φ) + S.a w w := by
  simp only [map_add, ContinuousLinearMap.add_apply, S.ext_harmonic φ hw, S.ext_harmonic' φ hw]
  ring

/-- **Dirichlet principle**: `⟪R φ, φ⟫ = a(E φ, E φ) ≤ a(w, w)` for every `w` with `γ w = φ`. -/
theorem inner_dtn_le (φ : B) {w : V} (hw : S.γ w = φ) : ⟪S.dtn φ, φ⟫_ℝ ≤ S.a w w := by
  rw [S.inner_dtn]
  have h0 : S.γ (w - S.ext φ) = 0 := by rw [map_sub, hw, S.γ_ext, sub_self]
  have := a_ext_add S φ h0
  rw [add_sub_cancel] at this
  rw [this]
  have hc := S.coercive_bound
  obtain ⟨C, hC, hb⟩ := hc
  have := hb (w - S.ext φ)
  nlinarith [sq_nonneg ‖w - S.ext φ‖]

/-- Two symmetric operators with the same quadratic form agree. -/
theorem eq_of_inner_self_eq {N M : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hM : ∀ φ ψ, ⟪M φ, ψ⟫_ℝ = ⟪M ψ, φ⟫_ℝ) (h : ∀ φ, ⟪N φ, φ⟫_ℝ = ⟪M φ, φ⟫_ℝ) : N = M := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  have e1 := h (φ + ψ)
  simp only [map_add, inner_add_left, inner_add_right] at e1
  rw [h φ, h ψ, hN ψ φ, hM ψ φ] at e1
  linarith

theorem dtn_symm (φ ψ : B) : ⟪S.dtn φ, ψ⟫_ℝ = ⟪S.dtn ψ, φ⟫_ℝ := by
  rw [S.inner_dtn, S.inner_dtn, S.symm]

/-- **Identification criterion.** A symmetric `N` whose quadratic form is a lower bound for the
energy of every `w` with trace `φ`, attained for each `φ`, is the DtN operator. -/
theorem dtn_eq_of_dirichlet_principle {N : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ φ (w : V), S.γ w = φ → ⟪N φ, φ⟫_ℝ ≤ S.a w w)
    (hatt : ∀ φ, ∃ w : V, S.γ w = φ ∧ S.a w w = ⟪N φ, φ⟫_ℝ) : S.dtn = N := by
  refine eq_of_inner_self_eq (dtn_symm S) hN fun φ => le_antisymm ?_ ?_
  · obtain ⟨w, hw, he⟩ := hatt φ
    rw [← he]; exact inner_dtn_le S φ hw
  · rw [S.inner_dtn]; exact hle φ _ (S.γ_ext φ)

end DirichletPrinciple

/-! ### Splitting a form along the cut -/

variable {Vo Va Ho Ha : Type*}
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup Ha] [InnerProductSpace ℝ Ha] [CompleteSpace Ha]

/-- A splitting of the Krein data `S` along the cut into an outside piece `So` and an annulus
piece `Sa`, both with trace into the same boundary space `B`. -/
structure FormSplitting (S : FormData V B H) (So : FormData Vo B Ho) (Sa : FormData Va B Ha) where
  /-- Restriction to the outside. -/
  ρo : V →L[ℝ] Vo
  /-- Restriction to the annulus. -/
  ρa : V →L[ℝ] Va
  γo : ∀ u, So.γ (ρo u) = S.γ u
  γa : ∀ u, Sa.γ (ρa u) = S.γ u
  a_split : ∀ u v, S.a u v = So.a (ρo u) (ρo v) + Sa.a (ρa u) (ρa v)
  /-- An outside element with zero trace extends by zero across the cut. -/
  glue_out : ∀ w : Vo, So.γ w = 0 → ∃ u : V, ρo u = w ∧ ρa u = 0
  /-- An annulus element with zero trace extends by zero across the cut. -/
  glue_ann : ∀ w : Va, Sa.γ w = 0 → ∃ u : V, ρo u = 0 ∧ ρa u = w

namespace FormSplitting

variable {S : FormData V B H} {So : FormData Vo B Ho} {Sa : FormData Va B Ha}
  (X : FormSplitting S So Sa)

/-- **The harmonic extension restricted to the annulus is the annulus harmonic extension.** -/
theorem ext_ann (φ : B) : X.ρa (S.ext φ) = Sa.ext φ := by
  have hγ : Sa.γ (X.ρa (S.ext φ)) = φ := by rw [X.γa, S.γ_ext]
  have h := Sa.eq_ext_of_harmonic (u := X.ρa (S.ext φ)) fun w hw => by
    obtain ⟨u, hu0, huw⟩ := X.glue_ann w hw
    have hu : S.γ u = 0 := by rw [← X.γa, huw]; exact hw
    have := S.ext_harmonic φ hu
    rw [X.a_split, hu0, huw, map_zero, zero_add] at this
    exact this
  rw [h, hγ]

/-- **The harmonic extension restricted to the outside is the outside harmonic extension.** -/
theorem ext_out (φ : B) : X.ρo (S.ext φ) = So.ext φ := by
  have hγ : So.γ (X.ρo (S.ext φ)) = φ := by rw [X.γo, S.γ_ext]
  have h := So.eq_ext_of_harmonic (u := X.ρo (S.ext φ)) fun w hw => by
    obtain ⟨u, huw, hu0⟩ := X.glue_out w hw
    have hu : S.γ u = 0 := by rw [← X.γo, huw]; exact hw
    have := S.ext_harmonic φ hu
    rw [X.a_split, hu0, huw, map_zero, add_zero] at this
    exact this
  rw [h, hγ]

include X in
/-- **Additivity of the DtN operator**: `R = N_out + N_ann`. -/
theorem dtn_eq : S.dtn = So.dtn + Sa.dtn := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [ContinuousLinearMap.add_apply, inner_add_left, S.inner_dtn, So.inner_dtn, Sa.inner_dtn,
    X.a_split, X.ext_out, X.ext_out, X.ext_ann, X.ext_ann]

end FormSplitting

/-! ### The λ-family -/

/-- A splitting of a closed form (and of the ambient inner product) along the cut. -/
structure ClosedSplitting (F : ClosedForm V B H) (Fo : ClosedForm Vo B Ho) (Fa : ClosedForm Va B Ha)
    where
  ρo : V →L[ℝ] Vo
  ρa : V →L[ℝ] Va
  γo : ∀ u, Fo.γ (ρo u) = F.γ u
  γa : ∀ u, Fa.γ (ρa u) = F.γ u
  q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v)
  ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = ⟪Fo.ι (ρo u), Fo.ι (ρo v)⟫_ℝ + ⟪Fa.ι (ρa u), Fa.ι (ρa v)⟫_ℝ
  glue_out : ∀ w : Vo, Fo.γ w = 0 → ∃ u : V, ρo u = w ∧ ρa u = 0
  glue_ann : ∀ w : Va, Fa.γ w = 0 → ∃ u : V, ρo u = 0 ∧ ρa u = w

namespace ClosedSplitting

variable {F : ClosedForm V B H} {Fo : ClosedForm Vo B Ho} {Fa : ClosedForm Va B Ha}
  (X : ClosedSplitting F Fo Fa)

/-- The splitting at a fixed `λ > 0`. -/
def toFormSplitting {t : ℝ} (ht : 0 < t) :
    FormSplitting (F.toFormData t ht) (Fo.toFormData t ht) (Fa.toFormData t ht) where
  ρo := X.ρo
  ρa := X.ρa
  γo := X.γo
  γa := X.γa
  a_split u v := by
    change F.qt t u v = Fo.qt t (X.ρo u) (X.ρo v) + Fa.qt t (X.ρa u) (X.ρa v)
    rw [F.qt_apply, Fo.qt_apply, Fa.qt_apply, X.q_split, X.ι_split]; ring
  glue_out := X.glue_out
  glue_ann := X.glue_ann

/-- `E(λ)` restricted to the annulus is the annulus extension `E_ann(λ)`. -/
theorem E_ann {t : ℝ} (ht : 0 < t) (φ : B) : X.ρa (F.E t φ) = Fa.E t φ := by
  rw [F.E_of_pos ht, Fa.E_of_pos ht]; exact (X.toFormSplitting ht).ext_ann φ

/-- `E(λ)` restricted to the outside is `E_out(λ)`. -/
theorem E_out {t : ℝ} (ht : 0 < t) (φ : B) : X.ρo (F.E t φ) = Fo.E t φ := by
  rw [F.E_of_pos ht, Fo.E_of_pos ht]; exact (X.toFormSplitting ht).ext_out φ

include X in
/-- **`R(λ) = N_out(λ) + N_ann(λ)`** for every `λ > 0`. -/
theorem R_eq {t : ℝ} (ht : 0 < t) : F.R t = Fo.R t + Fa.R t := by
  rw [F.R_of_pos ht, Fo.R_of_pos ht, Fa.R_of_pos ht]; exact (X.toFormSplitting ht).dtn_eq

include X in
/-- `R(λ) = N_out(λ) + N_ann(λ)` for all `λ` (both sides vanish for `λ ≤ 0` by convention). -/
theorem R_eq' (t : ℝ) : F.R t = Fo.R t + Fa.R t := by
  by_cases ht : 0 < t
  · exact X.R_eq ht
  · simp [ClosedForm.R, ht]

end ClosedSplitting

end ArithCoh.Jorgenson.Gluing.CollarDtN
