module

public import RequestProject.Jorgenson.ForwardSphereSpinL2
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Spectral zeta functions and zeta-regularized determinants of operators

Generic infrastructure for making Jorgenson's a(0) computation unconditional.

* `opZeta E s = ∑_{λ > 0, E λ ≠ 0} dim(E λ) λ^{-s}` is the spectral zeta function of an operator
  whose eigenspaces are `E λ`. It is defined from the eigenspaces themselves (not from a table
  of eigenvalues and multiplicities).
* `opZeta_eq_tsum_enum`: if the positive spectrum is enumerated injectively by `μ : ℕ → ℝ`,
  then `opZeta E s = ∑_n dim(E (μ n)) (μ n)^{-s}`.
* `contDomain` is the half-plane `Re s > -1/2` slit along `[1, ∞)`. It is open, star-shaped about
  `0` (so connected), and contains `0` and points with `Re s > 1`.
* `IsZetaContinuation ζ Z`: `Z` is holomorphic on `contDomain` and equals `ζ` on `Re s > 1`.
  Such a continuation is unique on `contDomain` (`IsZetaContinuation.eqOn`), so
  `zetaLogDet ζ = -Re Z'(0) = log det_ζ` is well defined from `ζ` alone
  (`zetaLogDet_eq`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set

namespace ArithCoh.Jorgenson.ForwardSphere.A0Unconditional

/-! ### Spectral zeta of an eigenspace family -/

section OpZeta

variable {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The positive spectrum of an operator with eigenspaces `E λ`. -/
def posSpec (E : ℝ → Submodule 𝕜 V) : Set ℝ := {l | 0 < l ∧ E l ≠ ⊥}

/-- **Spectral zeta function of an operator** with eigenspaces `E λ`:
`ζ(s) = ∑_{λ ∈ spec, λ > 0} dim(E λ) λ^{-s}`. -/
def opZeta (E : ℝ → Submodule 𝕜 V) (s : ℂ) : ℂ :=
  ∑' l : posSpec E, (Module.finrank 𝕜 (E l) : ℂ) * (((l : ℝ) : ℂ) ^ (-s))

/-- Enumerating the positive spectrum by an injective sequence turns the spectral zeta into
a Dirichlet series over the enumeration, with multiplicities. -/
theorem opZeta_eq_tsum_enum (E : ℝ → Submodule 𝕜 V) (μ : ℕ → ℝ)
    (hinj : Function.Injective μ) (hpos : ∀ n, 0 < μ n) (hne : ∀ n, E (μ n) ≠ ⊥)
    (hzero : ∀ l, 0 < l → (∀ n, l ≠ μ n) → E l = ⊥) (s : ℂ) :
    opZeta E s = ∑' n : ℕ, (Module.finrank 𝕜 (E (μ n)) : ℂ) * (((μ n : ℝ) : ℂ) ^ (-s)) := by
  let f : ℕ → posSpec E := fun n => ⟨μ n, hpos n, hne n⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun m n h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨l, hl, hEl⟩
    by_contra hcon
    push_neg at hcon
    exact hEl (hzero l hl fun n hn => hcon n (Subtype.ext (by simp [f, hn])))
  rw [opZeta, ← (Equiv.ofBijective f hbij).tsum_eq]
  rfl

end OpZeta

/-- `x^{-s} = exp(-s log x)` for `x > 0`. -/
theorem ofReal_cpow_neg (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ((x : ℂ) ^ (-s)) = Complex.exp (-s * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le, mul_comm]

/-! ### The continuation domain -/

/-- The half-plane `Re s > -1/2` slit along `[1, ∞)`. -/
def contDomain : Set ℂ := {s | -1 / 2 < s.re ∧ ¬ (s.im = 0 ∧ 1 ≤ s.re)}

theorem isOpen_contDomain : IsOpen contDomain := by
  have h1 : IsOpen {s : ℂ | -1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsClosed {s : ℂ | s.im = 0 ∧ 1 ≤ s.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  exact h1.inter h2.isOpen_compl

theorem zero_mem_contDomain : (0 : ℂ) ∈ contDomain := by
  refine ⟨by simp; norm_num, ?_⟩
  simp

theorem starConvex_contDomain : StarConvex ℝ (0 : ℂ) contDomain := by
  intro x hx a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  have hre : (a • (0 : ℂ) + b • x).re = b * x.re := by simp
  have him : (a • (0 : ℂ) + b • x).im = b * x.im := by simp
  refine ⟨?_, ?_⟩
  · rw [hre]
    have hb1 : b ≤ 1 := by linarith
    rcases le_or_gt 0 x.re with h | h
    · have : 0 ≤ b * x.re := mul_nonneg hb h
      linarith
    · nlinarith
  · rintro ⟨h1, h2⟩
    rw [him] at h1
    rw [hre] at h2
    have hb0 : b ≠ 0 := by rintro rfl; simp at h2; linarith
    have him0 : x.im = 0 := (mul_eq_zero.mp h1).resolve_left hb0
    have hb1 : b ≤ 1 := by linarith
    have hxpos : 0 < x.re := by
      by_contra hneg; push_neg at hneg; nlinarith
    have : 1 ≤ x.re := by nlinarith
    exact hx2 ⟨him0, this⟩

theorem isPreconnected_contDomain : IsPreconnected contDomain :=
  (starConvex_contDomain.isPathConnected zero_mem_contDomain).isConnected.isPreconnected

theorem contDomain_mem_nhds_zero : contDomain ∈ 𝓝 (0 : ℂ) :=
  isOpen_contDomain.mem_nhds zero_mem_contDomain

/-- The base point `2 + i` lies in `contDomain` and in `Re s > 1`. -/
theorem basePt_mem : (2 + Complex.I : ℂ) ∈ contDomain := by
  refine ⟨by simp; norm_num, ?_⟩
  simp

theorem contDomain_subset_sphere :
    contDomain ⊆ {s : ℂ | -1 / 2 < s.re ∧ s ≠ 1} := by
  rintro s ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rintro rfl
  exact h2 ⟨by simp, by simp⟩

theorem contDomain_subset_ne_one : contDomain ⊆ {s : ℂ | s ≠ 1} :=
  fun _ hs => (contDomain_subset_sphere hs).2

/-! ### Continuations and zeta-regularized determinants -/

/-- `Z` is an analytic continuation of `ζ` (from `Re s > 1`) to `contDomain`. -/
def IsZetaContinuation (ζ Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z contDomain ∧ ∀ s : ℂ, 1 < s.re → Z s = ζ s

/-- **Uniqueness of the continuation** (identity theorem on the connected `contDomain`). -/
theorem IsZetaContinuation.eqOn {ζ Z₁ Z₂ : ℂ → ℂ} (h₁ : IsZetaContinuation ζ Z₁)
    (h₂ : IsZetaContinuation ζ Z₂) : EqOn Z₁ Z₂ contDomain := by
  have ha₁ := h₁.1.analyticOnNhd isOpen_contDomain
  have ha₂ := h₂.1.analyticOnNhd isOpen_contDomain
  refine ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ isPreconnected_contDomain basePt_mem ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 + Complex.I : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  filter_upwards [hopen.mem_nhds hmem] with s hs
  rw [h₁.2 s hs, h₂.2 s hs]

theorem IsZetaContinuation.deriv_zero_eq {ζ Z₁ Z₂ : ℂ → ℂ} (h₁ : IsZetaContinuation ζ Z₁)
    (h₂ : IsZetaContinuation ζ Z₂) : deriv Z₁ 0 = deriv Z₂ 0 := by
  have : Z₁ =ᶠ[𝓝 0] Z₂ :=
    Filter.mem_of_superset contDomain_mem_nhds_zero fun s hs => h₁.eqOn h₂ hs
  exact this.deriv_eq

theorem IsZetaContinuation.value_zero_eq {ζ Z₁ Z₂ : ℂ → ℂ} (h₁ : IsZetaContinuation ζ Z₁)
    (h₂ : IsZetaContinuation ζ Z₂) : Z₁ 0 = Z₂ 0 :=
  h₁.eqOn h₂ zero_mem_contDomain

/-- If two zeta functions agree on `Re s > 1`, they have the same continuations. -/
theorem IsZetaContinuation.congr {ζ ζ' Z : ℂ → ℂ} (h : IsZetaContinuation ζ Z)
    (hζ : ∀ s : ℂ, 1 < s.re → ζ s = ζ' s) : IsZetaContinuation ζ' Z :=
  ⟨h.1, fun s hs => (h.2 s hs).trans (hζ s hs)⟩

open Classical in
/-- **Zeta-regularized log-determinant** `log det_ζ = -Re ζ'(0)`, computed from the (unique)
continuation of the spectral zeta function `ζ` to `contDomain` (and `0` if none exists). -/
def zetaLogDet (ζ : ℂ → ℂ) : ℝ :=
  if h : ∃ Z, IsZetaContinuation ζ Z then
    Real.log ‖Complex.exp (-deriv h.choose 0)‖
  else 0

open Classical in
/-- The continued value `ζ(0)` (and `0` if no continuation exists). -/
def zetaAtZero (ζ : ℂ → ℂ) : ℂ :=
  if h : ∃ Z, IsZetaContinuation ζ Z then h.choose 0 else 0

theorem zetaLogDet_eq {ζ Z : ℂ → ℂ} (hZ : IsZetaContinuation ζ Z) :
    zetaLogDet ζ = Real.log ‖Complex.exp (-deriv Z 0)‖ := by
  have h : ∃ Z, IsZetaContinuation ζ Z := ⟨Z, hZ⟩
  rw [zetaLogDet, dif_pos h, h.choose_spec.deriv_zero_eq hZ]

theorem zetaAtZero_eq {ζ Z : ℂ → ℂ} (hZ : IsZetaContinuation ζ Z) : zetaAtZero ζ = Z 0 := by
  have h : ∃ Z, IsZetaContinuation ζ Z := ⟨Z, hZ⟩
  rw [zetaAtZero, dif_pos h, h.choose_spec.value_zero_eq hZ]

end ArithCoh.Jorgenson.ForwardSphere.A0Unconditional
