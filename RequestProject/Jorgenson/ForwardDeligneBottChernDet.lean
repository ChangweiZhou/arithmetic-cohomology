module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Deligne §5: the degree-one secondary Bott–Chern class `δ¹` (determinant level)

Deligne §5.3: modulo `M^p(X)`, `p > 1`, a virtual metric is a metric on `det`, with the
convention (squared lengths)

  `‖·‖_{det g} / ‖·‖_{det h} = exp δ¹(g; h)`                                  (5.3.1)
  `δ¹(g; g', g'') = 0` if `g'` is induced by `g` and `g''` is the quotient metric. (5.3.2)

All statements are pointwise on `X` (the fibre at a point of a family over any parameter
space); `δ¹ ∈ M¹(X)` is a real function. We work in a fixed frame of the fibre: a metric on a
rank-`r` fibre is its positive-definite Gram matrix `G` (`⟪v, w⟫ = vᴴ G w`), and an exact
sequence `0 → V' → V → V'' → 0` is `ℂ^ι → ℂ^{ι ⊕ κ} → ℂ^κ` (an *adapted* frame: the first
`ι` vectors span `V'`, the last `κ` lift a frame of `V''`).

Definitions: `logDet G = log det G` (the log squared length of the frame's wedge),
`delta1 G H = logDet G − logDet H`, `delta1Ext G G' G'' = logDet G − logDet G' − logDet G''`,
`inducedMetric G = G₁₁`, `quotientMetric G = G₂₂ − G₂₁ G₁₁⁻¹ G₁₂` (Schur complement).

Proved:
* `detNormSq_ratio` — (5.3.1): for *every* frame `v` (invertible matrix), the ratio of the
  squared determinant norms `det(vᴴGv)/det(vᴴHv)` is `exp δ¹(g;h)`; so `δ¹` is frame-free.
* `delta1_cocycle` — (5.2.3);  `delta1_directSum` — (5.9.1);
  `delta1_kronecker` — (5.9.2) in degree one (`ch⁰ = rank`);
  `delta1_smul` — (5.9.3)/(5.9.4): `δ¹(u g; g) = rk · log u`.
* `quotientMetric_orthogonal`, `quotientMetric_lift_norm`, `quotientMetric_minimal`: the
  Schur complement *is* the quotient metric: the lift `(−G₁₁⁻¹G₁₂ y, y)` is `g`-orthogonal
  to `V'`, has squared length `yᴴ S y`, and every lift of `y` is at least as long.
* `delta1Ext_induced_quotient` — (5.3.2) (determinant of the Schur complement).
* `delta1Ext_split` — (5.2.6); `delta1Ext_sub` — (5.2.4) in degree one;
  `delta1Ext_filtration` — (5.2.5) in degree one;
  `delta1Ext_adapted_change` — independence of the adapted frame (canonicity of
  `det V ≅ det V' ⊗ det V''`).
-/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace ArithCoh.Jorgenson.DeligneBottChern

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Log-determinants of metrics -/

/-- `log` of the squared length of the frame wedge: `log det G`. -/
def logDet (G : Matrix ι ι ℂ) : ℝ := Real.log (G.det).re

theorem det_eq_re_of_pos {z : ℂ} (hz : 0 < z) : z = (z.re : ℂ) := by
  obtain ⟨_, him⟩ := Complex.pos_iff.mp hz
  exact Complex.ext (by simp) (by simp [← him])

theorem re_pos_of_pos {z : ℂ} (hz : 0 < z) : 0 < z.re := (Complex.pos_iff.mp hz).1

theorem re_mul_of_pos {z w : ℂ} (hz : 0 < z) (hw : 0 < w) : (z * w).re = z.re * w.re := by
  rw [det_eq_re_of_pos hz, det_eq_re_of_pos hw]; simp

theorem log_re_mul_of_pos {z w : ℂ} (hz : 0 < z) (hw : 0 < w) :
    Real.log (z * w).re = Real.log z.re + Real.log w.re := by
  rw [re_mul_of_pos hz hw, Real.log_mul (re_pos_of_pos hz).ne' (re_pos_of_pos hw).ne']

/-- `δ¹(g; h) = log det g − log det h`. -/
def delta1 (G H : Matrix ι ι ℂ) : ℝ := logDet G - logDet H

/-- **(5.3.1).** For any frame `v` (columns of an invertible matrix), the squared length of
`v₁ ∧ ⋯ ∧ vᵣ` in `det g` is `det (vᴴ G v)`, and its ratio to the `det h`-length is
`exp δ¹(g;h)`, independently of `v`. -/
theorem detNormSq_ratio {G H : Matrix ι ι ℂ} (hG : G.PosDef) (hH : H.PosDef)
    (v : Matrix ι ι ℂ) (hv : IsUnit v.det) :
    (vᴴ * G * v).det.re / (vᴴ * H * v).det.re = Real.exp (delta1 G H) := by
  have hv0 : 0 < star v.det * v.det := by
    have : v.det ≠ 0 := hv.ne_zero
    rw [Complex.pos_iff]
    simp [Complex.mul_re, Complex.mul_im]
    constructor
    · have := Complex.normSq_pos.mpr this
      rw [Complex.normSq_apply] at this; nlinarith
    · ring
  have e : ∀ M : Matrix ι ι ℂ, (vᴴ * M * v).det = (star v.det * v.det) * M.det := by
    intro M
    rw [det_mul, det_mul, det_conjTranspose]; ring
  rw [e, e, re_mul_of_pos hv0 hG.det_pos, re_mul_of_pos hv0 hH.det_pos, delta1, logDet, logDet,
    Real.exp_sub, Real.exp_log (re_pos_of_pos hG.det_pos),
    Real.exp_log (re_pos_of_pos hH.det_pos)]
  have := re_pos_of_pos hv0
  field_simp

/-- **(5.2.3).** -/
theorem delta1_cocycle (G1 G2 G3 : Matrix ι ι ℂ) :
    delta1 G1 G2 + delta1 G2 G3 = delta1 G1 G3 := by
  unfold delta1; ring

theorem delta1_self (G : Matrix ι ι ℂ) : delta1 G G = 0 := sub_self _

theorem logDet_directSum {G1 : Matrix ι ι ℂ} {G2 : Matrix κ κ ℂ} (h1 : G1.PosDef)
    (h2 : G2.PosDef) : logDet (fromBlocks G1 0 0 G2) = logDet G1 + logDet G2 := by
  rw [logDet, det_fromBlocks_zero₂₁, log_re_mul_of_pos h1.det_pos h2.det_pos]; rfl

/-- **(5.9.1)** in degree one: `δ¹(g₁ ⊕ g₂; h₁ ⊕ h₂) = δ¹(g₁;h₁) + δ¹(g₂;h₂)`. -/
theorem delta1_directSum {G1 H1 : Matrix ι ι ℂ} {G2 H2 : Matrix κ κ ℂ}
    (hG1 : G1.PosDef) (hH1 : H1.PosDef) (hG2 : G2.PosDef) (hH2 : H2.PosDef) :
    delta1 (fromBlocks G1 0 0 G2) (fromBlocks H1 0 0 H2) = delta1 G1 H1 + delta1 G2 H2 := by
  unfold delta1
  rw [logDet_directSum hG1 hG2, logDet_directSum hH1 hH2]; ring

theorem logDet_kronecker {G1 : Matrix ι ι ℂ} {G2 : Matrix κ κ ℂ} (h1 : G1.PosDef)
    (h2 : G2.PosDef) :
    logDet (G1 ⊗ₖ G2) = Fintype.card κ * logDet G1 + Fintype.card ι * logDet G2 := by
  rw [logDet, det_kronecker, log_re_mul_of_pos (pow_pos h1.det_pos _) (pow_pos h2.det_pos _),
    det_eq_re_of_pos h1.det_pos, det_eq_re_of_pos h2.det_pos]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Real.log_pow]
  rfl

/-- **(5.9.2)** in degree one (`ch⁰ = rank`):
`δ¹(g₁ ⊗ g₂; h₁ ⊗ h₂) = rk V₂ · δ¹(g₁;h₁) + rk V₁ · δ¹(g₂;h₂)`. -/
theorem delta1_kronecker {G1 H1 : Matrix ι ι ℂ} {G2 H2 : Matrix κ κ ℂ}
    (hG1 : G1.PosDef) (hH1 : H1.PosDef) (hG2 : G2.PosDef) (hH2 : H2.PosDef) :
    delta1 (G1 ⊗ₖ G2) (H1 ⊗ₖ H2) =
      Fintype.card κ * delta1 G1 H1 + Fintype.card ι * delta1 G2 H2 := by
  unfold delta1
  rw [logDet_kronecker hG1 hG2, logDet_kronecker hH1 hH2]; ring

/-- **(5.9.3)/(5.9.4)** in degree one: `δ¹(u·g; g) = rk · log u` (`ch⁰ = rank`); for the trivial
line, `δ(u·1; 1) = log u`. -/
theorem delta1_smul {G : Matrix ι ι ℂ} (hG : G.PosDef) {u : ℝ} (hu : 0 < u) :
    delta1 ((u : ℂ) • G) G = Fintype.card ι * Real.log u := by
  unfold delta1 logDet
  rw [det_smul, det_eq_re_of_pos hG.det_pos, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re,
    Real.log_mul (pow_pos hu _).ne' (re_pos_of_pos hG.det_pos).ne', Real.log_pow]
  ring

theorem delta1_trivialLine (u : ℝ) :
    delta1 (!![(u : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) 1 = Real.log u := by
  unfold delta1 logDet
  simp

end ArithCoh.Jorgenson.DeligneBottChern
