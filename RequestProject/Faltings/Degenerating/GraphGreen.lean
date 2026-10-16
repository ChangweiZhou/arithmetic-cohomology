module

public import RequestProject.Faltings.Degenerating.Setup
public import Mathlib.Tactic.Ring

/-!
# Graph Green's function (Faltings 2021, §5–§6)

The operator `Δ(s) = d s⁻¹ dᵗ` on `ℝ^V`, the graph Green's function `g_Γ`
solving `Δ(s)φ = μ₀ − δ_P` (paper's sign), the invariant
`c(Γ) = −Σ_v μ₀(v)·g_Γ(v,v) ≥ 0`, and Lemma 6 (special case of
Zhang [9, Theorem 3.2]).

The construction of `g_Γ` (linear-interpolation model plus local corrections,
§5) is deep analysis; it is recorded as named data with its characterizing
properties. PROVED here: `c(Γ) ≥ 0`, and homogeneity of `c(Γ)` and
`g_Γ(K,K)` in the degeneration parameters `s`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- Named data: the graph Green's function (§5–§6). The characterizing PDE
`Δ(s) g_Γ(−,A) = μ₀ − δ_A` and the linear-interpolation construction are the
paper's analysis; we record the properties used downstream. -/
public structure GraphGreenData {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) where
  g : (E → ℝ) → V → V → ℝ
  g_symm : ∀ s A B, g s A B = g s B A
  /-- Minimum-principle consequence (§6): `g_Γ(A,A) ≤ 0`. -/
  g_diag : ∀ s A, g s A A ≤ 0
  /-- Homogeneity: `Δ(c·s) = c⁻¹·Δ(s)`, so the solution scales by `c`. -/
  g_homog : ∀ (c : ℝ), 0 < c → ∀ s A B, g (fun e => c * s e) A B = c * g s A B

/-- `c(Γ) = −Σ_v μ₀(v)·g_Γ(v,v)` (§6, Lemma 6). -/
public def cGamma {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (gd : GraphGreenData inp) (s : E → ℝ) : ℝ :=
  -∑ v, inp.mu0 v * gd.g s v v

/-- `c(Γ) ≥ 0`, from `μ₀ ≥ 0` and `g_Γ(v,v) ≤ 0`. PROVED. -/
public theorem cGamma_nonneg {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (s : E → ℝ) : 0 ≤ cGamma inp gd s := by
  unfold cGamma
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro v _
  exact mul_nonpos_of_nonneg_of_nonpos (inp.hmu0 v) (gd.g_diag s v)

/-- `g_Γ(K, A)`: graph Green pairing of the canonical divisor with a vertex. -/
public def gK {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (gd : GraphGreenData inp) (s : E → ℝ) (A : V) : ℝ :=
  ∑ v, canonDiv inp v * gd.g s v A

/-- `g_Γ(K, K)`: graph Green self-pairing of the canonical divisor. -/
public def gKK {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (gd : GraphGreenData inp) (s : E → ℝ) : ℝ :=
  ∑ v, ∑ w, canonDiv inp v * canonDiv inp w * gd.g s v w

/-- `c(Γ)` is homogeneous of degree 1 in `s`. PROVED. -/
public theorem cGamma_homog {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (c : ℝ) (hc : 0 < c) (s : E → ℝ) :
    cGamma inp gd (fun e => c * s e) = c * cGamma inp gd s := by
  have h : ∀ v : V, inp.mu0 v * (c * gd.g s v v)
      = c * (inp.mu0 v * gd.g s v v) := fun v => by ring
  simp_rw [cGamma, gd.g_homog c hc, h, ← Finset.mul_sum, mul_neg]

/-- `g_Γ(K,K)` is homogeneous of degree 1 in `s`. PROVED. -/
public theorem gKK_homog {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (c : ℝ) (hc : 0 < c) (s : E → ℝ) :
    gKK inp gd (fun e => c * s e) = c * gKK inp gd s := by
  have h : ∀ v w : V, canonDiv inp v * canonDiv inp w * (c * gd.g s v w)
      = c * (canonDiv inp v * canonDiv inp w * gd.g s v w) :=
    fun v w => by ring
  simp_rw [gKK, gd.g_homog c hc, h, ← Finset.mul_sum]

/-- Lemma 6 (Faltings 2021), special case of Zhang [9, Theorem 3.2].
The proof is deep metrized-graph analysis; recorded as named data. -/
public structure Lemma6Data {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) where
  /-- `g_Γ(K, A) = g_Γ(A, A) − c(Γ)`. -/
  rel : ∀ s A, gK inp gd s A = gd.g s A A - cGamma inp gd s
  /-- `g_Γ(K,K) ≥ c(Γ)·(2g−2)²/(2g−1)`. -/
  est : ∀ s, gKK inp gd s
    ≥ cGamma inp gd s * (2 * (inp.genusTotal : ℝ) - 2)^2 / (2 * (inp.genusTotal : ℝ) - 1)

end ArithCoh.Faltings.Degenerating
