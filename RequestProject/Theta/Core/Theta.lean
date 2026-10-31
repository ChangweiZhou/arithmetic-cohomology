module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic

/-!
# Riemann theta function in g variables: definitions (milestone T1 / T0 `Theta.lean`)

Mathlib-only. For `Ω : Matrix ι ι ℂ` and `z : ι → ℂ`,

  θ(z, Ω) = Σ_{n ∈ ℤ^ι} exp(πi nᵀΩn + 2πi nᵀz),

together with the theta function with real characteristics `θ[α, β]` and half-integral
characteristics `HalfChar ι = (ι → ZMod 2) × (ι → ZMod 2)`.

At `z = 0`, `thetaTerm Ω 0 n` is (up to the vanishing `z`-term) Jorgenson's
`ArithCoh.Jorgenson.Theta.thetaTerm Ω n` (origin/jorgenson/branch,
`RequestProject/Jorgenson/ForwardRiemannThetaDegeneration.lean`, not vendored here). The bridge
`riemannTheta Ω 0 = ArithCoh.Jorgenson.Theta.riemannTheta Ω` is
`by unfold riemannTheta Jorgenson.Theta.riemannTheta; congr 1; funext n;
simp [thetaTerm, Jorgenson.Theta.thetaTerm]`, and `Ω.map Complex.im = imMat Ω` is `rfl`.

The analytic theory (summability, holomorphy, quasi-periodicity, characteristics, parity,
non-vanishing, comparison with `jacobiTheta₂`) lives in `RequestProject/Theta/Analytic/`.
-/

@[expose] public noncomputable section

open Complex Matrix
open scoped Real

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-- Ω lies in the Siegel upper half space: Ω is symmetric and Im Ω is positive definite. -/
def IsSiegel (Ω : Matrix ι ι ℂ) : Prop := Ω.IsSymm ∧ (Ω.map Complex.im).PosDef

/-- The complex quadratic form `uᵀ Ω u`. -/
def thetaQuad (Ω : Matrix ι ι ℂ) (u : ι → ℂ) : ℂ := ∑ i, ∑ j, u i * Ω i j * u j

/-- The (complex bilinear, not Hermitian) pairing `uᵀ z = Σ uᵢ zᵢ`. -/
def thetaPair (u z : ι → ℂ) : ℂ := ∑ i, u i * z i

/-- An integer vector as a complex vector. -/
def intVec (n : ι → ℤ) : ι → ℂ := fun i => (n i : ℂ)

/-- A real vector as a complex vector. -/
def realVec (a : ι → ℝ) : ι → ℂ := fun i => (a i : ℂ)

/-- The summand `exp(πi nᵀΩn + 2πi nᵀz)` of the Riemann theta series. -/
def thetaTerm (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  cexp (π * I * ∑ i, ∑ j, (n i : ℂ) * Ω i j * n j + 2 * π * I * ∑ i, (n i : ℂ) * z i)

/-- Riemann's theta function `θ(z, Ω) = Σ_{n ∈ ℤ^ι} exp(πi nᵀΩn + 2πi nᵀz)`. -/
def riemannTheta (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ := ∑' n, thetaTerm Ω z n

/-- Theta function with real characteristics:
`θ[α, β](z, Ω) = Σ_n exp(πi (n+α)ᵀΩ(n+α) + 2πi (n+α)ᵀ(z+β))`. -/
def thetaChar (α β : ι → ℝ) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ :=
  ∑' n : ι → ℤ, cexp (π * I * thetaQuad Ω (intVec n + realVec α) +
    2 * π * I * thetaPair (intVec n + realVec α) (z + realVec β))

/-- Half-integral characteristics `[ε, ε']`, with `ε, ε' ∈ (ℤ/2)^ι`. -/
abbrev HalfChar (ι : Type*) := (ι → ZMod 2) × (ι → ZMod 2)

/-- `θ[ε/2, ε'/2]` for a half-integral characteristic. -/
def HalfChar.theta (c : HalfChar ι) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ :=
  thetaChar (fun i => ((c.1 i).val : ℝ) / 2) (fun i => ((c.2 i).val : ℝ) / 2) Ω z

/-- `4 (ε/2)·(ε'/2) = Σ εᵢ ε'ᵢ ∈ ℕ`; its parity is the parity of the characteristic. -/
def HalfChar.dot (c : HalfChar ι) : ℕ := ∑ i, (c.1 i).val * (c.2 i).val

theorem thetaTerm_eq (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) :
    thetaTerm Ω z n =
      cexp (π * I * thetaQuad Ω (intVec n) + 2 * π * I * thetaPair (intVec n) z) := rfl

theorem riemannTheta_eq (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    riemannTheta Ω z = ∑' n, thetaTerm Ω z n := rfl

end ArithCoh.Theta
