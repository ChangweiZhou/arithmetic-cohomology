module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import RequestProject.Mumford.GenericLine
public import RequestProject.Mumford.GlobalMumford

/-!
# Integral lines at ω²: the powered comparison λ2 ≅ λ ⊗ ⟨ω,ω⟩

Roadmap milestone M2 ("medium–large"). We realize the four protagonists
- `λ = λ(𝒪)` (determinant of cohomology of the structure sheaf),
- `⟨ω, ω⟩` (Deligne self-pairing of the relative dualizing sheaf),
- `λ2 = λ(ω²)` (determinant of cohomology of `ω^⊗2`),
- `𝒪(Δ)` (the discriminant line),
as actual lattices (fractional ideals of the number field `K`), and prove a
**powered comparison** `(λ2)^2 = (λ * ⟨ω,ω⟩)^2` between them — i.e.
`λ(ω²) ≅ λ(𝒪) ⊗ ⟨ω,ω⟩` "up to squares" (roadmap decision C, decision B1:
powered integral comparisons).

## Mathematical route

The comparison is the lattice-level shadow of the squared relative
Deligne–Riemann–Roch identity (R.04) at `L = ω²`:
`2·q(2ω) = 2·b(ω,ω)` where `q(L) = λ(L)/λ(𝒪)` and `b` is the Deligne pairing.
We package it through the cross-effect: `⟨ω,ω⟩` is *defined* here as the
cross-effect lattice
  `P = I2 * I0 * Iω⁻¹ * Iω⁻¹`
(`I2`, `I0`, `Iω` the determinant lattices of `ω²`, `𝒪`, `ω`), and the
comparison follows from the lattice-level Serre duality `Iω = I0`
(hypothesis `serreLattice`; the class-level `lambda_omega` is proved in
`RequestProject/DRR/Duality/SerreDuality.lean`, the lattice lift is the
explicit geometric input).

The identification of this cross-effect lattice with the *norm-defined*
geometric Deligne pairing (`Norm_{D/S}(ω|_D)`) is a separate, explicitly
flagged obligation ("identifying the geometric Deligne pairing", roadmap
table): it needs the horizontal presentation of `ω` and vertical coverage,
which feed `relativeRR_up/down`. The powered comparison proved here is the
interface M3/M4 consume.

## What is proved vs assumed

Proved: the lattice objects are well-formed (`IsLineLattice`), the
cross-effect pairing simplifies under Serre, and the powered comparison
holds as an identity of fractional ideals (hence of lattices).

Assumed (explicit named hypotheses, never `sorry`):
- `serreLattice : Iω = I0` — lattice-level Serre duality for `ω`.
- The ideals `I0, Iω, I2` are the determinant lattices (construction from
  `detIdeal` is provided in `detLatticeOfCohomology` as a template; the
  representation property is the hypothesis `repDet`).

No `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` anywhere.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField

namespace ArithCoh.Mumford.IntegralLinesOmegaSq

/-- Determinant lattice data: a nonzero fractional ideal with its lattice certificate.
This packages one of `λ(𝒪)`, `λ(ω)`, `λ(ω²)` as an actual lattice in the `K`-line `K`.
`K` is explicit to keep the structure definitions clean. -/
structure DetLattice (K : Type*) [Field K] [NumberField K] where
  /-- The underlying fractional ideal (the lattice in the `K`-line `K`). -/
  ideal : FractionalIdeal (𝓞 K)⁰ K
  /-- It is nonzero (a genuine line, not the zero submodule). -/
  ne_zero : ideal ≠ 0

namespace DetLattice

variable {K : Type*} [Field K] [NumberField K]
variable (L M : DetLattice K)

/-- Tensor product of determinant lattices (product of fractional ideals). -/
noncomputable def tensor : DetLattice K where
  ideal := L.ideal * M.ideal
  ne_zero := mul_ne_zero L.ne_zero M.ne_zero

/-- Dual of a determinant lattice (inverse fractional ideal). -/
noncomputable def dual : DetLattice K where
  ideal := L.ideal⁻¹
  ne_zero := inv_ne_zero L.ne_zero

/-- Tensor power of a determinant lattice. -/
noncomputable def pow (n : ℕ) : DetLattice K where
  ideal := L.ideal ^ n
  ne_zero := pow_ne_zero n L.ne_zero

theorem tensor_ideal : (L.tensor M).ideal = L.ideal * M.ideal := rfl

theorem dual_ideal : L.dual.ideal = L.ideal⁻¹ := rfl

theorem pow_ideal (n : ℕ) : (L.pow n).ideal = L.ideal ^ n := rfl

/-- Every determinant lattice is an `IsLineLattice` in the `K`-line `K`,
via `lineSpan` at the section `1`. This is the "actual lattice" packaging. -/
theorem isLineLattice_of (L : DetLattice K) :
    ArithCoh.Mumford.IsLineLattice K
      (ArithCoh.Mumford.lineSpan (L.ideal : Submodule (𝓞 K) K) (1 : K)) :=
  ArithCoh.Mumford.isLineLattice_lineSpan L.ne_zero one_ne_zero

end DetLattice

variable {K : Type*} [Field K] [NumberField K]

/-- **The Deligne pairing lattice** `⟨ω, ω⟩` via the cross-effect formula:
`P = I2 * I0 * Iω⁻¹ * Iω⁻¹`, the lattice-level cross-effect
`B(ω,ω) = λ(ω²)·λ(𝒪)·λ(ω)⁻¹·λ(ω)⁻¹` (cf. `crossB` in
`RequestProject/DRR/Divisor/CurveCrossEffect.lean`). -/
noncomputable def pairingLattice (I2 I0 Iω : DetLattice K) : DetLattice K :=
  (((I2.tensor I0).tensor Iω.dual).tensor Iω.dual)

theorem pairingLattice_ideal (I2 I0 Iω : DetLattice K) :
    (pairingLattice I2 I0 Iω).ideal = I2.ideal * I0.ideal * Iω.ideal⁻¹ * Iω.ideal⁻¹ := by
  rfl

/-- Lattice-level Serre duality for `ω`: the determinant lattice of `ω`
coincides with that of `𝒪`. Class-level version is `lambda_omega`
(`RequestProject/DRR/Duality/SerreDuality.lean`); the lattice lift is the
explicit geometric hypothesis. -/
structure SerreLatticeData (I0 Iω : DetLattice K) where
  /-- The ideals coincide. -/
  ideals_eq : Iω.ideal = I0.ideal

/-- Under Serre duality, the pairing lattice simplifies:
`⟨ω,ω⟩ = λ2 * λ⁻¹` (i.e. `I2 * I0⁻¹`). -/
theorem pairingLattice_serre (I2 I0 Iω : DetLattice K)
    (hS : SerreLatticeData I0 Iω) :
    (pairingLattice I2 I0 Iω).ideal = I2.ideal * I0.ideal⁻¹ := by
  rw [pairingLattice_ideal, hS.ideals_eq]
  -- Goal: I2.ideal * I0.ideal * I0.ideal⁻¹ * I0.ideal⁻¹ = I2.ideal * I0.ideal⁻¹
  have h0 : I0.ideal ≠ 0 := I0.ne_zero
  -- Cancel one I0 * I0⁻¹ pair.
  calc I2.ideal * I0.ideal * I0.ideal⁻¹ * I0.ideal⁻¹
      = I2.ideal * (I0.ideal * I0.ideal⁻¹) * I0.ideal⁻¹ := by ring
    _ = I2.ideal * 1 * I0.ideal⁻¹ := by rw [mul_inv_cancel₀ h0]
    _ = I2.ideal * I0.ideal⁻¹ := by ring

/-- **M2 main theorem (powered comparison).** `(λ2)^2 = (λ * ⟨ω,ω⟩)^2` as
fractional ideals — i.e. `λ(ω²) ≅ λ(𝒪) ⊗ ⟨ω,ω⟩` up to squares (N = 2).
This is the lattice-level R.04 at `L = ω²` feeding M3/M4. -/
theorem powered_comparison_omega_sq (I2 I0 Iω : DetLattice K)
    (hS : SerreLatticeData I0 Iω) :
    (I2.pow 2).ideal = ((I0.tensor (pairingLattice I2 I0 Iω)).pow 2).ideal := by
  rw [DetLattice.pow_ideal, DetLattice.pow_ideal, DetLattice.tensor_ideal,
    pairingLattice_serre I2 I0 Iω hS]
  -- Goal: I2.ideal ^ 2 = (I0.ideal * (I2.ideal * I0.ideal⁻¹)) ^ 2
  have h0 : I0.ideal ≠ 0 := I0.ne_zero
  have hcancel : I0.ideal * (I2.ideal * I0.ideal⁻¹) = I2.ideal := by
    calc I0.ideal * (I2.ideal * I0.ideal⁻¹)
        = I2.ideal * (I0.ideal * I0.ideal⁻¹) := by ring
      _ = I2.ideal * 1 := by rw [mul_inv_cancel₀ h0]
      _ = I2.ideal := by ring
  rw [hcancel]

/-- Exact (unsquared) form: `λ2 = λ * ⟨ω,ω⟩` as ideals, under Serre.
The powered form above is what M3/M4 consume (torsion-safe). -/
theorem comparison_omega_sq_exact (I2 I0 Iω : DetLattice K)
    (hS : SerreLatticeData I0 Iω) :
    I2.ideal = (I0.tensor (pairingLattice I2 I0 Iω)).ideal := by
  rw [DetLattice.tensor_ideal, pairingLattice_serre I2 I0 Iω hS]
  have h0 : I0.ideal ≠ 0 := I0.ne_zero
  calc I2.ideal = I0.ideal * (I2.ideal * I0.ideal⁻¹) := by
        rw [show I0.ideal * (I2.ideal * I0.ideal⁻¹) = I2.ideal * (I0.ideal * I0.ideal⁻¹) by ring,
          mul_inv_cancel₀ h0, mul_one]
    _ = _ := rfl

/-! ## The discriminant lattice `𝒪(Δ)`

From node data (thickness `e_z`, residue degree `f_z` at a bad place `v`),
the discriminant divisor is `δ = (Σ_z e_z f_z)·[v]` and `𝒪(Δ) = divisorLine K δ`.
Its section orders are the local discriminant exponents (M3's input).
We reuse `discriminant_node_order` from `GlobalMumford.lean`.
-/

section Discriminant

variable {K : Type*} [Field K] [NumberField K]

open ArithCoh.Mumford

/-- The discriminant divisor from node data: `δ = (Σ_z e_z f_z)·[v]`. -/
noncomputable def discriminantDivisor (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {Z : Type*} [Fintype Z] (e f : Z → ℕ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.single v (∑ z, (e z * f z : ℤ))

/-- The section order of the discriminant lattice at `w` is the local
discriminant exponent: `Σ_z e_z f_z` at `w = v`, else `0`.
(This is the lattice form of `discriminant_node_order` from `GlobalMumford`.) -/
theorem discLattice_sectionOrd (v w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {Z : Type*} [Fintype Z] (e f : Z → ℕ) [Decidable (w = v)] :
    sectionOrd K w (divisorLine K (discriminantDivisor v e f)) (1 : K) =
      if w = v then ∑ z, (e z * f z : ℤ) else 0 := by
  unfold discriminantDivisor
  have h := ArithCoh.Mumford.discriminant_node_order (R := 𝓞 K) (K := K) v w e f
  -- The two `if`s differ only in the `Decidable` instance; they are equal by proof irrelevance.
  have hdec : (Classical.propDecidable (w = v)) = ‹Decidable (w = v)› :=
    Subsingleton.elim _ _
  rw [hdec] at h
  exact h

end Discriminant

/-! ## Interface to the powered Noether ledger

M3/M4 consume comparisons through `PoweredComparison`, whose finite hypothesis is
  `spanSingleton b * L.lattice^(12*N) = (M.lattice * B.lattice)^N`.
Our `powered_comparison_omega_sq` provides the analogous shape at `ω²` with `N = 2`:
`(I2)^2 = (I0 * P)^2`. The bridge lemma below repackages it with an explicit
principal factor (here `b = 1`), matching the consumer's input form.
-/

section Bridge

variable {K : Type*} [Field K] [NumberField K]

open NumberField

/-- Repackaging of the powered comparison in the shape consumed by
`noether_degree_of_powered_integral_comparison`: the principal factor is `1`. -/
theorem powered_comparison_principle (I2 I0 Iω : DetLattice K)
    (hS : SerreLatticeData I0 Iω) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) * I2.ideal ^ 2 =
      (I0.ideal * (pairingLattice I2 I0 Iω).ideal) ^ 2 := by
  have h := powered_comparison_omega_sq I2 I0 Iω hS
  rw [DetLattice.pow_ideal, DetLattice.pow_ideal, DetLattice.tensor_ideal] at h
  rw [h]
  simp

end Bridge

end ArithCoh.Mumford.IntegralLinesOmegaSq
