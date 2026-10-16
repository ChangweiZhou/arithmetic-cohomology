import RequestProject.DRR.Noether.Comparison
import RequestProject.Faltings.Calculus.NoetherFormula_Lemma1

/-!
# Moduli Noether bridge: DRR ledger → Faltings Theorem 6

**Theorem 6** (Faltings 1984, §6, arithmetic Noether formula): for a
semi-stable regular arithmetic surface `p : X → B`,
`12·χ(O_X) = (ω_X, ω_X) + δ`.

This file wires the *proved* DRR number-field Noether ledger to the
Faltings-side degree identity. The DRR track proves, for metrized
fractional lines over a number field `K`:

- `noether_degree_ledger`: the raw ledger
  `12·λ.degree = κ.degree + ∂.degree − finiteDefect + Σ ∞-defects`
- `noether_degree_of_integral_isometry`: with an integral lattice
  identification and a metric isometry, the clean identity
  `12·λ.degree = κ.degree + ∂.degree`.

The bridge is a **realization**: Faltings' abstract Noether data
(`NoetherData`, with the axiomatic hermitian degree `HermDeg.hdeg`)
is realized by concrete DRR metrized fractional lines, and the
realization is required to be degree-preserving. From such a
realization, the Faltings degree identity
(`ArithmeticNoetherIdentity`) follows by the *real*
`noether_degree_of_integral_isometry` — no new analytic input.

**Why 12.** On the moduli stack of stable curves, Grothendieck–
Riemann–Roch gives the Mumford isomorphism
`λ(Rp_* ω)^{⊗12} ≅ λ(Rp_* O) ⊗ O(Δ)` (up to the boundary divisors;
Faltings §6 shows all boundary coefficients are `1`). Concretely, the
discriminant of a Weierstrass model is weighted homogeneous of weight
12 under `aᵢ ↦ uⁱaᵢ` — proved in the Mumford branch as
`ArithCoh.Mumford.weierstrassDelta_weight12`:
`Δ(u·a₁, u²·a₂, …) = u¹²·Δ(a₁, …)`. The section `Δ·ω₀^{⊗12}` of
`ℒ^{⊗12}` is the Mumford section; its divisor is the discriminant
locus. The `12` in the DRR ledger's `lambda.tensorPower 12` is this
same 12.

**What remains** (explicit, not hidden): constructing the realization
from the moduli stack — i.e. the Mumford section with its integral
lattice identification and archimedean isometry. The DRR track's
`MumfordSectionBridge.lean` carries this out at the level of section
orders (`noether_degree_of_mumford_section_isometry`); the remaining
step is producing the section orders from the Weierstrass discriminant
geometry in `RequestProject/Mumford/`.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin
open ArithCoh.Faltings.Calculus.Formal
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.NoetherModuli

variable {K : Type} [Field K] [NumberField K]
variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : ArakelovSetup X Div}
variable {HP : HermPic} [AddCommGroup HP.L]

/-- A moduli realization of Faltings' Noether data by DRR metrized
    fractional lines.

    The Mumford construction on the moduli stack of stable curves
    produces three metrized lines over the number field:
    - `lambda`: the Hodge bundle `λ = det(Rp_* ω_X)`,
    - `kappa`: the kappa class (whose degree is `(ω_X, ω_X)`),
    - `boundary`: the discriminant/boundary line (whose degree is `δ`).

    The realization is **degree-preserving**: the concrete DRR
    `MetrizedFractionalLine.degree` agrees with the Faltings-side
    quantities (`HermDeg.hdeg`, the Arakelov pairing, `noetherDelta`).

    The comparison data `(c, hLattice, hMetric)` is the Mumford
    isomorphism `λ^{⊗12} ≅ κ ⊗ O(Δ)` made concrete: `c` is the Mumford
    section (the discriminant), `hLattice` its integral identification,
    `hMetric` its archimedean isometry. -/
structure NoetherModuliRealization (D : NoetherData X Div S HP) (hd : HermDeg HP) where
  lambda : MetrizedFractionalLine K
  kappa : MetrizedFractionalLine K
  boundary : MetrizedFractionalLine K
  /-- The Hodge bundle's DRR-degree is Faltings' `χ(O_X)`. -/
  hLambda : lambda.degree = hd.hdeg D.lambdaOmega
  /-- The kappa line's DRR-degree is the self-intersection `(ω_X, ω_X)`. -/
  hKappa : kappa.degree = S.pair S.omega S.omega
  /-- The boundary line's DRR-degree is the discriminant `δ`. -/
  hBoundary : boundary.degree = noetherDelta D.places
  /-- The Mumford comparison scalar (the discriminant section). -/
  c : K
  hc : c ≠ 0
  /-- Integral lattice identification: `c` identifies `λ^{⊗12}` with
      `κ ⊗ O(Δ)` integrally. -/
  hLattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
    (lambda.tensorPower 12).lattice = (kappa.tensor boundary).lattice
  /-- Archimedean isometry: `c` is an isometry at every infinite place. -/
  hMetric : ∀ w : InfinitePlace K,
    Real.log (w c) + (kappa.tensor boundary).logMetric w =
      (lambda.tensorPower 12).logMetric w

/-- **Bridge theorem.** A degree-preserving moduli realization yields
    Faltings' arithmetic Noether identity, via the *proved* DRR
    `noether_degree_of_integral_isometry`.

    The proof is the real ledger computation: the isometry theorem
    gives `12 * lambda.degree = kappa.degree + boundary.degree` for
    the concrete lines, and the three degree identifications rewrite
    this into `12 * hd.hdeg D.lambdaOmega
    = S.pair S.omega S.omega + noetherDelta D.places`, which is exactly
    `ArithmeticNoetherIdentity.deg_eq`. -/
theorem noether_identity_of_moduli_realization
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (R : NoetherModuliRealization (K := K) D hd) :
    ArithmeticNoetherIdentity D hd := by
  have h := ArithCoh.DRR.Noether.noether_degree_of_integral_isometry
    R.lambda R.kappa R.boundary R.c R.hc R.hLattice R.hMetric
  -- h : 12 * R.lambda.degree = R.kappa.degree + R.boundary.degree
  rw [R.hLambda, R.hKappa, R.hBoundary] at h
  exact ⟨h⟩

/-- The bridge composed with the existing top-level bridge:
    from a moduli realization we obtain the top-level `hNoether`
    equation used by `NoetherToRRReverse.lean`. -/
theorem hNoether_of_moduli_realization
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (R : NoetherModuliRealization (K := K) D hd) :
    12 * hd.hdeg D.lambdaOmega
      = S.pair S.omega S.omega + noetherDelta D.places :=
  (noether_identity_of_moduli_realization D hd R).deg_eq

end ArithCoh.Faltings.NoetherModuli
