import RequestProject.Faltings.NoetherModuliBridge
import RequestProject.DRR.Noether.MumfordSectionBridge
import RequestProject.Mumford.WeierstrassDiscriminant

/-!
# Constructing the Noether moduli realization

This file addresses the audit finding on `NoetherModuliRealization`:
the bridge file `NoetherModuliBridge.lean` assumes the realization
without constructing it. Here we factor the realization into:

1. **Constructible parts** (from existing DRR/Mumford infrastructure):
   - `hLattice` (integral lattice identification): follows from
     `MumfordSectionBridge.mumford_lattice_of_section_orders`, which
     derives the lattice equality from CP2 local section orders.
   - The section orders themselves: `WeierstrassDiscriminant.weierstrass_sectionOrd`
     shows the discriminant section `Δ·ω₀^{⊗12}` of `ℒ^{⊗12}` has
     `sectionOrd = count K v (Δ)` at every place — i.e. the orders are
     exactly the discriminant valuations.

2. **Explicit geometric hypotheses** (named, with precise content):
   - `WeierstrassNoetherInput`: the Weierstrass model data — the three
     metrized lines, the discriminant section scalar, its divisor `δ`,
     the boundary lattice identification, and the section-order
     computation.
   - `ArchimedeanMumfordIsometry`: the archimedean isometry — Faltings §6
     normalizes the metrics so the Mumford isomorphism is an isometry;
     this is the analytic input (Quillen metric comparison).
   - `NoetherDegreeIdentifications`: the three degree identifications
     linking DRR line degrees to Faltings' `χ(O_X)`, `(ω_X,ω_X)`, `δ`.

The main theorem `realization_of_weierstrass_input` assembles these into
a `NoetherModuliRealization`, and `noether_identity_of_weierstrass_input`
gives the Noether identity directly.

**Direction convention.** `MumfordSectionBridge` works with the generic
Mumford section `c` pointing from `κ` to `λ^{⊗12}`; the DRR comparison
scalar points the reverse way, so that file applies its lemmas with
`c⁻¹`. Here `WeierstrassNoetherInput.c` is the DRR-direction scalar
(matching `NoetherModuliRealization.c`): it satisfies
`spanSingleton c * λ^{⊗12} = κ ⊗ O(Δ)` directly.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin
open ArithCoh.Faltings.Calculus.Formal
open ArithCoh.Faltings.NoetherModuli
open ArithCoh.DRR.Noether
open ArithCoh.Mumford
open FractionalIdeal IsDedekindDomain
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.NoetherModuli

variable {K : Type} [Field K] [NumberField K]
variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : ArakelovSetup X Div}
variable {HP : HermPic} [AddCommGroup HP.L]

/-- Geometric input for the Noether realization: the discriminant
    section with computed orders, in DRR direction.

    Fields:
    - `lambda`, `kappa`, `boundary`: the three DRR metrized lines
      (Hodge bundle, kappa class, discriminant/boundary line).
    - `c`: the comparison scalar (inverse of the Mumford section):
      `spanSingleton c * λ^{⊗12} = κ ⊗ O(Δ)`.
    - `delta`: the discriminant divisor as a finitely-supported function
      on height-one primes.
    - `hBoundary`: the boundary line's lattice is the divisor ideal of `δ`.
    - `hOrders`: the section orders of `c⁻¹` (the Mumford-direction
      section) against the uncorrected Mumford ideal equal `δ` at every
      finite place. This is PROVABLE from
      `WeierstrassDiscriminant.weierstrass_sectionOrd` once a Weierstrass
      model is fixed: the discriminant section `Δ·ω₀^{⊗12}` satisfies
      `sectionOrd K v _ (Δ·ω₀^{⊗12}) = count K v (Δ)`. -/
structure WeierstrassNoetherInput
    (lambda kappa boundary : MetrizedFractionalLine K) where
  c : K
  hc : c ≠ 0
  delta : HeightOneSpectrum (𝓞 K) →₀ ℤ
  hBoundary : boundary.lattice = divisorIdeal K (-delta)
  hOrders : ∀ v : HeightOneSpectrum (𝓞 K),
    sectionOrd K v (lineSpan
      ((uncorrectedMumfordIdeal lambda kappa :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c⁻¹ = delta v

/-- **NAMED ANALYTIC HYPOTHESIS**: the archimedean Mumford isometry.

    Faltings §6 (p.411): "We do it in such a way that the volume on
    `X(F(X, ?₀))` is the one given by the canonical hermitian metric on
    this space. This defines hermitian metrics on `X(p_*(ω_X))` and
    `X(p_*(O_X))`, and it is clear that the isomorphism above becomes an
    isometry for some hermitian metric on `O(Δ)`."

    Concretely: the comparison scalar `c`, viewed as identifying
    `λ^{⊗12}` with `κ ⊗ O(Δ)`, is an isometry at every infinite place.
    In DRR terms:
    `log ‖c‖_w + log‖·‖_{κ⊗O(Δ),w} = log‖·‖_{λ^{⊗12},w}`.

    This is the Quillen-metric comparison: it requires identifying the
    Faltings-normalized metric on `det(Rp_* ω)` with the DRR
    `MetrizedFractionalLine.logMetric`. The hard analysis (heat-trace
    expansion, zeta regularization) is isolated here, not hidden. -/
structure ArchimedeanMumfordIsometry
    (lambda kappa boundary : MetrizedFractionalLine K) (c : K) where
  isometry : ∀ w : InfinitePlace K,
    Real.log (w c) + (kappa.tensor boundary).logMetric w =
      (lambda.tensorPower 12).logMetric w

/-- **NAMED GEOMETRIC HYPOTHESES**: the three degree identifications.

    These link the DRR `MetrizedFractionalLine.degree` (an Arakelov
    degree over the number field) to Faltings' geometric quantities:
    - `hLambda`: `deg(λ) = χ(O_X)` via `HermDeg.hdeg` — the Hodge
      bundle's degree is the holomorphic Euler characteristic. This is
      the arithmetic Riemann–Roch for the structure sheaf, i.e. the
      `hZero`/`hRR` input to the Faltings chain.
    - `hKappa`: `deg(κ) = (ω_X, ω_X)` — the kappa line's degree is the
      self-intersection of the relative dualizing sheaf. This is the
      Deligne-pairing identification `⟨ω,ω⟩`.
    - `hBoundary`: `deg(O(Δ)) = δ` — the boundary line's degree is
      Faltings' discriminant `δ = Σ_v δ_v`, the sum of local
      singularity contributions. -/
structure NoetherDegreeIdentifications
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (lambda kappa boundary : MetrizedFractionalLine K) where
  hLambda : lambda.degree = hd.hdeg D.lambdaOmega
  hKappa : kappa.degree = S.pair S.omega S.omega
  hBoundary : boundary.degree = noetherDelta D.places

/-- **Lattice identification from Weierstrass input (CONSTRUCTED).**

    The integral lattice identification `hLattice` required by
    `NoetherModuliRealization` is proved here from the Weierstrass
    section orders, via `MumfordSectionBridge.mumford_lattice_of_section_orders`.

    Direction check: that lemma, applied to the Mumford-direction scalar
    `c⁻¹`, yields
    `spanSingleton (c⁻¹)⁻¹ * λ^{⊗12} = κ ⊗ O(Δ)`,
    i.e. `spanSingleton c * λ^{⊗12} = κ ⊗ O(Δ)` — exactly the
    realization's `hLattice`. -/
theorem lattice_of_weierstrass_input
    (lambda kappa boundary : MetrizedFractionalLine K)
    (W : WeierstrassNoetherInput lambda kappa boundary) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ W.c *
      (lambda.tensorPower 12).lattice = (kappa.tensor boundary).lattice := by
  have h := mumford_lattice_of_section_orders lambda kappa boundary W.delta
    W.c⁻¹ (inv_ne_zero W.hc) W.hBoundary W.hOrders
  -- h : spanSingleton (𝓞 K)⁰ (W.c⁻¹)⁻¹ * lambda.lattice ^ 12
  --       = kappa.lattice * boundary.lattice
  rw [inv_inv] at h
  -- h : spanSingleton (𝓞 K)⁰ W.c * lambda.lattice ^ 12
  --       = kappa.lattice * boundary.lattice
  rw [← PrymCorrelatedPacket.tensorPower_lattice] at h
  -- h : spanSingleton (𝓞 K)⁰ W.c * (lambda.tensorPower 12).lattice
  --       = kappa.lattice * boundary.lattice
  -- `(kappa.tensor boundary).lattice` is *definitionally*
  -- `kappa.lattice * boundary.lattice` (see `MetrizedFractionalLine.tensor`),
  -- so `h` already proves the goal up to definitional unfolding.
  exact h

/-- **Main construction.** A `NoetherModuliRealization` from explicit
    geometric input: the Weierstrass section-order data (constructing
    `hLattice`), the archimedean isometry (named analytic hypothesis),
    and the degree identifications (named geometric hypotheses). -/
def realization_of_weierstrass_input
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (lambda kappa boundary : MetrizedFractionalLine K)
    (W : WeierstrassNoetherInput lambda kappa boundary)
    (hMet : ArchimedeanMumfordIsometry lambda kappa boundary W.c)
    (hDeg : NoetherDegreeIdentifications D hd lambda kappa boundary) :
    NoetherModuliRealization (K := K) D hd where
  lambda := lambda
  kappa := kappa
  boundary := boundary
  hLambda := hDeg.hLambda
  hKappa := hDeg.hKappa
  hBoundary := hDeg.hBoundary
  c := W.c
  hc := W.hc
  hLattice := lattice_of_weierstrass_input lambda kappa boundary W
  hMetric := hMet.isometry

/-- **Noether identity from Weierstrass input.** Composing the
    realization constructor with the bridge theorem: the Faltings
    arithmetic Noether identity follows from the Weierstrass
    section-order data plus the two named hypothesis groups. -/
theorem noether_identity_of_weierstrass_input
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (lambda kappa boundary : MetrizedFractionalLine K)
    (W : WeierstrassNoetherInput lambda kappa boundary)
    (hMet : ArchimedeanMumfordIsometry lambda kappa boundary W.c)
    (hDeg : NoetherDegreeIdentifications D hd lambda kappa boundary) :
    ArithmeticNoetherIdentity D hd :=
  noether_identity_of_moduli_realization D hd
    (realization_of_weierstrass_input D hd lambda kappa boundary W hMet hDeg)

/-- The top-level `hNoether` equation from Weierstrass input. -/
theorem hNoether_of_weierstrass_input
    (D : NoetherData X Div S HP) (hd : HermDeg HP)
    (lambda kappa boundary : MetrizedFractionalLine K)
    (W : WeierstrassNoetherInput lambda kappa boundary)
    (hMet : ArchimedeanMumfordIsometry lambda kappa boundary W.c)
    (hDeg : NoetherDegreeIdentifications D hd lambda kappa boundary) :
    12 * hd.hdeg D.lambdaOmega
      = S.pair S.omega S.omega + noetherDelta D.places :=
  (noether_identity_of_weierstrass_input D hd lambda kappa boundary W hMet hDeg).deg_eq

end ArithCoh.Faltings.NoetherModuli
