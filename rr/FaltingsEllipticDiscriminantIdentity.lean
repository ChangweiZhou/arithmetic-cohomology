import RequestProject.Faltings.Elliptic.ModularDelta
import RequestProject.Deligne.FRR.E09Cusp

/-! # E09 step (1): `g₂³ − 27 g₃² = (2π)¹²·Δ(τ)` on `⟨1, τ⟩` (Deligne session, worker wF1)

Consumer-shape name: `ArithCoh.Faltings.Elliptic.FaltingsEllipticDiscriminantIdentity`,
closed by `faltingsEllipticDiscriminantIdentity_proof`.

Our side (compiled, receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_E09D_discriminant.txt`):
* `ArithCoh.Deligne.FRR.frrTauPeriodPair τ : PeriodPair` (periods `1, τ`);
* `ArithCoh.Deligne.FRR.frrTauDisc τ = g₂³ − 27 g₃²` of it, `frrDiscCusp : CuspForm Γ(1) 12`;
* `ArithCoh.Deligne.FRR.frrTauDisc_eq_of_unique Δ' hΔ huniq τ`.
Consumer side (built, RP/Faltings/Elliptic/ModularDelta.lean): `faltingsEllipticDeltaCusp`,
`faltingsEllipticDelta_tendsto_div_q`, `faltingsEllipticCuspForm_eq_smul_delta`.

Not compiled in the Deligne tree (ModularDelta lives on `claude/gifted-allen-66nogn`). It WAS compiled
(exit 0, axioms [propext, Classical.choice, Quot.sound]) in a scratch Lake project holding byte-identical
copies of ModularDelta's 6-file closure from `claude/gifted-allen-66nogn` at cbeddebc8909 plus our three
E09 modules; see the receipt's command 3. Non-`module` file; importing the `module` ModularDelta is allowed.
-/

noncomputable section
set_option autoImplicit false

open Complex Filter Topology ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups CongruenceSubgroup

namespace ArithCoh.Faltings.Elliptic

/-- **E09 step (1), consumed form**: on the lattice `⟨1, τ⟩`,
`g₂³ − 27 g₃² = (2π)¹²·Δ(τ)`, `Δ = η²⁴`. -/
def FaltingsEllipticDiscriminantIdentity : Prop :=
  ∀ τ : ℍ, (ArithCoh.Deligne.FRR.frrTauPeriodPair τ).g₂ ^ 3 -
      27 * (ArithCoh.Deligne.FRR.frrTauPeriodPair τ).g₃ ^ 2 =
    (2 * π : ℂ) ^ 12 * faltingsEllipticDelta τ

theorem faltingsEllipticDiscriminantIdentity_proof : FaltingsEllipticDiscriminantIdentity :=
  fun τ => ArithCoh.Deligne.FRR.frrTauDisc_eq_of_unique faltingsEllipticDeltaCusp
    faltingsEllipticDelta_tendsto_div_q
    (faltingsEllipticCuspForm_eq_smul_delta ArithCoh.Deligne.FRR.frrDiscCusp) τ

end ArithCoh.Faltings.Elliptic
