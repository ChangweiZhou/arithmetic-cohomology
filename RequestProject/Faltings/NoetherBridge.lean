import RequestProject.Faltings.Calculus.NoetherFormula

/-!
# Bridge: top-level Noether gap to Calculus Noether formula

This file connects the `hNoether` hypothesis in `NoetherToRRReverse.lean`
to the Calculus formalization of Faltings §6.

**Status**: The bridge is proved. The remaining gap is
`ArithmeticNoetherIdentity` — the paper's deep moduli/theta conclusion,
explicitly recorded as a NAMED hypothesis in
`Calculus/NoetherFormula_Lemma1.lean`.

**What `ArithmeticNoetherIdentity` requires** (Faltings 1984, §6):
1. Moduli stack of stable curves; the Riemann–Roch computation giving
   `λ(Rp_* ω_X)^{⊗12} ≅ λ(Rp_* O_X) ⊗ (⊗_j O(A_j)^{⊗c_j})`
2. Degeneration argument showing all `c_j = 1` (PROVED in Lemma1:
   `boundary_coeff_one`, `fiber_class_sq_zero`, `degen_coeffs_one`)
3. Passage from the bundle isomorphism to the degree identity via the
   Jacobian/theta coverings `Q`, `P` and Riemann–Roch Theorem 3
   (NOT proved — this is the named hypothesis)

The archimedean side (Lemma2) additionally requires the theta-metric
isometry (`ThetaComparisonFactor`, named analytic hypothesis).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

open ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : ArakelovSetup X Div}
variable {HP : HermPic} [AddCommGroup HP.L]

/-- The top-level `hNoether` follows from the Calculus Noether data plus
    the named `ArithmeticNoetherIdentity`.

    Given:
    - `D : NoetherData` (the geometric data: places, determinant lines)
    - `hd : HermDeg HP` (the hermitian degree map)
    - `hN : ArithmeticNoetherIdentity D hd` (the named §6 conclusion)

    Then setting:
    - `chiOmega := hd.hdeg D.lambdaOmega`
    - `omegaSquare := S.pair S.omega S.omega`
    - `finiteDelta := ∑ v, D.places.logQ v * D.places.singCount v`
    - `infiniteDelta := ∑ v, D.places.epsInf v * D.places.deltaInf v`

    we obtain `12 * chiOmega = omegaSquare + finiteDelta + infiniteDelta`.
-/
theorem noether_of_calculus
    (D : NoetherData X Div S HP)
    (hd : HermDeg HP)
    (hN : ArithmeticNoetherIdentity D hd) :
    12 * hd.hdeg D.lambdaOmega
      = S.pair S.omega S.omega
        + (∑ v : Fin D.places.nFin, D.places.logQ v * (D.places.singCount v : ℝ))
        + (∑ v : Fin D.places.nInf, D.places.epsInf v * D.places.deltaInf v) := by
  have h := arithmetic_noether_formula D hd hN
  -- Unfold noetherDelta into its finite + infinite parts
  unfold noetherDelta at h
  linarith

/-- The finite/infinite split of the discriminant matches the top-level
    formulation. -/
theorem noether_delta_split (P : NoetherPlaces) :
    noetherDelta P
      = (∑ v : Fin P.nFin, P.logQ v * (P.singCount v : ℝ))
        + (∑ v : Fin P.nInf, P.epsInf v * P.deltaInf v) := by
  rfl

end ArithCoh.Faltings
