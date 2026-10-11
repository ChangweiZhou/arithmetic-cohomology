module

public import RequestProject.Archimedean.WentworthReverseAnomaly

set_option autoImplicit false

/-!
# W08 equation (5.8): reverse Stokes / Arakelov-curvature reduction

Wentworth's missed anomaly term is -1/(4*pi) times the OUTWARD
boundary normal derivative, not a negligible boundary remainder.
For each component R_t^s, write the two genuine mass integrals
  muT(t) = integral_(R_t^s) mu_t,
  muS(t) = integral_(R_t^s) mu_s,
and the actual bulk Laplacian and boundary normal flux of sigma_t^s.
The geometric (4.5) curvature identity, the conformal change formula
and Stokes give exact, pointwise identities. Only the two mass
asymptotics from (4.24)/(5.3) remain; we do NOT assume (5.8) itself.

The sums of the real-valued geometric integrals are represented by
functions below until the actual Arakelov metric / plumbing family
is constructed. This is a paper-relative implication, not a claim of
that geometric identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- The positive real genus denominator, for two positive genera. -/
theorem genusDenom_pos (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm) :
    0 < genusDenom gp gm := by
  unfold genusDenom
  exact add_pos (Nat.cast_pos.mpr hgp) (Nat.cast_pos.mpr hgm)

/-- One side of (5.8). Only exact Stokes, the conformal curvature
identity, and the mass degeneration of (5.3) enter this lemma.

By the Laplacian sign convention used in W08,
  integral_(R_t^s) Delta_s sigma_t^s dA_s =
    4*pi * ((g-1) integral mu_t - (g_s-1) integral mu_s).
For the *outward* boundary normal, Stokes says that the flux is
this bulk Laplacian integral, with NO additional sign.

The conclusion is the -g_other/g contribution of (5.8); it is
not assumed as an input. -/
theorem normal_58_from_stokes_curvature_masses
    {α : Type*} (F : Filter α)
    (gHere gOther : ℕ) (hHere : 0 < gHere) (hOther : 0 < gOther)
    (muT muHere bulkDelta outwardFlux : α → ℝ)
    (hStokes : ∀ t, outwardFlux t = bulkDelta t)
    (hCurvature : ∀ t,
      bulkDelta t = (4 * Real.pi) *
        ((((gHere + gOther : ℕ) : ℝ) - 1) * muT t -
          ((gHere : ℝ) - 1) * muHere t))
    (hMuT : Tendsto muT F
      (nhds ((gHere : ℝ) / genusDenom gHere gOther)))
    (hMuHere : Tendsto muHere F (nhds 1)) :
    Tendsto (fun t => -(1 / (4 * Real.pi) : ℝ) * outwardFlux t) F
      (nhds (-(gOther : ℝ) / genusDenom gHere gOther)) := by
  have hfour : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hden : ((gHere : ℝ) + (gOther : ℝ)) ≠ 0 :=
    (ne_of_gt (genusDenom_pos gHere gOther hHere hOther))
  have hA : Tendsto
      (fun t => (((gHere + gOther : ℕ) : ℝ) - 1) * muT t) F
      (nhds (((gHere + gOther : ℕ) : ℝ) - 1) *
        ((gHere : ℝ) / genusDenom gHere gOther)) :=
    tendsto_const_nhds.mul hMuT
  have hB : Tendsto
      (fun t => ((gHere : ℝ) - 1) * muHere t) F
      (nhds (((gHere : ℝ) - 1) * 1)) :=
    tendsto_const_nhds.mul hMuHere
  have hDiff := (hA.sub hB).neg
  have heq (t : α) :
      -(1 / (4 * Real.pi) : ℝ) * outwardFlux t =
      -(((((gHere + gOther : ℕ) : ℝ) - 1) * muT t) -
          (((gHere : ℝ) - 1) * muHere t)) := by
    rw [hStokes t, hCurvature t]
    field_simp [hfour]
    ring
  have hnormal :
      (fun t : α => -(1 / (4 * Real.pi) : ℝ) * outwardFlux t) =
      (fun t : α =>
        -(((((gHere + gOther : ℕ) : ℝ) - 1) * muT t) -
          (((gHere : ℝ) - 1) * muHere t))) := by
    funext t
    exact heq t
  have hlimit :
      -(((((gHere + gOther : ℕ) : ℝ) - 1) *
          ((gHere : ℝ) / genusDenom gHere gOther)) -
        (((gHere : ℝ) - 1) * 1)) =
        -(gOther : ℝ) / genusDenom gHere gOther := by
    unfold genusDenom
    push_cast
    field_simp [hden]
    ring
  rw [hnormal, ← hlimit]
  exact hDiff

/-- Applying (5.8) independently to both sides gives the actual -1
normal anomaly constant. The only input other than separate curvatures
and Stokes is the normalized mass convergence on each side.

This theorem can replace the old h58 hypothesis of the reverse
Lemma 5.2 producer; it does not import the forward DtN branch. -/
theorem normal_58_total_from_stokes_curvature_masses
    {α : Type*} (F : Filter α)
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (muTPlus muPlus bulkPlus fluxPlus : α → ℝ)
    (muTMinus muMinus bulkMinus fluxMinus : α → ℝ)
    (totalNormal : α → ℝ)
    (hTotal : ∀ t, totalNormal t =
      -(1 / (4 * Real.pi) : ℝ) * fluxPlus t +
      -(1 / (4 * Real.pi) : ℝ) * fluxMinus t)
    (hStokesPlus : ∀ t, fluxPlus t = bulkPlus t)
    (hCurvaturePlus : ∀ t,
      bulkPlus t = (4 * Real.pi) *
        ((((gp + gm : ℕ) : ℝ) - 1) * muTPlus t -
          ((gp : ℝ) - 1) * muPlus t))
    (hMuTPlus : Tendsto muTPlus F
      (nhds ((gp : ℝ) / genusDenom gp gm)))
    (hMuPlus : Tendsto muPlus F (nhds 1))
    (hStokesMinus : ∀ t, fluxMinus t = bulkMinus t)
    (hCurvatureMinus : ∀ t,
      bulkMinus t = (4 * Real.pi) *
        ((((gm + gp : ℕ) : ℝ) - 1) * muTMinus t -
          ((gm : ℝ) - 1) * muMinus t))
    (hMuTMinus : Tendsto muTMinus F
      (nhds ((gm : ℝ) / genusDenom gm gp)))
    (hMuMinus : Tendsto muMinus F (nhds 1)) :
    Tendsto totalNormal F (nhds (anomalyNormalConstant gp gm)) := by
  have hSidePlus := normal_58_from_stokes_curvature_masses F gp gm hgp hgm
    muTPlus muPlus bulkPlus fluxPlus
    hStokesPlus hCurvaturePlus hMuTPlus hMuPlus
  have hSideMinus := normal_58_from_stokes_curvature_masses F gm gp hgm hgp
    muTMinus muMinus bulkMinus fluxMinus
    hStokesMinus hCurvatureMinus hMuTMinus hMuMinus
  have hcomm : genusDenom gm gp = genusDenom gp gm := by
    simp only [genusDenom, add_comm]
  rw [hcomm] at hSideMinus
  have hPair := hSidePlus.add hSideMinus
  have hNormalFun : totalNormal =
      (fun t => -(1 / (4 * Real.pi) : ℝ) * fluxPlus t +
        -(1 / (4 * Real.pi) : ℝ) * fluxMinus t) := by
    funext t
    exact hTotal t
  have hLimitEq :
      -(gm : ℝ) / genusDenom gp gm +
        -(gp : ℝ) / genusDenom gp gm =
        anomalyNormalConstant gp gm := by
    unfold anomalyNormalConstant
    ring
  rw [hNormalFun, ← hLimitEq]
  exact hPair

end ArithCoh.Archimedean.WentworthReverse
