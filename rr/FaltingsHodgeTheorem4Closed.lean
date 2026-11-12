import FaltingsPrincipalIsoGerm
import FaltingsSingularFibresFinite
import FaltingsHodgeIndexSignature
import FaltingsRRCorollaryClosed

/-! # Theorem 4 (last assertion, (d)) and Theorem 5(a) with the M5b and fibre inputs discharged

Small closers (roadmap rev 8 recount):

* `faltingsModuli_horizontalBalance_unconditional`: `ArakelovPrincipalHorizontalBalance` for every
  rational function `f` on a moduli surface, at every normalization — from the unconditional M5b
  `arakelovPrincipal_pair_eq_zero_unconditional` (rr/FaltingsPrincipalIsoGerm.lean) and the explicit
  row `arakelovPrincipal_pair_finitePrime`.
* `faltingsHodge_index_nonpos_closed`: the last assertion of Theorem 4 (`FaltingsHodgeIndexNonpos`)
  with the ACTUAL fibres and the vertical split discharged (`faltingsHodgeVerticalSplit_actual`
  with `faltingsHodgeAlmostAllIrreducible`); remaining inputs: the theta data `T` and H05, H06, H07.
* `faltingsHodge_theorem4d_closed`: Theorem 4(d) without `hM5b` and without the finite set `S`
  (it is produced by `faltingsHodgeAlmostAllIrreducible`; the signature count refers to it).
* `faltingsTheorem5a_closed_balance`: `faltingsTheorem5a_closed` without `hM5b`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsHodgeT4ClosedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding
local instance faltingsHodgeT4ClosedMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  borel (ComplexRationalPoint X.C₀ w.embedding)

/-- **M5b in its FRR form, unconditionally**: the horizontal balance of every principal divisor. -/
theorem faltingsModuli_horizontalBalance_unconditional (f : X.C₀.X.functionFieldˣ) :
    RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected f := by
  intro p _
  have h := arakelovPrincipal_pair_eq_zero_unconditional X.C X.regular X.dim X.smooth
    (N.P K X) (N.A K X) X.connected
    (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
    f (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
  rw [RR.arakelovPrincipal_pair_finitePrime] at h
  exact h

/-- **Theorem 4, last assertion** (p. 408): `( , )` is negative semi-definite on divisors
perpendicular to a fibre, with the actual fibres and the vertical split proved. Remaining inputs:
the theta data `T` with H05 (section of the Picard variety), H06 (Theorem 1 in family form),
H07 (Néron–Tate). -/
theorem faltingsHodge_index_nonpos_closed (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) :
    FaltingsHodgeIndexNonpos N X :=
  faltingsHodge_index_nonpos N X (faltingsHodgeActualFibre X)
    (faltingsHodgeVerticalSplit_actual N X (faltingsHodgeAlmostAllIrreducible X)) T h05 h06 h07

/-- **Theorem 4(d)** (p. 408) with M5b and the finite set of reducible fibres discharged: one plus
sign, and exactly `faltingsHodgeMinusCount` minus signs for the finite set `S` of places with
reducible fibre (produced, not assumed). Remaining inputs: `T`, H05, H06, H07, H12 (Mordell–Weil). -/
theorem faltingsHodge_theorem4d_closed (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (h12 : FaltingsHodgeMordellWeil N X) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
        (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) ∧
      ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
        ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
          (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
            (faltingsModuliPairing N X).pair x y ^ 2) ∧
      (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
        FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
      ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) →
          RR.Divisor X.C₀,
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨S, hS⟩ := faltingsHodgeAlmostAllIrreducible X
  exact ⟨S, hS, faltingsHodge_theorem4d N X hg hgen T h05 h06 h07 h12
    (fun f => faltingsModuli_horizontalBalance_unconditional N X f) S hS⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem 5(a)** (p. 410), `faltingsTheorem5a_closed` without `hM5b` (proved:
`faltingsModuli_horizontalBalance_unconditional`). -/
theorem faltingsTheorem5a_closed_balance (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (hgw : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]
    (Γb : FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (N.A K X) X.geomIrred)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor X.C₀ w.embedding → ℝ),
      (xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w) (N.A K X w)
        (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).IsSystem ν →
      ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor X.C₀ w.embedding,
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w)
          (N.A K X w) (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth
            X.geomIrred)).L E) = 0 →
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w)
          (N.A K X w) (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth
            X.geomIrred)).Ω E) = 0 → c ≤ ν E)
    (w₀ : InfinitePlace K) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) :=
  faltingsTheorem5a_closed N X hg hmin hgen slot hBC hX'
    (fun f => faltingsModuli_horizontalBalance_unconditional N X f) hμ1 hgw Γb hdict hreal
    hlowSys w₀

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.HodgeIndex.faltingsModuli_horizontalBalance_unconditional
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_index_nonpos_closed
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_theorem4d_closed
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_closed_balance
