import FaltingsZetaIrreducible            -- `FaltingsZetaHorizontalDegreePos` (rr/FaltingsZetaIrreducible.lean:129 at 0e6d5f1c2)
import FaltingsArakelovPrincipalPoints    -- imports FaltingsRRActualRestrictionDegree (`…PointIndexEquiv`)
import RequestProject.Deligne.FRR.A02DegreePos

/-! # Discharge of `FaltingsZetaHorizontalDegreePos` = A02 `hpos` (worker wF1)

`faltingsZetaHorizontalDegreePos_proof C hregular hdim : FaltingsZetaHorizontalDegreePos C hregular hdim`, i.e.
`∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ → 0 < RR.primeGenericDegree C hregular hdim p`.
This is also the `hpos` input of `frrA02_exists_principal` (A02 horizontal half).

Proof: `RR.primeGenericDegree_eq_unitRank` (FRR) rewrites `deg p` to the rank `r` of
`originalSupportedUnitDetData C E` (`E = RR.horizontalCartier C hregular hdim p hp`);
`actualRRRestrictionUnitPointIndexEquiv C E σ : Fin r ≃ primeHorizontalPointIndex K L` (FRR, at any
`σ = w.embedding`); `primeHorizontalPointIndex K L` is the abbreviation `MaximalSpectrum (ℂ ⊗[K] L)`, and
`ArithCoh.Deligne.FRR.frrA02_rank_pos_of_pointEquiv` (ours, compiled,
`RequestProject/Deligne/FRR/A02DegreePos.lean`) gives `0 < r` because `ℂ ⊗[K] L ≠ 0` has a maximal ideal.

UNCOMPILED here (the closure of `FaltingsZetaIrreducible` is ~2100 modules). Checked here: the core lemma
applied to FRR's exact `primeHorizontalPointIndex K L` (byte-identical copy of `FaltingsPrimeHorizontalSplit.lean`
at gifted-allen `d7331a3bd`), receipt `RECEIPT_2026-10-31_A02P_degree_pos.txt`, command 3.
If the `Field` instance on `primeHorizontalGenericField C E` is not found by unification, use the one named in
rr/FaltingsRRActualRestrictionDegree.lean:105 (`attribute [local instance]` line below).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] coordinateAlgebra
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame

theorem faltingsZetaHorizontalDegreePos_proof : FaltingsZetaHorizontalDegreePos C hregular hdim := by
  intro p hp
  haveI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  rw [RR.primeGenericDegree_eq_unitRank C hregular hdim p hp]
  let σ : K →+* ℂ := (Classical.arbitrary (InfinitePlace K)).embedding
  letI : Algebra K ℂ := σ.toAlgebra
  exact ArithCoh.Deligne.FRR.frrA02_rank_pos_of_pointEquiv K _
    (actualRRRestrictionUnitPointIndexEquiv C (RR.horizontalCartier C hregular hdim p hp) σ)

end ArithCoh.Faltings.Zeta
