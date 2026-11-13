import FaltingsRRBaseChange
import RequestProject.Deligne.FRR.CoverProjection
import RequestProject.Deligne.FRR.FiniteModuleBaseChange

/-! Consumer adapter, compiled in this tree as rr/FaltingsRRBaseChangeFinrank.lean (copied from
`docs/consumer_patches/FaltingsRRBaseChangeFinrank.lean` at 5e9a5b337; the only fix is the added
`open scoped Classical`, needed for the normed-group instance on `mixedEmbedding.mixedSpace`, as
in rr/FaltingsRRBaseChange.lean). Originally written for FRR branch
`claude/gifted-allen-66nogn` (lane F/Z), rows A05, X03, Z17.
Producer: `codex/mumford-branch`, RequestProject/Deligne/FRR/*.lean (receipt
verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3A_basechange_cover.txt).

1. `actualRRBaseChangeDegree K K' = finrank K K'`. rr/FaltingsRRBaseChange.lean says this is
   "not proved here".
2. `actualRRHaarChi_baseChange_rankOne_finrank`: X03 in rank one with `[K' : K] = finrank K K'`.
3. Z17 `hProjection` for `theorem9b_fixedResidueDegree_of_divisor_lifts` (FC/DivisorZetaCoverPushforward):
   `exact ArithCoh.Deligne.FRR.cover_hProjection exceptional baseHeight coverHeight lift μ kE kE'
      restr restr' hbase hcover hpull hμ`, with `μ : ℕ` cast to `ℝ`.
   The inputs `hbase`, `hcover`, `hpull` are the restriction of `L` (resp. `L' = φ^*L`) to
   `E` (resp. `E'`) as an Arakelov divisor on `Spec O_{k(E)}`. They are NOT yet produced by the
   FRR tree; see docs/FALTINGS_FRR_ROWS.md § Z17.

NOTE on `ActualRRIntersectionBaseChange` / `ActualRRHaarChiBaseChange` (same file): as stated, they
quantify over ARBITRARY `pair`, `pair'` (resp. `chi`, `chi'`) and are therefore FALSE. Take
`K' = K`, `C' = C`, `π = 𝟙`, `pb = id`, `pair = 1`, `pair' = 0`: both premises hold, and the
conclusion `0 = 1` fails. They have no consumers. They need restating at
`pair := actualRRIntersection …` before any proof is possible.
DONE in rr/FaltingsRRBaseChange.lean: the false versions are now `…_free_FALSE` (with Lean
counterexamples), and `ActualRRIntersectionBaseChange` / `ActualRRHaarChiBaseChange` are stated at
`actualRRIntersection` / `actualRRGreenHaarChi` with explicit base-change and archimedean data.
-/

open scoped Classical

namespace ArithCoh.Faltings.RR

section
variable (K K' : Type*) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

attribute [local instance] FractionRing.liftAlgebra

theorem actualRRBaseChangeDegree_eq_finrank :
    actualRRBaseChangeDegree K K' = Module.finrank K K' := by
  unfold actualRRBaseChangeDegree
  exact ArithCoh.Deligne.FRR.finrank_fractionRing_ringOfIntegers
end

open NumberField in
theorem actualRRHaarChi_baseChange_rankOne_finrank {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (c : ℝ)
    (hc : 0 < c) :
    actualRRHaarChi K'
        (actualRRIdealRealization (actualRRIdealUnit (J.map (algebraMap (𝓞 K) (𝓞 K')))
          (actualRRIdeal_map_ne_bot J hJ)))
        (ENNReal.ofReal (c ^ Module.finrank K K') • actualRRMixedHaar K') =
      (Module.finrank K K' : ℝ) *
        actualRRHaarChi K (actualRRIdealRealization (actualRRIdealUnit J hJ))
          (ENNReal.ofReal c • actualRRMixedHaar K) := by
  have h := actualRRHaarChi_baseChange_rankOne (K' := K') J hJ c hc
  rwa [actualRRBaseChangeDegree_eq_finrank] at h

end ArithCoh.Faltings.RR
