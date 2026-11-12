import FaltingsLambdaBridgeWord

/-! # λ-metric bridge (follow-up 40): the canonical fibre comparison of GAGA

Follow-up 39 left the fibre matching `FaltingsFoldFibreMatching` (item (4), `h4`) as a named
hypothesis and showed it is not a consequence of `FaltingsGagaDeltaFunctor` (the `ℂˣ`-rescaling
`FaltingsGagaDeltaFunctor.rescale`). Here we add the part of "the comparison on fibres is the
canonical analytification" that can be stated with the definitions present in the tree, and
derive from it every suffix case of `h4`:

* `foldFibreOne Γ N E hN h q`: the fibre element of the fold line `N` at `q` whose GAGA fibre
  coordinate (`eQ` of the δ-step at `q`) is `1` — exactly the element occurring in `h4`;
* **`FaltingsGagaCanonical`** = `FaltingsGagaDeltaFunctor` + the field `fibre_natural`: for
  `q ≠ p`, the fibre map at `q` of the sheaf inclusion `N(−p) ↪ N` (the existing
  `fibreCrossMap`) sends the element of GAGA coordinate `1` of `(N(−p), E − p)` to the element
  of GAGA coordinate `1` of `(N, E)`. This is naturality of the fibre comparison for the
  inclusion `N(−p) ↪ N`, a property of the analytification functor (see its docstring); it is
  Green-free and invariant under `rescale`, so it is NOT a restatement of `h4`;
* `xSigmaFibreWeight_subPt_ne`: `κ(E − p, q) = κ(E, q) / G(p, q)` for `q ≠ p` (Theorem 1 data);
* **`foldFibreMatchingAt_of_canonical`**: `fibre_natural` + this twist law of `κ` reduce
  `FoldFibreMatchingAt` (all suffixes `ps`, all `q ∉ ps`) to its base case `ps = []`, by computing
  the fold's suffix Green cores (`actualRRDistinctSuffixPointCore`, one `twistGreenCore` per point,
  `twistGreenCore_norm`);
* `FaltingsFoldFibreMatchingBase` (the base case `ps = []` of `h4`, a named Prop) and
  **`FaltingsGagaCanonical.foldFibreMatching`**: `FaltingsFoldFibreMatching` from
  `FaltingsGagaCanonical` + `FaltingsFoldFibreMatchingBase`;
* **`actualRRGreenLambdaNorm_gaga_scalar_canonical`**: the λ-metric bridge for the Theorem-1 data
  of `X_w` with the fold's Green function `G_A` (`xSigmaInsertionData … G_A`), assuming
  `FaltingsGagaCanonical` and `FaltingsFoldFibreMatchingBase` instead of `h4`.

What is NOT done (and why): the base case `FaltingsFoldFibreMatchingBase` (the fold's Green point
cores `actualRRPrimePowerTailPointCore`, `actualRRHorizontalHeadUpperCore` on the element of GAGA
coordinate `1`, at every `q`, including the support points of `E`). At `q ∈ supp E` no fibre-map
argument applies (the fibre map of `N(−q) ↪ N` at `q` is zero); one needs the canonical analytic
fibre coordinate of the base carriers — the coefficient of `z_q^{−E(q)}` (MDol's chart
`complexFibreRRChartAt q`) of a local algebraic section relative to the canonical rational
section `1` of the carrier — and it is not a definitional object of the tree (see the report in
THETA_PACKAGE_PLAN.md, follow-up 40). -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.TwistGeneration
open ArithCoh.FiniteHermitian ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge
open scoped TensorProduct

local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-! ## The twist law of the Theorem-1 fibre weight -/

namespace ArithCoh.Theta.LambdaLine

section Twist

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance faltingsLambdaCanonicalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

open Classical in
/-- **Twisting down at `p ≠ q` divides the fibre weight at `q` by `G(p, q)`**:
`κ(E − p, q) = κ(E, q) / G(p, q)` (the analytic counterpart of `twistGreenCore`). -/
theorem xSigmaFibreWeight_subPt_ne (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (hG : ∀ p q, q ≠ p → 0 < G p q) (E : ComplexFibreAnalyticDivisor C σ)
    {p q : ComplexRationalPoint C σ} (hqp : q ≠ p) :
    xSigmaFibreWeight (hSmooth := hSmooth) G (subPt E p) q =
      xSigmaFibreWeight (hSmooth := hSmooth) G E q / G p q := by
  set T : Finset (ComplexRationalPoint C σ) := insert p E.support with hT
  have hE : E.support ⊆ T := Finset.subset_insert _ _
  have hE' : (subPt E p).support ⊆ T := by
    intro y hy
    rw [Finsupp.mem_support_iff] at hy
    by_cases hyp : y = p
    · rw [hyp]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 ?_)
      simpa [subPt, Finsupp.single_apply, Ne.symm hyp] using hy
  rw [xSigmaFibreWeight_eq_of_subset G hE' q, xSigmaFibreWeight_eq_of_subset G hE q,
    subPt_apply_ne E hqp, mul_div_assoc]
  congr 1
  have hpT : p ∈ T.erase q := Finset.mem_erase.2 ⟨hqp.symm, Finset.mem_insert_self _ _⟩
  have hne : ∀ y ∈ T.erase q, G y q ≠ 0 := fun y hy =>
    (hG y q (Finset.mem_erase.1 hy).1.symm).ne'
  calc ∏ y ∈ T.erase q, G y q ^ ((subPt E p) y)
      = ∏ y ∈ T.erase q, (G y q ^ (E y) / G y q ^ ((Finsupp.single p (1 : ℤ)) y)) := by
        refine Finset.prod_congr rfl fun y hy => ?_
        rw [← zpow_sub₀ (hne y hy)]
        simp only [subPt, Finsupp.coe_sub, Pi.sub_apply]
    _ = (∏ y ∈ T.erase q, G y q ^ (E y)) /
          ∏ y ∈ T.erase q, G y q ^ ((Finsupp.single p (1 : ℤ)) y) := by
        rw [Finset.prod_div_distrib]
    _ = (∏ y ∈ T.erase q, G y q ^ (E y)) / G p q := by
        congr 1
        rw [Finset.prod_eq_single_of_mem p hpT (fun y _ hyp => by
          rw [Finsupp.single_apply, if_neg (Ne.symm hyp), zpow_zero])]
        rw [Finsupp.single_eq_same, zpow_one]

end Twist

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ## The canonical fibre comparison -/

section Canonical

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/- The instance constants of the fold's own module (as in rr/FaltingsLambdaBridgeHorizontal.lean). -/
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
variable [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData (ComplexRationalPoint C σ) AL AΩ}

variable {C σ hregular hdim} in
/-- The fibre element of the fold line `(N, E)` at `q` whose GAGA fibre coordinate (the `eQ` of
the δ-step `0 → N(−q) → N → N|_q → 0` of `Γ`) is `1`: the element occurring in `h4`
(`FoldFibreMatchingAt`). -/
abbrev foldFibreOne (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d)
    (N : (complexFibre C σ).Modules) (E : ComplexRationalPoint C σ →₀ ℤ) (hN : LocallyRankOne N)
    (h : FoldLine C hregular hdim σ N E) (q : ComplexRationalPoint C σ) :
    GeometricComplexPointFibre N q.val :=
  pointQuotientDetFibreEquiv C σ q N hN
    ((topExteriorTransport (Γ.delta N E q hN h).eQ).symm (detVector oneBasis))

/-- **GAGA with the canonical comparison on fibres** (refinement of `FaltingsGagaDeltaFunctor`).

The extra field `fibre_natural` says: for `q ≠ p`, the fibre map at `q` of the sheaf inclusion
`N(−p) ↪ N` (`fibreCrossMap`, the pull-back to the point `q` of `(insertionSequence p N).f`) sends
the element of GAGA fibre coordinate `1` of the fold line `(N(−p), E − p)` to the element of GAGA
fibre coordinate `1` of `(N, E)`.

*Why it holds classically.* The fibre comparison `eQ : N|_q ≅ ℂ` of GAGA is the analytification of
the fibre: a fibre element is the class of a local algebraic section `s` near `q`, `s^an = f · 1`
with `1` the canonical rational section of the fold line (`N^an ≅ O(E)`, `1 ↦ 1`) and `f`
meromorphic with `ord_q f ≥ −E(q)`; `eQ [s]` is the coefficient of `z_q^{−E(q)}` of `f` in MDol's
chart at `q` (this is what makes the square `eQ ∘ restr = lead ∘ e0` of `delta` hold, `lead` =
`xSigmaLead`). For `N(−p) ⊂ N` the canonical rational section is the same `1` (the fold's
twisting-down is the kernel of the restriction to `p`, generically an equality), and for `q ≠ p`
`(E − p)(q) = E(q)`; so a local section `s` of `N(−p)` at `q` and its image in `N` have the same `f`
and the same coefficient: the fibre map of the inclusion preserves the GAGA coordinate.

*Why it is not `h4`.* The field mentions no metric and no Green function; it is linear in the
fibre coordinates, hence preserved by `FaltingsGagaDeltaFunctor.rescale` (it does not fix the
normalisation `‖c‖ = 1` that `h4` fixes). In the `L`-jump case (`lead ≠ 0` at `q`) it even follows
from the `delta` squares (`sf`, `sq`) and `lead_{E,q} ∘ incL_{E,p} = lead_{E−p,q}`; in the
`Ω`-jump case (`restr = 0` on `H⁰`) it would need the naturality of the algebraic connecting map
for the morphism of point sequences at `q` induced by `N(−p) ↪ N`, which is not among the fields
of `FaltingsGagaDeltaFunctor`; it is therefore stated as a field. -/
structure FaltingsGagaCanonical (d : InsertionData (ComplexRationalPoint C σ) AL AΩ) where
  /-- The GAGA δ-functor (follow-up 39). -/
  toGaga : FaltingsGagaDeltaFunctor C hregular hdim σ d
  /-- Naturality of the fibre comparison for the inclusions `N(−p) ↪ N` at points `q ≠ p`. -/
  fibre_natural : ∀ (N : (complexFibre C σ).Modules) (E : ComplexRationalPoint C σ →₀ ℤ)
    (hN : LocallyRankOne N) (h : FoldLine C hregular hdim σ N E) (p q : ComplexRationalPoint C σ)
    (_hqp : q ≠ p) (hN' : LocallyRankOne (twistDown p.val N)),
    ActualCrossFibreCompatibility.fibreCrossMap C σ q p N
        (foldFibreOne toGaga (twistDown p.val N) (subPt E p) hN' (FoldLine.down p h) q) =
      foldFibreOne toGaga N E hN h q

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "Tail[" a "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim a ps
local notation "Pow[" p "," s "," n "]" => (actualLines% actualRRPrimePower) C hregular hdim p s n

variable {C σ hSmooth P A hConnected hregular hdim} in
/-- **Every suffix case of the fibre matching from its base case.** Under `fibre_natural` and the
twist law `κ(E − p, q) = κ(E, q) / G_A(p, q)` (`q ≠ p`), `FoldFibreMatchingAt` (all suffixes `ps`,
all `q ∉ ps`) follows from the case `ps = []`: the fold's suffix core at `q` is one
`twistGreenCore` with weight `G_A(p, q)` per point `p` of the suffix (`twistGreenCore_norm`), and
`fibre_natural` moves the element of GAGA coordinate `1` along the twist. -/
theorem foldFibreMatchingAt_of_canonical (Γc : FaltingsGagaCanonical C σ hregular hdim d)
    (hκ : ∀ (E : ComplexRationalPoint C σ →₀ ℤ) (p q : ComplexRationalPoint C σ), q ≠ p →
      d.κ (subPt E p) q = d.κ E q / GA p q)
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (E : ComplexRationalPoint C σ →₀ ℤ) (h : FoldLine C hregular hdim σ N E)
    (hbase : ∀ q : ComplexRationalPoint C σ,
      coreNorm (cN q) (foldFibreOne Γc.toGaga N E hN h q) = d.κ E q) :
    FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γc.toGaga N hN cN E h := by
  intro q ps hq
  induction ps with
  | nil => exact hbase q
  | cons p ps ih =>
    have hq' : q ∉ ps := fun hm => hq (List.mem_cons_of_mem p hm)
    have hqp : q ≠ p := fun heq => hq (List.mem_cons.mpr (Or.inl heq))
    have key := Γc.fibre_natural (iteratedKernel (complexFibreMap C σ) N ps) (listDownDiv E ps)
      (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps) (h.downList ps) p q hqp
      (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (p :: ps))
    have hcore := ActualOffSupportFibreTensor.twistGreenCore_norm C σ q p hqp
      (iteratedKernel (complexFibreMap C σ) N ps)
      (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A hConnected
        N cN ps q hq')
      (GA p q) (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q hqp)
      (foldFibreOne Γc.toGaga (twistDown p.val (iteratedKernel (complexFibreMap C σ) N ps))
        (subPt (listDownDiv E ps) p)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (p :: ps))
        (FoldLine.down p (h.downList ps)) q)
    rw [key] at hcore
    refine hcore.trans ?_
    rw [ih hq']
    exact (hκ (listDownDiv E ps) p q hqp).symm

/-- **The base case `ps = []` of the fibre matching** (`h4` at the fold lines themselves, no
suffix): the fold's Green point cores of the power tails, on the fibre element of GAGA coordinate
`1`, are the analytic weights `d.κ E q`, for every `q` (including the support of `E`). Together with
`FaltingsGagaCanonical` it gives `FaltingsFoldFibreMatching` (`FaltingsGagaCanonical.foldFibreMatching`). -/
def FaltingsFoldFibreMatchingBase (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d) : Prop :=
  (∀ (p : (actualLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
      (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
      (n : ℕ) (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E)
      (q : ComplexRationalPoint C σ),
    coreNorm (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps q)
      (foldFibreOne Γ (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E
        (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))) h q) =
      d.κ E q) ∧
  (∀ (p : (actualLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
      (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
      (n : ℕ) (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor
        ((actualLines% actualRRPrimePositive) C hregular hdim p)
        (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E)
      (q : ComplexRationalPoint C σ),
    coreNorm (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected p true a ps n q)
      (foldFibreOne Γ (complexLine C σ (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p)
          (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E
        (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
          (sheafTensor_locallyRankOne _ _
            ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps)))) h q) =
      d.κ E q)

variable {C σ hSmooth P A hConnected hregular hdim} in
/-- **`h4` from the canonical comparison and its base case.** -/
theorem FaltingsGagaCanonical.foldFibreMatching (Γc : FaltingsGagaCanonical C σ hregular hdim d)
    (hκ : ∀ (E : ComplexRationalPoint C σ →₀ ℤ) (p q : ComplexRationalPoint C σ), q ≠ p →
      d.κ (subPt E p) q = d.κ E q / GA p q)
    (hbase : FaltingsFoldFibreMatchingBase C σ hSmooth P A hConnected hregular hdim Γc.toGaga) :
    FaltingsFoldFibreMatching C σ hSmooth P A hConnected hregular hdim Γc.toGaga :=
  ⟨fun p hp a ps n E h => foldFibreMatchingAt_of_canonical Γc hκ _ _ _ E h
      (hbase.1 p hp a ps n E h),
    fun p hp a ps n E h => foldFibreMatchingAt_of_canonical Γc hκ _ _ _ E h
      (hbase.2 p hp a ps n E h)⟩

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] [IsIntegral C.X] in
/-- The twist law holds for the Theorem-1 data of `X_σ` with the fold's Green function. -/
theorem xSigmaInsertionData_κ_subPt [ConnectedSpace (ComplexRationalPoint C σ)]
    (hG : ∀ p q : ComplexRationalPoint C σ, q ≠ p → 0 < GA p q)
    (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) (GA) p)
    (E : ComplexRationalPoint C σ →₀ ℤ) (p q : ComplexRationalPoint C σ) (hqp : q ≠ p) :
    (xSigmaInsertionData C σ hSmooth (GA) hG hR).κ (subPt E p) q =
      (xSigmaInsertionData C σ hSmooth (GA) hG hR).κ E q / GA p q :=
  xSigmaFibreWeight_subPt_ne (GA) hG E hqp

end Canonical

/-! ## The bridge with the canonical comparison -/

section OnePlace

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (w : InfinitePlace K)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)]

local notation "GA" => complexFibreMultiplicativeGreen C w.embedding hSmooth (P w) (A w) (hConnected w)
/-- The Theorem-1 data of `X_w` for the fold's Green function `G_A` (no `ConnectedSpace` needed). -/
local notation "dA" => xSigmaInsertionData C w.embedding hSmooth (GA)
  (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C w.embedding hSmooth (P w) (A w) (hConnected w))
  (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C w.embedding hSmooth (P w) (A w) (hConnected w))

include hν0Hom hν0Pos in
/-- **The λ-metric bridge with the canonical GAGA comparison.** For the Theorem-1 data `dA` of
`X_w` with the fold's own Green function `G_A`, a GAGA δ-functor with the canonical fibre comparison
`Γc : FaltingsGagaCanonical` (`fibre_natural`) and the base case of the fibre matching
(`FaltingsFoldFibreMatchingBase`, `ps = []`): the FRR metric of `O(D)` at `w` is
`exp(−D_w · χ_geom(D))` times the Theorem-1 metric of `D ⊗_w ℂ`, for every Theorem-1 system `ν`
normalised at `O` by `ν0 w`. Compared with `actualRRGreenLambdaNorm_gaga_scalar`, the hypothesis
`FaltingsFoldFibreMatching` (all suffixes) is replaced by its base case. -/
theorem actualRRGreenLambdaNorm_gaga_scalar_canonical (D : (actualLines% actualRRDivisor) C)
    (Γc : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonical C w.embedding hregular hdim (dA))
    (hbase : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsFoldFibreMatchingBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim
        Γc.toGaga)
    {νs : (ComplexRationalPoint C w.embedding →₀ ℤ) → ℝ} (hνs : (dA).IsSystem νs)
    (h0 : (Γc.toGaga.gaga (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0
      FoldLine.unit).scalar (ν0 w) = νs 0) :
    (Γc.toGaga.gaga (complexLine C w.embedding ((actualLines% actualRRDivisorSheaf) C hregular hdim D))
        (actualRRDivisorAtPlace C hregular hdim w.embedding D) (foldLine_divisor D)).scalar
      (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w) =
      Real.exp (-D.2 w * actualRRGeometricEuler C hregular hdim D) *
        νs (actualRRDivisorAtPlace C hregular hdim w.embedding D) := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  exact actualRRGreenLambdaNorm_gaga_scalar C hregular hdim hSmooth P A hConnected ν0 hν0Hom
    hν0Pos w Γc.toGaga D hνs
    (Γc.foldFibreMatching
      (xSigmaInsertionData_κ_subPt C w.embedding hSmooth (P w) (A w) (hConnected w)
        (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C w.embedding hSmooth (P w) (A w) (hConnected w))
        (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C w.embedding hSmooth (P w) (A w)
          (hConnected w))) hbase) h0

end OnePlace

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Theta.LambdaLine.xSigmaFibreWeight_subPt_ne
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaCanonical
#print axioms ArithCoh.Faltings.RiemannRochConstruction.foldFibreMatchingAt_of_canonical
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaCanonical.foldFibreMatching
#print axioms ArithCoh.Faltings.RiemannRochConstruction.xSigmaInsertionData_κ_subPt
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm_gaga_scalar_canonical
