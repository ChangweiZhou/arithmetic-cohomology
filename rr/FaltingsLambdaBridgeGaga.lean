import FaltingsLambdaBridgeAssembly
import FaltingsIfaceLambdaMetric

/-! # λ-metric bridge (follow-up 39): the classical GAGA citation as ONE structure

The previous bridge files (rr/FaltingsLambdaBridgeStep.lean, …Down.lean, …Assembly.lean) used three
separate hypotheses besides `GagaAt`: the point-step data `PointGagaStep` / `GagaStepData`, the
naturality `hT` of the comparisons for the fold's transports, and the fibre matching `h4`. Here the
first two (and the comparisons themselves) are packaged as the fields of one structure,

* **`FaltingsGagaDeltaFunctor`** — *GAGA for the line bundles of the fold on `X_σ`, as an
  isomorphism of δ-functors compatible with Serre duality*:
  - `gaga N E h` : `H⁰(X_σ, N) ≃ L(E)` and `H¹(X_σ, N) ≃ Ω(E)^∨` (GAGA in degree 0, GAGA + Serre
    duality in degree 1) for every fold line `N` with analytic divisor `E` (`FoldLine`);
  - `natural₀`, `natural₁` : functoriality in the fold's sheaf maps (`FoldSheafMap`: unitors,
    associators, the vertical cons isomorphisms, `I_E ⊗ M ≅ M(−E)`, the arithmetic-to-complex kernel
    maps, the ordered kernel isomorphisms, the positive cancellations); these maps are compatible with
    the canonical rational sections, so their analytic counterpart is the identity of `L(E)`, `Ω(E)^∨`;
  - `delta` : for every point sequence `0 → N(−p) → N → N|_p → 0` of a fold line, the step data
    (`PointGagaStep`: naturality for the inclusions and the restriction, and the algebraic connecting
    map going to `c ↦ c·res` — compatibility of GAGA with δ and with Serre duality).

The index `FoldLine` is the relation "the fold line `N` has analytic divisor `E`": generated from
`(O_{X_σ}, 0)` by the point twists `N ↦ N(−p)` (both directions) and by the fold's sheaf maps (both
directions). It is NOT "all line bundles with all divisors": `GagaAt E (H⁰ N) (H¹ N)` exists only when
`N^an ≅ O(E)`, and naturality for *every* sheaf isomorphism is contradictory (`c · id`, `c ≠ 1`).
Classically the structure exists: GAGA (Serre 1956) gives the comparison of δ-functors
`H^i(X_σ, ·) ≅ H^i(X_σ^an, (·)^an)`; Serre duality identifies `H¹(O(E)^an)` with `Ω(E)^∨`; and the
fold lines carry the canonical rational section `1` (all fold maps are multiplication maps of
fractional ideals, the vertical isomorphism is the adjunction mate of the inclusion), which fixes
`N^an ≅ O(E)` compatibly with every `FoldSheafMap`.

The fibre matching `h4` is NOT a field: it is not a consequence of GAGA functoriality (see
`FaltingsGagaDeltaFunctor.rescale` in rr/FaltingsLambdaBridgeWord.lean: multiplying every
comparison by one `c ∈ ℂˣ` gives another `FaltingsGagaDeltaFunctor`, under which the left side of
`h4` is multiplied by `‖c‖⁻¹` while the right side is unchanged). It is the separate named
hypothesis `FaltingsFoldFibreMatching` (rr/FaltingsLambdaBridgeWord.lean).

Generic lemmas here: `scalar_congr` (divisor equations), `scalar_cast` (the fold's carrier casts),
`scalar_iso` (pull back along `determinantEquiv` of a fold isomorphism), `chi_transport` (the
δ-functor naturality gives the `hT` of the previous files), `FoldLine.downList`/`upList`. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.OrderedFamily ArithCoh.TwistGeneration
open ArithCoh.FiniteHermitian ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge
open scoped TensorProduct

local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-! ## Generic: transports of GAGA comparisons -/

namespace ArithCoh.Theta.LambdaLine.InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] {d : ArithCoh.Theta.LambdaLine.InsertionData X AL AΩ}
  {E : X →₀ ℤ} {H0 H1 H0' H1' : Type*} [AddCommGroup H0] [Module ℂ H0]
  [AddCommGroup H1] [Module ℂ H1] [AddCommGroup H0'] [Module ℂ H0']
  [AddCommGroup H1'] [Module ℂ H1']

/-- **Naturality of the comparisons ⇒ the `hT` of the transport lemmas.** If the cohomology
isomorphisms `t0`, `t1` are compatible with the GAGA comparisons, the exterior transport intertwines
the induced determinant-line comparisons. -/
theorem GagaAt.chi_transport (c : d.GagaAt E H0 H1) (c' : d.GagaAt E H0' H1')
    (t0 : H0 ≃ₗ[ℂ] H0') (t1 : H1 ≃ₗ[ℂ] H1') (h0 : t0.trans c'.e0 = c.e0)
    (h1 : t1.trans c'.e1 = c.e1) (x : CohomologyLine H0 H1) :
    c'.chi (cohomologyExteriorTransport t0 t1 x) = c.chi x := by
  unfold GagaAt.chi
  rw [← h0, ← h1, ArithCoh.Faltings.LambdaWord.faltingsLambda_cohomologyExteriorTransport_trans]
  rfl

end ArithCoh.Theta.LambdaLine.InsertionData

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)
/- The instance constants of the fold's own module (rr/FaltingsRRActualFiniteSignedHorizontalNorm.lean),
so that the determinant lines here and in the fold carry syntactically the same `HasExt` proofs. -/
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm

local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)

/-- **The fold's sheaf maps** on `X_σ` (the complex pullbacks of the maps along which the fold
`actualRRFiniteSignedNormList` transports its norms). Each is compatible with the canonical rational
sections of its source and target. -/
inductive FoldSheafMap : {N N' : (complexFibre C σ).Modules} → (N ⟶ N') → Prop
  /-- Left unitors `O ⊗ M ≅ M` (power tails `n = 0`). -/
  | unitor (M : C.X.Modules) : FoldSheafMap ((PB).map (sheafTensorLeftUnitIso M).hom)
  /-- Associators `(F ⊗ G) ⊗ H ≅ F ⊗ (G ⊗ H)` (power tails `n + 1`). -/
  | assoc (F G H : C.X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
      (hH : LocallyRankOne H) :
      FoldSheafMap ((PB).map
        (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso F G H hF hG hH).hom)
  /-- The vertical cons isomorphisms `O(d_V·V) ⊗ T ≅ T` on `X_σ`. -/
  | vertical (d : (actualLines% actualRRPrime) C →₀ ℤ) (p : (actualLines% actualRRPrime) C)
      (hp : (C.f p.1).asIdeal ≠ ⊥) (ps : List ((actualLines% actualRRPrime) C)) :
      FoldSheafMap ((verticalHead% actualRRFiniteSheafList_vertical_consPullbackIso)
        C hregular hdim σ d p hp ps).hom
  /-- `I_E ⊗ M ≅ M(−E)`. -/
  | idealTensor (E : RelEffCartierDivisor C.f) (M : C.X.Modules) (hM : LocallyRankOne M) :
      FoldSheafMap ((PB).map (twistDownIdealTensorIso E.ι M hM).hom)
  /-- The arithmetic-to-complex kernel maps `M(−E) ⊗ ℂ → (M ⊗ ℂ)(−E_σ)`. -/
  | kernel (E : RelEffCartierDivisor C.f) (M : C.X.Modules) :
      FoldSheafMap (arithmeticOriginalKernelSheafMap C σ E M)
  /-- The ordered kernel isomorphisms `N(−Σ_{x ∈ E(ℂ)} x) ≅ N(−E_σ)`. -/
  | ordered (E : RelEffCartierDivisor C.f) [IsIntegral E.D] (N : (complexFibre C σ).Modules) :
      FoldSheafMap (primeHorizontalOrderedKernelIso C E σ N).hom
  /-- The positive cancellations `(P_p ⊗ M)(−E_p) ≅ M`. -/
  | cancel (p : (actualLines% actualRRPrime) C) (M : C.X.Modules) (hM : LocallyRankOne M) :
      FoldSheafMap ((PB).map
        ((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM).hom)

/-- **The fold lines and their analytic divisors**: `FoldLine N E` says that the line `N` on `X_σ`
is reached from `(O, 0)` by point twists and fold sheaf maps, with analytic divisor `E`. -/
inductive FoldLine : (complexFibre C σ).Modules → (ComplexRationalPoint C σ →₀ ℤ) → Prop
  | unit : FoldLine (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) 0
  | down {N : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ}
      (p : ComplexRationalPoint C σ) : FoldLine N E → FoldLine (twistDown p.val N) (subPt E p)
  | up {N : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ}
      (p : ComplexRationalPoint C σ) : FoldLine (twistDown p.val N) (subPt E p) → FoldLine N E
  | map {N N' : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ} (f : N ⟶ N') :
      FoldSheafMap C hregular hdim σ f → FoldLine N E → FoldLine N' E
  | comap {N N' : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ} (f : N ⟶ N') :
      FoldSheafMap C hregular hdim σ f → FoldLine N' E → FoldLine N E

variable {C hregular hdim σ}

theorem FoldLine.congr {N : (complexFibre C σ).Modules} {E E' : ComplexRationalPoint C σ →₀ ℤ}
    (h : FoldLine C hregular hdim σ N E) (hE : E = E') : FoldLine C hregular hdim σ N E' :=
  hE ▸ h

/-- Removing the points of a list (the ordered kernel). -/
theorem FoldLine.downList {N : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ}
    (h : FoldLine C hregular hdim σ N E) :
    ∀ ps : List (ComplexRationalPoint C σ),
      FoldLine C hregular hdim σ (iteratedKernel (complexFibreMap C σ) N ps) (listDownDiv E ps)
  | [] => h
  | p :: ps => FoldLine.down p (h.downList ps)

/-- Inserting the points of a list back. -/
theorem FoldLine.upList {N : (complexFibre C σ).Modules} {E : ComplexRationalPoint C σ →₀ ℤ} :
    ∀ ps : List (ComplexRationalPoint C σ),
      FoldLine C hregular hdim σ (iteratedKernel (complexFibreMap C σ) N ps) (listDownDiv E ps) →
      FoldLine C hregular hdim σ N E
  | [], h => h
  | p :: ps, h => FoldLine.upList ps (FoldLine.up p h)

variable (C hregular hdim σ)

/-- **GAGA for the fold's line bundles on `X_σ`, as an isomorphism of δ-functors compatible with
Serre duality** (the one classical citation of the λ-metric bridge; Serre, GAGA 1956, and Serre
duality on the compact Riemann surface `X_σ`).

* `gaga N E h`: for every fold line `N` with analytic divisor `E`, the comparison
  `H⁰(X_σ, N) ≃ L(E)` (GAGA) and `H¹(X_σ, N) ≃ Ω(E)^∨` (GAGA + Serre duality);
* `natural₀`, `natural₁`: the comparisons are natural for the fold's sheaf maps (whose analytic
  counterparts are the identities of `L(E)`, `Ω(E)^∨`);
* `delta`: for each point sequence `0 → N(−p) → N → N|_p → 0` the comparisons commute with the
  inclusions, the restriction to the fibre (a coordinate `eQ` on `H⁰(N|_p)`), and the connecting map,
  which goes to `c ↦ c · res` (δ-functor + Serre duality; `PointGagaStep`).

No field fixes how the fold's Green metrics read in these coordinates (see the module doc). -/
structure FaltingsGagaDeltaFunctor {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL]
    [AddCommGroup AΩ] [Module ℂ AΩ] (d : InsertionData (ComplexRationalPoint C σ) AL AΩ) where
  gaga : ∀ (N : (complexFibre C σ).Modules) (E : ComplexRationalPoint C σ →₀ ℤ),
    FoldLine C hregular hdim σ N E → d.GagaAt E (pointH C σ N 0) (pointH C σ N 1)
  natural₀ : ∀ {N N' : (complexFibre C σ).Modules} (f : N ⟶ N'),
    FoldSheafMap C hregular hdim σ f → ∀ (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E),
      (gaga N' E h').e0.toLinearMap ∘ₗ cohomologyLinearMap (φ) f 0 = (gaga N E h).e0.toLinearMap
  natural₁ : ∀ {N N' : (complexFibre C σ).Modules} (f : N ⟶ N'),
    FoldSheafMap C hregular hdim σ f → ∀ (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E),
      (gaga N' E h').e1.toLinearMap ∘ₗ cohomologyLinearMap (φ) f 1 = (gaga N E h).e1.toLinearMap
  delta : ∀ (N : (complexFibre C σ).Modules) (E : ComplexRationalPoint C σ →₀ ℤ)
    (p : ComplexRationalPoint C σ) (hN : LocallyRankOne N) (h : FoldLine C hregular hdim σ N E),
    InsertionData.PointGagaStep E p N hN (gaga N E h) (gaga _ _ (FoldLine.down p h))

namespace FaltingsGagaDeltaFunctor

variable {C hregular hdim σ}
variable {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData (ComplexRationalPoint C σ) AL AΩ}
  (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d)

/-- The scalar only depends on the divisor up to equality. -/
theorem scalar_congr {N : (complexFibre C σ).Modules} {E E' : ComplexRationalPoint C σ →₀ ℤ}
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N E') (hE : E = E')
    (η : pointLambda C σ N → ℝ) :
    (Γ.gaga N E h).scalar η = (Γ.gaga N E' h').scalar η := by
  subst hE
  rfl

/-- **The fold's carrier casts preserve the GAGA scalar.** -/
theorem scalar_cast {α : Sort*} (G : α → (complexFibre C σ).Modules) {a b : α} (hab : a = b)
    {E : ComplexRationalPoint C σ →₀ ℤ} (ha : FoldLine C hregular hdim σ (G a) E)
    (hb : FoldLine C hregular hdim σ (G b) E)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (G b)) :
    (Γ.gaga (G a) E ha).scalar
        ((congrArg (fun x => FiniteSignedNormCore.actualRRNormPacket C σ (G x)) hab).mpr η).val =
      (Γ.gaga (G b) E hb).scalar η.val := by
  subst hab
  rfl

/-- The same along a heterogeneous equality of norm packets (the fold's `mpr` casts). -/
theorem scalar_heq {α : Sort*} (G : α → (complexFibre C σ).Modules) {a b : α} (hab : a = b)
    {E : ComplexRationalPoint C σ →₀ ℤ} (ha : FoldLine C hregular hdim σ (G a) E)
    (hb : FoldLine C hregular hdim σ (G b) E)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (G a))
    (η' : FiniteSignedNormCore.actualRRNormPacket C σ (G b)) (h : HEq η η') :
    (Γ.gaga (G a) E ha).scalar η.val = (Γ.gaga (G b) E hb).scalar η'.val := by
  subst hab
  cases h
  rfl

/-- Degree-`j` naturality for a fold isomorphism, as an equation of linear equivalences. -/
theorem e0_iso {N N' : (complexFibre C σ).Modules} (s : N ≅ N')
    (hs : FoldSheafMap C hregular hdim σ s.hom) (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E) :
    (ActualSwapCohomology.cohomologyEquiv (φ) s 0).trans (Γ.gaga N' E h').e0 =
      (Γ.gaga N E h).e0 :=
  LinearEquiv.toLinearMap_injective (Γ.natural₀ s.hom hs E h h')

theorem e1_iso {N N' : (complexFibre C σ).Modules} (s : N ≅ N')
    (hs : FoldSheafMap C hregular hdim σ s.hom) (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E) :
    (ActualSwapCohomology.cohomologyEquiv (φ) s 1).trans (Γ.gaga N' E h').e1 =
      (Γ.gaga N E h).e1 :=
  LinearEquiv.toLinearMap_injective (Γ.natural₁ s.hom hs E h h')

/-- **Pull back along a fold isomorphism** (`determinantEquiv`): the GAGA scalar is unchanged. -/
theorem scalar_iso {N N' : (complexFibre C σ).Modules} (s : N ≅ N')
    (hs : FoldSheafMap C hregular hdim σ s.hom) (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E)
    (η : pointLambda C σ N' → ℝ) :
    (Γ.gaga N E h).scalar (fun x => η (ActualSwapCohomology.determinantEquiv (φ) s x)) =
      (Γ.gaga N' E h').scalar η :=
  InsertionData.GagaAt.scalar_determinantEquiv (φ) s _ _ (Γ.e0_iso s hs E h h')
    (Γ.e1_iso s hs E h h') η

/-- `scalar_iso` for a norm given pointwise as the pull-back (keeps carriers syntactic). -/
theorem scalar_iso' {N N' : (complexFibre C σ).Modules} (s : N ≅ N')
    (hs : FoldSheafMap C hregular hdim σ s.hom) (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E)
    (η : pointLambda C σ N' → ℝ) (f : pointLambda C σ N → ℝ)
    (hf : ∀ x, f x = η (ActualSwapCohomology.determinantEquiv (φ) s x)) :
    (Γ.gaga N E h).scalar f = (Γ.gaga N' E h').scalar η := by
  have hfe : f = fun x => η (ActualSwapCohomology.determinantEquiv (φ) s x) := funext hf
  subst hfe
  exact Γ.scalar_iso s hs E h h' η

/-- `chi`-compatibility for `determinantEquiv` of a fold isomorphism. -/
theorem chi_iso {N N' : (complexFibre C σ).Modules} (s : N ≅ N')
    (hs : FoldSheafMap C hregular hdim σ s.hom) (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ N E) (h' : FoldLine C hregular hdim σ N' E)
    (x : pointLambda C σ N) :
    (Γ.gaga N' E h').chi (ActualSwapCohomology.determinantEquiv (φ) s x) = (Γ.gaga N E h).chi x := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv]
  exact InsertionData.GagaAt.chi_transport _ _ _ _ (Γ.e0_iso s hs E h h') (Γ.e1_iso s hs E h h') x

end FaltingsGagaDeltaFunctor

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Theta.LambdaLine.InsertionData.GagaAt.chi_transport
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FoldLine.downList
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FoldLine.upList
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.scalar_cast
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.scalar_iso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.chi_iso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.scalar_heq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.scalar_iso'
