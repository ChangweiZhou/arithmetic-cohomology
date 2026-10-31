import FaltingsLambdaXSigmaGreen
import FaltingsRRActualSignedDivisorLines
import FaltingsPrimeHorizontalOrderedKernel

/-! # The algebraic FRR λ-fold versus the Theorem-1 system on `X_w`: the restriction mechanism

## The precise mismatch (why this is not a clean restriction in the present tree)

The FRR norm `actualRRGreenLambdaNorm C … D w` (rr/FaltingsRRActualNumericalInfinity.lean) is
`exp(−D_w · χ_geom) · actualRRFiniteSignedNorm … D.1`, and `actualRRFiniteSignedNorm` folds
`ν0` along `d.support.toList`: vertical primes by `actualRRPullNorm` along a canonical
pullback iso (an isometric transport, no scalar at all), horizontal primes by
`actualRRHorizontalPowerTailNorm`, i.e. `n` times the ordered point insertion through
`iteratedKernel` along `primeHorizontalOrderedPoints C E w` with the Green point-fibre cores.
Each single-point step is `pointUpNorm`/`pointDownNorm`, for which the *algebraic* insertion
isomorphism `complexPointGeometricInsertion` is an isometry **by construction**
(`pointUpNormWithCoordinate_isometry`). So on the algebraic side (ii) holds definitionally.

The Theorem-1 system (`IsSystem` for `xSigmaGreenInsertionData`) is a different object:
* its "metric on `λ(D)`" is one real number `ν D`, read against `volAbs` of families in MDol's
  chart-function spaces `L(D) = complexFibreAnalyticLSubmodule`, `Ω(D) =
  complexFibreAnalyticOmegaSubmodule` (submodules of `I → ℂ → ℂ`), with the insertion maps
  `xSigmaIncL/xSigmaLead/xSigmaIncΩ/xSigmaRes` and the fibre weight `xSigmaFibreWeight`;
* the fold lives on `pointLambda C w (complexLine C w O(D)) = Λ H⁰ ⊗ (Λ H¹)^∨` of the
  *algebraic* (Ext) cohomology of the complex fibre scheme.

To compare the two one needs, for every analytic divisor `E` occurring in the fold chain,
1. **GAGA in degree 0** for `O(E)`: the actual map `H⁰(X_w, O(E)) → L(E)` (algebraic sections
   read in MDol's charts) is a linear iso. In the tree only injectivity of the degree-0
   comparison into *holomorphic sheaf* cohomology is proved
   (RequestProject/Archimedean/ComplexFibreAlgebraicAnalyticH0.lean); surjectivity is a named
   hypothesis (`GagaComparisonData`, `GagaFiniteRankBridge`), and the identification of
   holomorphic sheaf sections of `O(E)^an` with MDol's chart-function `L(E)` is not built;
2. **GAGA + Serre in degree 1**: `H¹(X_w, O(E)) ≅ Ω(E)^∨`; even for `E = 0` this is the named
   Prop `ArakelovGagaH1Unit` (rr/FaltingsArakelovAdmissibleOmegaGaga.lean), and for general `E`
   only conditional producers exist (RequestProject/Faltings/Calculus/
   Theorem1ActualAnalyticSerreGaga.lean, four named geometric gates);
3. **naturality** of 1–2 for the point-insertion sequence `0 → O(E−P) → O(E) → O(E)[P] → 0`
   (algebraic snake/connecting map ↔ `xSigmaLead`, `xSigmaRes`);
4. **fibre matching**: the Green point-fibre core of the fold at `P` gives the fibre element of
   leading coefficient `1` the norm `xSigmaFibreWeight G_A E P` (same `G_A`: the fold and
   `xSigmaGreenInsertionData` are both built from `complexFibreMultiplicativeGreen C w … P A`).

With 1–4 the transported fold scalar `μ E` satisfies `IsoAt E P (μ E) (μ (E − P))` at every
step of the fold, and `μ 0 = ν 0` is the normalization (`ν0` resp. `ν 0` are both free; at
`ν0 = faltingsLambdaNu0` this is a choice of `ν 0`). The **restricted uniqueness** needed then
is NOT the global `IsSystem.unique` (the fold is only defined on divisors `D ⊗_w ℂ` coming from
arithmetic divisors, and its intermediate divisors are partial Galois orbits): it is the chain
argument below, which is proved here in general.

## What is proved here

* `InsertionData.FoldReach d μ`: divisors reachable from `0` by single-point insertion steps
  (up or down) along which the partial family `μ` satisfies Theorem 1 (iii) (`IsoAt`);
* **`InsertionData.FoldReach.eq_mul`** (restricted uniqueness): if `ν` is a Theorem-1 system and
  `μ 0 = c · ν 0`, then `μ D = c · ν D` on every reachable `D`; `FoldReach.eq` for `c = 1`;
* `InsertionData.ChainIso`, **`FoldReach.up_list`**, **`FoldReach.down_list`**: inserting an
  ordered list of points one at a time (exactly the shape of the fold's `iteratedKernel` step
  along `primeHorizontalOrderedPoints`, positive resp. negative coefficient);
* `InsertionData.FoldReach.isSystem_of_forall`: a family reachable everywhere is a system;
* **`xSigmaArakelov_foldReach_eq_system`** (at `G_{μ_Ar}`, `g ≥ 1`): for any `μ 0 > 0` the
  Theorem-1 system `ν` with `ν 0 = μ 0` exists, and `μ = ν` on every fold-reachable divisor;
* concrete divisor restriction: `actualRRPrimeComplexPoints` (the complex points of a prime at
  `w`; empty for vertical primes, which contribute only the transport isometry) and
  `actualRRDivisorAtPlace` (`D ↦ D ⊗_w ℂ`; the archimedean coefficients `D.2` do not enter —
  they are the separate scalar `exp(−D_w χ)`).

## What is open (not proved, not assumed anywhere in this file)

Items 1–4 above for general `E`. Consequently the consumers `FaltingsT1NNormIdentity`
(rr/FaltingsLambdaT1N.lean; additionally needs `ν(K)` from the Faltings normalization of
`λ(Ω¹)`, which `IsSystem` does not contain — its `ν 0` is free — and the genus-one Green /
discriminant computation) and `hmap` of `frrR08_volume_ge_of_map` (rr/FaltingsR08Corollary.lean;
additionally the frame Jacobian of the λ-density and `H¹ = 0`) are **not** discharged; no
restatement of them is given, since any such restatement would only rename items 1–4.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta.LambdaLine
open scoped Classical

namespace ArithCoh.Theta.LambdaLine

/-- The divisor `Σ_{x ∈ ps} [x]` of an ordered list of points. -/
def pointsDivisor {X : Type*} (ps : List X) : X →₀ ℤ :=
  (ps.map fun x => Finsupp.single x (1 : ℤ)).sum

@[simp] theorem pointsDivisor_nil {X : Type*} : pointsDivisor ([] : List X) = 0 := rfl

theorem pointsDivisor_cons {X : Type*} (x : X) (ps : List X) :
    pointsDivisor (x :: ps) = Finsupp.single x 1 + pointsDivisor ps := by
  simp [pointsDivisor]

namespace InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] (d : InsertionData X AL AΩ)

/-- Divisors reachable from `0` by single-point insertion steps, up (`D − P ↦ D`) or down
(`D ↦ D − P`), along which `μ` satisfies Theorem 1 (iii) at `(D, P)`. -/
inductive FoldReach (μ : (X →₀ ℤ) → ℝ) : (X →₀ ℤ) → Prop
  | base : FoldReach μ 0
  | up {D : X →₀ ℤ} {P : X} : FoldReach μ (subPt D P) → d.IsoAt D P (μ D) (μ (subPt D P)) →
      FoldReach μ D
  | down {D : X →₀ ℤ} {P : X} : FoldReach μ D → d.IsoAt D P (μ D) (μ (subPt D P)) →
      FoldReach μ (subPt D P)

variable {d}

/-- **Restricted uniqueness (the insertion-chain argument).** A partial family `μ` that satisfies
(iii) along the chain reaching `D` agrees at `D` with any Theorem-1 system, up to the factor
fixed at `λ(O)`. -/
theorem FoldReach.eq_mul {μ ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) {c : ℝ}
    (h0 : μ 0 = c * ν 0) {D : X →₀ ℤ} (hD : d.FoldReach μ D) : μ D = c * ν D := by
  induction hD with
  | base => exact h0
  | @up D P _ hiso ih =>
    rw [(d.isoAt_iff D P _ _).1 hiso, ih, hν.step D P]
    ring
  | @down D P _ hiso ih =>
    have h1 := (d.isoAt_iff D P _ _).1 hiso
    have h2 := hν.step D P
    have hf := (d.insFactor_pos D P).ne'
    rw [ih, h2] at h1
    have : d.insFactor D P * μ (subPt D P) = d.insFactor D P * (c * ν (subPt D P)) := by
      rw [← h1]; ring
    exact mul_left_cancel₀ hf this

/-- Restricted uniqueness with the normalization `μ 0 = ν 0`. -/
theorem FoldReach.eq {μ ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (h0 : μ 0 = ν 0)
    {D : X →₀ ℤ} (hD : d.FoldReach μ D) : μ D = ν D := by
  have := hD.eq_mul hν (c := 1) (by rw [h0, one_mul])
  rwa [one_mul] at this

variable (d) in
/-- (iii) holds for `μ` at every step of inserting the ordered list `ps` into `D`, the first point
first: `D ← D − P₀ ← D − P₀ − P₁ ← …`. -/
def ChainIso (μ : (X →₀ ℤ) → ℝ) : (X →₀ ℤ) → List X → Prop
  | _, [] => True
  | D, P :: ps => d.IsoAt D P (μ D) (μ (subPt D P)) ∧ ChainIso μ (subPt D P) ps

variable (d)

theorem sub_pointsDivisor_cons (D : X →₀ ℤ) (P : X) (ps : List X) :
    D - pointsDivisor (P :: ps) = subPt D P - pointsDivisor ps := by
  rw [pointsDivisor_cons, subPt, sub_add_eq_sub_sub]

variable {d}

/-- **Positive coefficient**: inserting the points of `ps` upward along a chain on which (iii)
holds reaches `D` from `D − Σ ps`. -/
theorem FoldReach.up_list {μ : (X →₀ ℤ) → ℝ} :
    ∀ (ps : List X) (D : X →₀ ℤ), d.FoldReach μ (D - pointsDivisor ps) →
      d.ChainIso μ D ps → d.FoldReach μ D
  | [], D, h, _ => by simpa using h
  | P :: ps, D, h, ⟨hP, hps⟩ => by
    rw [sub_pointsDivisor_cons] at h
    exact FoldReach.up (FoldReach.up_list ps (subPt D P) h hps) hP

/-- **Negative coefficient**: removing the points of `ps` downward along a chain on which (iii)
holds reaches `D − Σ ps` from `D`. -/
theorem FoldReach.down_list {μ : (X →₀ ℤ) → ℝ} :
    ∀ (ps : List X) (D : X →₀ ℤ), d.FoldReach μ D →
      d.ChainIso μ D ps → d.FoldReach μ (D - pointsDivisor ps)
  | [], D, h, _ => by simpa using h
  | P :: ps, D, h, ⟨hP, hps⟩ => by
    rw [sub_pointsDivisor_cons]
    exact FoldReach.down_list ps (subPt D P) (FoldReach.down h hP) hps

/-- A family that is reachable at every divisor, with the normalization of `ν`, IS the
Theorem-1 system `ν` (in particular it is a system). -/
theorem FoldReach.eq_of_forall {μ ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (h0 : μ 0 = ν 0)
    (hall : ∀ D, d.FoldReach μ D) : μ = ν :=
  funext fun D => (hall D).eq hν h0

theorem FoldReach.isSystem_of_forall {μ ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (h0 : μ 0 = ν 0)
    (hall : ∀ D, d.FoldReach μ D) : d.IsSystem μ := by
  rw [FoldReach.eq_of_forall hν h0 hall]
  exact hν

end InsertionData

end ArithCoh.Theta.LambdaLine

local macro "foldLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)

/-- The complex points at `σ` of a prime of the arithmetic surface, in the order used by the
fold (`primeHorizontalOrderedPoints` of the literal horizontal Cartier divisor); empty for a
vertical prime (whose complex fibre is empty: it contributes only a transport isometry). -/
def actualRRPrimeComplexPoints (p : (foldLines% actualRRPrime) C) :
    List (ComplexRationalPoint C σ) :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    letI : IsIntegral ((foldLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (foldLines% actualRRPrimeClosure_isIntegral) C p
    (primeHorizontalOrderedPoints C
        ((foldLines% actualRRHorizontalCartier) C hregular hdim p hp) σ).map
      fun s => ⟨s.1, s.2⟩
  else []

theorem actualRRPrimeComplexPoints_vertical (p : (foldLines% actualRRPrime) C)
    (hp : ¬ (C.f p.1).asIdeal = ⊥) :
    actualRRPrimeComplexPoints C hregular hdim σ p = [] := by
  unfold actualRRPrimeComplexPoints
  rw [dif_neg hp]

/-- **`D ↦ D ⊗_σ ℂ`**: the divisor of complex points of the finite part of an arithmetic divisor.
The archimedean coefficients `D.2` do not enter (they act by the scalar `exp(−D_w χ_geom)`). -/
def actualRRDivisorAtPlace (D : (foldLines% actualRRDivisor) C) :
    ComplexFibreAnalyticDivisor C σ :=
  ∑ p ∈ D.1.support, D.1 p • pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p)

theorem actualRRDivisorAtPlace_infinite (d : (foldLines% actualRRPrime) C →₀ ℤ)
    (r r' : InfinitePlace K → ℝ) :
    actualRRDivisorAtPlace C hregular hdim σ (d, r) =
      actualRRDivisorAtPlace C hregular hdim σ (d, r') := rfl

theorem actualRRDivisorAtPlace_finite_zero (r : InfinitePlace K → ℝ) :
    actualRRDivisorAtPlace C hregular hdim σ (0, r) = 0 := by
  simp [actualRRDivisorAtPlace]

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Noether

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical

local instance foldSystemTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

/-- **Theorem 1 at `G_{μ_Ar}` restricted to a fold chain.** For any positive value `μ 0` there is a
Theorem-1 system `ν` on all divisors of `X_σ` with `ν 0 = μ 0` (existence), and on every divisor
reached by a chain of single-point insertions along which `μ` satisfies (iii), `μ = ν`
(restricted uniqueness). This is the form in which "fold = analytic system on `D ⊗_σ ℂ`" follows
once the comparison (GAGA in both degrees, insertion naturality, fibre matching) turns each fold
step into `IsoAt`. -/
theorem xSigmaArakelov_foldReach_eq_system
    {μ : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve σ → ℝ} (hμ0 : 0 < μ 0) :
    ∃ ν : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve σ → ℝ,
      (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
        (arakelovMuAr C σ hSmooth hGI hg) hConnected).IsSystem ν ∧ ν 0 = μ 0 ∧
      ∀ D, (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
        (arakelovMuAr C σ hSmooth hGI hg) hConnected).FoldReach μ D → μ D = ν D := by
  obtain ⟨ν, hν, h0⟩ := xSigmaArakelov_exists_system C σ hSmooth P hGI hg hConnected hμ0
  exact ⟨ν, hν, h0, fun D hD => hD.eq hν h0.symm⟩

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldReach.eq_mul
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldReach.eq
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldReach.up_list
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldReach.down_list
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldReach.isSystem_of_forall
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRDivisorAtPlace
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRDivisorAtPlace_finite_zero
#print axioms ArithCoh.Faltings.Noether.xSigmaArakelov_foldReach_eq_system
