import FaltingsT7bPieces
import FaltingsLambdaBridgeBase
import FaltingsTheorem2Final
import FaltingsLambdaT1iiFinal
import FaltingsEllipticTheorem7bGenusOne
import FaltingsLambdaTheorem1

/-! # Theorem 7(b) closed: the summed norm identity from the λ-metric bridge (THETA_PACKAGE_PLAN fu42)

`faltingsElliptic_theorem7b_lambda_normSum` (rr/FaltingsT7bPieces.lean) proves Faltings' Theorem 7(b)
for `λ₁ = λ(RΓ(ω̂))` from the single archimedean input `FaltingsT1NNormSum`. This file DERIVES that
input by composing

1. **the λ-metric bridge** (step (i)): `actualRRGreenLambdaNorm_gaga_scalar_base` (rr/FaltingsLambdaBridgeBase.lean,
   hypothesis: the GAGA citation `FaltingsGagaCanonicalBase`) evaluated on the generic volume element
   `vol` through the GAGA coordinate (`GagaAt.norm_eq`): `‖vol‖_w = |anCoord(χ vol)| · exp(−ω̂_w χ_geom) · ν(E_w)`,
   with `E_w = ω̂ ⊗_w ℂ`; **`χ_geom(ω̂) = 0` is proved** (`faltingsT7b_geometricEuler_eq_zero`: the
   GAGA comparison identifies the ranks with `dim L(E_w)`, `dim Ω(E_w)`, which agree by analytic
   Riemann–Roch since `deg E_w = 0`); the normalisation `h0` of the bridge is discharged by choosing the
   Theorem-1 system with `ν(0)` = the `ν0`-scalar (`xSigmaGreen_exists_system`);
2. **T1-ii for `f = dz/η`** (step (ii), `xSigmaUnit_genusOne_nu_shift`): `ν(E_w) = ν(0) |det(f·)| |det(f⁻¹·)|`;
   the isometry hypothesis `H` is DERIVED from the accepted classical input `XSigmaT1iiGeneral`
   (or from `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`, `xSigmaT1iiGeneral_of_pairGenerated`)
   at a divisor `E₀` with `L(E₀) = Ω(E₀) = 0`, whose existence at genus one is PROVED here
   (`faltingsT7b_exists_acyclic`, from `xSigma_general_finrank` and `holForm_exists_ne_zero`);
3. **Mumford's section in analytic coordinates, summed** (`FaltingsEllipticMumfordAnalyticInput`, the
   minimal extension of the named input `FaltingsEllipticMumfordInput`): the classical statement
   (Deligne, *Courbes elliptiques: formulaire*; Silverman) that the discriminant section `s` of
   `λ₁^{⊗12}` corresponds to `(2πi)¹² Δ(τ) dz^{⊗12} = (g₂³ − 27g₃²) dz^{⊗12}` under analytification,
   in norms and summed over the places (by the product formula this is independent of the choice of
   `s` up to `O_K^×`, `faltingsT1NNormSum_congr`);
4. **the normalisation of the metric on `λ(RΓ(O))`** (`FaltingsT7bHodgeDz`, Faltings p. 394, the
   paper's normalisation of Theorem 1: `λ(RΓ(X_w, O)) ≅ H⁰(Ω¹)` via Serre duality, with the L² metric):
   the `ν0`-norm of the element `1 ⊗ dz` of `λ(RΓ(X_w, O))` (read through the GAGA comparison at `O`)
   is `‖dz‖_{L²}`.

## The analytic coordinates (definitions, no choice enters the conclusions)

At a place `w`, with `Γb` the GAGA comparison and `u` a meromorphic `f` with `div f = E_w`:
* `faltingsT7bGagaCoord Γb D` = coordinate of the GAGA image of `vol` in `λ_an(E_w)` along `refGen`;
* `faltingsT7bAnalyticNorm Γb D u` = `|faltingsT7bGagaCoord| · |det(f·)| · |det(f⁻¹·)|`, the absolute
  coordinate of the image of the generic generator `1 ∈ λ₁` in `λ_an(O) = Λ L(0) ⊗ Λ Ω(0)` (transport
  by `f`) along `refGen_0`;
* `faltingsT7bRefScalar Γb ν0` = `ν0`-norm of the algebraic element corresponding to `refGen_0`;
* `faltingsT7bDzCoordNorm dz` = `|coord of 1 ∈ L(0)| · |coord of dz ∈ Ω(0)|` in the `finBasis` frames,
  i.e. `1 ⊗ dz = (that coordinate) · refGen_0` up to a phase.
So the image of `1 ∈ λ₁` is `(a/c) · (1 ⊗ dz)` with `|a| = faltingsT7bAnalyticNorm`,
`|c| = faltingsT7bDzCoordNorm`, which classically is `(a/c)·dz` in `H⁰(ω)`: Deligne's statement is
`w(s) (a/c)¹² = (g₂³ − 27g₃²)(τ_w)` (up to a unit of `O_K`).

## Main results
* `faltingsT7b_norm_vol` (per place): `‖vol‖_w = faltingsT7bAnalyticNorm · faltingsT7bRefScalar`.
* `faltingsT7b_normSum`: `FaltingsT1NNormSum` from the four inputs above.
* **`faltingsElliptic_theorem7b_closed`**: Theorem 7(b), `χ(ω̂) = (1/12) Σ_v δ_v`, hypotheses only the
  paper's and the classical inputs listed in its docstring.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData ArithCoh.Theta.LambdaLine.FoldBridge
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.Lambda.RGamma ArithCoh.RelativeCanonical ArithCoh.Faltings.Support
open scoped Real

local macro "t7bLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "t7bDens%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]

local instance faltingsT7bClosedTopology {C : ProjectiveFlatRelativeCurve K} (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Generic: the reference generator is non-zero, the GAGA scalar is positive -/

section Generic

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] (d : ArithCoh.Theta.LambdaLine.InsertionData X AL AΩ)

theorem faltingsT7b_refGen_ne_zero (E : X →₀ ℤ) : d.refGen E ≠ 0 := by
  intro h
  have h1 : d.anCoord E (d.refGen E) = 1 :=
    ArithCoh.FiniteHermitian.detLineCoordinate_detLineVector _ _
  rw [h, LinearEquiv.map_zero] at h1
  exact zero_ne_one h1

theorem faltingsT7b_gagaScalar_pos {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] (c : d.GagaAt E H0 H1) {N : CohomologyLine H0 H1 → ℝ}
    (hN : ∀ x, x ≠ 0 → 0 < N x) : 0 < c.scalar N :=
  hN _ ((c.chi.symm.map_ne_zero_iff).2 (faltingsT7b_refGen_ne_zero d E))

/-- `N t = |anCoord (χ t)| · scalar N` for a homogeneous `N`. -/
theorem faltingsT7b_gaga_norm {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] (c : d.GagaAt E H0 H1) {N : CohomologyLine H0 H1 → ℝ}
    (hN : ∀ (z : ℂ) x, N (z • x) = ‖z‖ * N x) (t : CohomologyLine H0 H1) :
    N t = ‖d.anCoord E (c.chi t)‖ * c.scalar N := by
  have h := c.norm_eq hN (c.chi t)
  rwa [LinearEquiv.symm_apply_apply] at h

end Generic

/-! ### A divisor without cohomology at genus one -/

section Acyclic

variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- `X_σ` is connected (geometric irreducibility + a point, genus one). -/
theorem faltingsT7b_connectedSpace (hGI : GeometricallyIrreducible (genericFibreMap C))
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    ConnectedSpace (ComplexRationalPoint C σ) :=
  { toPreconnectedSpace := complexRationalPoint_preconnected C σ hSmooth hGI
    toNonempty := ellipticUnifXSigma_nonempty hg }

variable [ConnectedSpace (ComplexRationalPoint C σ)]

include P A hConnected in
/-- **At genus one there is a divisor `E₀ = P − Q` with `L(E₀) = Ω(E₀) = 0`** (`P` a point where the
holomorphic form does not vanish, `Q ≠ P`; `xSigma_general_finrank`). -/
theorem faltingsT7b_exists_acyclic (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    ∃ E₀ : ComplexFibreAnalyticDivisor C σ,
      finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E₀) = 0 ∧
        finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E₀) = 0 := by
  classical
  set SP := complexFibrePartitionHolAtlas C σ hSmooth P
  have hg1 : genus SP = 1 := (complexFibreAnalyticGenus_eq_theta_genus C σ hSmooth P).symm.trans hg
  haveI : Module.Finite ℂ (holForms SP) := Module.finite_of_finrank_pos (by
    rw [← genus_eq_finrank, hg1]; exact one_pos)
  haveI : Unique (Fin (genus SP)) := by rw [hg1]; infer_instance
  let b : Module.Basis (Fin (genus SP)) ℂ (holForms SP) := Module.finBasis ℂ (holForms SP)
  have hb : b default ≠ 0 := b.ne_zero default
  obtain ⟨p, -, -, hp⟩ := holForm_exists_ne_zero hb isOpen_univ Set.univ_nonempty ∅
  obtain ⟨Q, -, hQ, -⟩ := holForm_exists_ne_zero hb isOpen_univ Set.univ_nonempty {p}
  have hinj : Function.Injective (fun _ : Fin (genus SP) => p) :=
    fun a b _ => Subsingleton.elim a b
  have hdet : (evalMatrix b (fun _ => p)).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hp
  have hQ' : ∀ j : Fin (genus SP), Q ≠ (fun _ => p) j := fun _ h => hQ (by simp [h])
  exact ⟨_, xSigma_general_finrank C σ hSmooth P A hConnected b _ hinj hdet Q hQ'⟩

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
include P A in
/-- `deg (div f) = 0` in the integer degree of analytic Riemann–Roch. -/
theorem faltingsT7b_deg_eq_zero {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) : complexFibreAnalyticDivisorDeg N = 0 := by
  have h := xSigmaUnit_degree_eq_zero C σ hSmooth P A u
  have hc : ((complexFibreAnalyticDivisorDeg N : ℤ) : ℝ) = arakelovDivisorDegree N := by
    unfold complexFibreAnalyticDivisorDeg arakelovDivisorDegree
    simp [Finsupp.sum]
  exact_mod_cast hc.trans h

end Acyclic

/-! ### The coordinate of `1 ⊗ dz` in `λ_an(O)` -/

section Dz

variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  [ConnectedSpace (ComplexRationalPoint C σ)]

/-- A holomorphic one-form as an element of `Ω(0)` (`complexFibreAnalyticOmegaSubmodule_zero`). -/
def faltingsT7bOmegaZero (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth 0 :=
  ⟨dz.val, by rw [complexFibreAnalyticOmegaSubmodule_zero]; exact dz.property⟩

/-- **`|coordinate of 1 ⊗ dz along refGen_0|`**: `|coord of 1 ∈ L(0)| · |coord of dz ∈ Ω(0)|` in the
`finBasis` frames (`L(0)`, `Ω(0)` are lines at genus one). -/
def faltingsT7bDzCoordNorm (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) : ℝ :=
  volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) *
    volAbs (fun _ : Fin 1 => faltingsT7bOmegaZero C σ hSmooth dz)

end Dz

/-! ### One place: the bridge, χ = 0, and T1-ii -/

section Place

variable (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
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
  (D : (t7bLines% actualRRDivisor) C) (w : InfinitePlace K)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)]

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C w.embedding hSmooth (P w) (A w)
  (hConnected w)
local notation "dA" => xSigmaInsertionData C w.embedding hSmooth (GA)
  (xSigmaGreen_pos' C w.embedding hSmooth (P w) (A w) (hConnected w))
  (xSigmaGreen_resNorm_pos C w.embedding hSmooth (P w) (A w) (hConnected w))
local notation "Eω" => actualRRDivisorAtPlace C hregular hdim w.embedding D
local notation "Lω" => (t7bLines% actualRRDivisorSheaf) C hregular hdim D
local notation "hLω" => (t7bLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)] in
/-- The generic volume element `vol = det b₀ ⊗ (det b₁)^∨` of `λ(RΓ(X_w, O(D)))` (the element whose
metric is `logMetric w` of `λ(RΓ(O(D)))`). -/
def faltingsT7bVol : pointLambda C w.embedding (complexLine C w.embedding Lω) :=
  (t7bDens% originalPointVolumeElement) C Lω hLω w.embedding

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)] in
theorem faltingsT7bVol_ne_zero : faltingsT7bVol C hregular hdim D w ≠ 0 :=
  (t7bDens% originalPointVolumeElement_ne_zero) C Lω hLω w.embedding

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)] in
/-- `logMetric w` of `λ(RΓ(O(D)))` is `log ‖vol‖_w` (definitional). -/
theorem faltingsT7b_logMetric_eq :
    (actualRRGreenLambdaLine C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D).logMetric w =
      Real.log (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w
        (faltingsT7bVol C hregular hdim D w)) := rfl

/-- **The GAGA coordinate of `vol`**: the coordinate of `χ_{E_w}(vol)` along `refGen` in
`λ_an(E_w) = Λ L(E_w) ⊗ Λ Ω(E_w)`. -/
def faltingsT7bGagaCoord
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA)) :
    ℂ :=
  (dA).anCoord Eω ((Γb.toGaga.gaga (complexLine C w.embedding Lω) Eω (foldLine_divisor D)).chi
    (faltingsT7bVol C hregular hdim D w))

/-- **The absolute coordinate of the image of `1 ∈ λ₁` in `λ_an(O)`**: the GAGA coordinate times the
determinants of multiplication by `f` on `L` and by `f⁻¹` on `Ω` (`div f = E_w`). -/
def faltingsT7bAnalyticNorm
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA))
    (u : XSigmaUnit C w.embedding hSmooth Eω) : ℝ :=
  ‖faltingsT7bGagaCoord C hregular hdim hSmooth P A hConnected D w Γb‖ *
    volFactor (u.mL Eω 0 (sub_zero _)) * volFactor (u.mΩ Eω 0 (sub_zero _))

/-- **The `ν0`-norm of the reference generator of `λ_an(O)`** read through the GAGA comparison at `O`
(the scalar of the bridge's normalisation `h0`). -/
def faltingsT7bRefScalar
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA)) :
    ℝ :=
  (Γb.toGaga.gaga (complexLine C w.embedding O) 0 FoldLine.unit).scalar (ν0 w)

include hν0Pos in
theorem faltingsT7bRefScalar_pos
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA)) :
    0 < faltingsT7bRefScalar C hregular hdim hSmooth P A hConnected ν0 w Γb := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  exact faltingsT7b_gagaScalar_pos _ _ (hν0Pos w)

/-- **`χ_geom(ω̂) = 0` at genus one**: the GAGA comparison identifies the generic ranks with
`dim L(E_w)`, `dim Ω(E_w)` (`originalHRPointBasis` base-changes the generic basis), and
`dim L(E) = dim Ω(E)` by analytic Riemann–Roch since `deg E_w = deg div f = 0`. -/
theorem faltingsT7b_geometricEuler_eq_zero
    (hg : complexFibreAnalyticGenus C w.embedding hSmooth = 1)
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA))
    (u : XSigmaUnit C w.embedding hSmooth Eω) :
    actualRRGeometricEuler C hregular hdim D = 0 := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  set c := Γb.toGaga.gaga (complexLine C w.embedding Lω) Eω (foldLine_divisor D)
  have h0 : finrank ℂ (pointH C w.embedding (complexLine C w.embedding Lω) 0) =
      originalHRRank C Lω 0 :=
    (Module.finrank_eq_card_basis ((t7bDens% originalHRPointBasis) C Lω hLω w.embedding 0)).trans
      (Fintype.card_fin _)
  have h1 : finrank ℂ (pointH C w.embedding (complexLine C w.embedding Lω) 1) =
      originalHRRank C Lω 1 :=
    (Module.finrank_eq_card_basis ((t7bDens% originalHRPointBasis) C Lω hLω w.embedding 1)).trans
      (Fintype.card_fin _)
  have hL := c.e0.finrank_eq
  have hΩ := c.e1.finrank_eq
  rw [Subspace.dual_finrank_eq] at hΩ
  have hdeg := faltingsT7b_deg_eq_zero C w.embedding hSmooth (P w) (A w) u
  have hRR := (complexFibreAnalyticRiemannRoch_of_genus_pos C w.embedding hSmooth
    (by rw [hg]; norm_num) Eω).2.2
  rw [hdeg, hg] at hRR
  have hχ : finrank ℂ (complexFibreAnalyticLSubmodule C w.embedding hSmooth Eω) =
      finrank ℂ (complexFibreAnalyticOmegaSubmodule C w.embedding hSmooth Eω) := by
    push_cast at hRR
    omega
  unfold actualRRGeometricEuler
  rw [← h0, ← h1, hL, hΩ]
  change ((finrank ℂ (complexFibreAnalyticLSubmodule C w.embedding hSmooth Eω) : ℕ) : ℝ) -
    ((finrank ℂ (complexFibreAnalyticOmegaSubmodule C w.embedding hSmooth Eω) : ℕ) : ℝ) = 0
  rw [hχ, sub_self]

set_option maxHeartbeats 2000000 in
/-- **Steps (i) + (ii) at one place.** For the GAGA comparison `Γb` (the citation), a meromorphic `f`
with `div f = E_w` normalised by Green's expansion (`IsGreenIsometry`), and T1-ii for `f` at divisors
without cohomology (`hT`, from `XSigmaT1iiGeneral`): the `λ₁`-metric of the generic volume element is
`‖vol‖_w = faltingsT7bAnalyticNorm Γb u · faltingsT7bRefScalar Γb`. -/
theorem faltingsT7b_norm_vol (hg : complexFibreAnalyticGenus C w.embedding hSmooth = 1)
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA))
    (u : XSigmaUnit C w.embedding hSmooth Eω) (hiso : u.IsGreenIsometry (GA))
    (hT : ∀ ν : ComplexFibreAnalyticDivisor C w.embedding → ℝ, (dA).IsSystem ν →
      ∀ E₀ : ComplexFibreAnalyticDivisor C w.embedding,
        finrank ℂ (complexFibreAnalyticLSubmodule C w.embedding hSmooth E₀) = 0 →
        finrank ℂ (complexFibreAnalyticOmegaSubmodule C w.embedding hSmooth E₀) = 0 →
          ν (E₀ - Eω) = ν E₀) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w
        (faltingsT7bVol C hregular hdim D w) =
      faltingsT7bAnalyticNorm C hregular hdim hSmooth P A hConnected D w Γb u *
        faltingsT7bRefScalar C hregular hdim hSmooth P A hConnected ν0 w Γb := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  have hS := faltingsT7bRefScalar_pos C hregular hdim hSmooth P A hConnected ν0 hν0Pos w Γb
  -- (i) the metric on `vol` through the GAGA coordinate
  have hnorm := faltingsT7b_gaga_norm _
    (Γb.toGaga.gaga (complexLine C w.embedding Lω) Eω (foldLine_divisor D))
    (actualRRGreenLambdaNorm_smul C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w)
    (faltingsT7bVol C hregular hdim D w)
  -- the Theorem-1 system with `ν(0)` the `ν0`-scalar (normalisation `h0`)
  obtain ⟨νs, hνs, hνs0⟩ := xSigmaGreen_exists_system C w.embedding hSmooth (P w) (A w)
    (hConnected w) (by rw [hg]; norm_num) hS
  have hbr := actualRRGreenLambdaNorm_gaga_scalar_base C hregular hdim hSmooth P A hConnected ν0
    hν0Hom hν0Pos w D Γb hνs hνs0.symm
  rw [faltingsT7b_geometricEuler_eq_zero C hregular hdim hSmooth P A hConnected D w hg Γb u,
    mul_zero, Real.exp_zero, one_mul] at hbr
  -- (ii) T1-ii for `f` with `div f = E_w`, the isometry at an acyclic `E₀`
  obtain ⟨E₀, hL0, hΩ0⟩ := faltingsT7b_exists_acyclic C w.embedding hSmooth (P w) (A w)
    (hConnected w) hg
  have hk : ∀ Q, ‖u.a Q‖ = 1 * xSigmaFibreWeight (hSmooth := hSmooth) (GA) Eω Q := fun Q => by
    rw [one_mul]; exact hiso Q
  have hG := xSigmaGreen_pos' C w.embedding hSmooth (P w) (A w) (hConnected w)
  have hR := xSigmaGreen_resNorm_pos C w.embedding hSmooth (P w) (A w) (hConnected w)
  have H := ((u.shiftIsoUpTo (GA) hG hR 1 hk).normalize one_pos).isIsometryAt_of_finrank_zero
    (ν := νs) E₀ (E₀ - Eω) (sub_sub_cancel E₀ Eω) hL0 hΩ0 (hT νs hνs E₀ hL0 hΩ0)
  have hsh := xSigmaUnit_genusOne_nu_shift (GA) hG hR hg hνs u one_pos hk H Eω 0 (sub_zero _)
    (faltingsT7b_deg_eq_zero C w.embedding hSmooth (P w) (A w) u)
  have hsh' : νs Eω = faltingsT7bRefScalar C hregular hdim hSmooth P A hConnected ν0 w Γb *
      volFactor (u.mL Eω 0 (sub_zero _)) * volFactor (u.mΩ Eω 0 (sub_zero _)) := by
    rw [← hsh, hνs0]
  have hfin := hnorm.trans (congrArg
    (fun t => ‖(dA).anCoord Eω ((Γb.toGaga.gaga (complexLine C w.embedding Lω) Eω
      (foldLine_divisor D)).chi (faltingsT7bVol C hregular hdim D w))‖ * t) (hbr.trans hsh'))
  refine hfin.trans ?_
  unfold faltingsT7bAnalyticNorm faltingsT7bGagaCoord
  ring

/-- **The paper's normalisation of the metric on `λ(RΓ(X_w, O))`** (Faltings p. 394, Theorem 1:
`λ(RΓ(O)) = H⁰(O) ⊗ H¹(O)^{-1} ≅ H⁰(Ω¹)` by Serre duality, with `‖1‖ = 1` and the L² metric
`‖ω‖² = (i/2)∫ ω ∧ ω̄`), at genus one: the `ν0`-norm of the element `1 ⊗ dz` of `λ(RΓ(X_w, O))`,
read through the GAGA comparison at `O`, is `‖dz‖_{L²}`. In coordinates:
`faltingsT7bRefScalar · faltingsT7bDzCoordNorm dz = ‖dz‖_{L²}`. -/
def FaltingsT7bHodgeDz
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA))
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) : Prop :=
  faltingsT7bRefScalar C hregular hdim hSmooth P A hConnected ν0 w Γb *
      faltingsT7bDzCoordNorm C w.embedding hSmooth dz =
    faltingsEllipticL2Norm (P w) dz

end Place

/-! ### The summed identity and Theorem 7(b) -/

section Closed

/-- Bookkeeping for the summed identity. -/
theorem faltingsT7b_sum_aux {ι : Type*} (s : Finset ι) (m X Y Z L R : ι → ℝ)
    (hL : ∀ w, L w = X w + 12 * Z w) (hR : ∀ w, R w = Y w + 12 * Z w)
    (h : ∑ w ∈ s, m w * X w = ∑ w ∈ s, m w * Y w) :
    ∑ w ∈ s, m w * L w = ∑ w ∈ s, m w * R w := by
  simp only [hL, hR, mul_add, Finset.sum_add_distrib, h]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (omegaHat : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (hg : ∀ w : InfinitePlace K,
    complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth = 1)
  [∀ w : InfinitePlace K,
    ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Aw[" w "]" => faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)
local notation "hCw[" w "]" => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth hGI
local notation "GAw[" w "]" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (P w) (Aw[w]) (hCw[w])
local notation "dAw[" w "]" => xSigmaInsertionData C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (GAw[w])
  (xSigmaGreen_pos' C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
    (Aw[w]) (hCw[w]))
  (xSigmaGreen_resNorm_pos C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
    (Aw[w]) (hCw[w]))
local notation "Ew[" w "]" => actualRRDivisorAtPlace C.toProjectiveFlatRelativeCurve hregular hdim
  (InfinitePlace.embedding w) omegaHat
local notation "lam1" => actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
  P (fun w => Aw[w]) (fun w => hCw[w]) ν0 hν0Hom hν0Pos omegaHat
local notation "Uw[" w "]" => faltingsEllipticGenusOneUniformization hGI (InfinitePlace.embedding w)
  (hg w)
local notation "dzw[" w "]" => faltingsEllipticGenusOneDz hGI (InfinitePlace.embedding w) (hg w)

/-- **N02 at `g = 1` + N04, extended by the analytic identification of the discriminant section**
(the minimal extension of `FaltingsEllipticMumfordInput`; Deligne, *Courbes elliptiques: formulaire*
(Modular functions of one variable IV, LNM 476), §§1–5; Silverman, *Advanced topics*, Ch. I).
Classically: under analytification at `w`, the discriminant section `s` of `λ₁^{⊗12}` is
`(2πi)¹² Δ(τ_w) dz^{⊗12} = (g₂³ − 27g₃²)(⟨1, τ_w⟩) dz^{⊗12}`, up to a unit of `O_K` (Mumford's
isomorphism `O(Δ) ≅ λ₁^{⊗12}` is determined by its divisor only up to `O_K^×`). The image of the
generic generator `1 ∈ λ₁` in `λ_an(O_{X_w}) ≅ H⁰(X_w, Ω¹)` is `(a_w/c_w) · dz` with
`|a_w| = faltingsT7bAnalyticNorm` (GAGA `Γb`, then multiplication by `f = dz/η`, `div f = E_w`, for
EVERY such `f`: two differ by a constant, which cancels) and `|c_w| = faltingsT7bDzCoordNorm`, so
Deligne's identity in norms reads `|w(s)| |a_w|¹² = |g₂³ − 27g₃²| |c_w|¹²`. Only the SUMMED form
(`Σ_w ε_w log`) is assumed; it is insensitive to the unit (product formula). -/
structure FaltingsEllipticMumfordAnalyticInput
    (Γb : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaCanonicalBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim (dAw[w]))
    extends FaltingsEllipticMumfordInput C₀ (lam1) where
  analytic : ∀ u : ∀ w : InfinitePlace K, XSigmaUnit C₀ w.embedding hSmooth (Ew[w]),
    ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log ‖w.embedding s‖ + 12 * Real.log
        (faltingsT7bAnalyticNorm C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
          omegaHat w (Γb w) (u w))) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log ‖faltingsT1NDisc (Uw[w])‖ +
        12 * Real.log (faltingsT7bDzCoordNorm C₀ w.embedding hSmooth (dzw[w])))

/-- **The summed norm identity `FaltingsT1NNormSum` for `λ₁ = λ(RΓ(ω̂))`**, derived from the GAGA
citation `Γb`, the principality of `E_w = ω̂ ⊗_w ℂ` (`hprin`), T1-ii (`hT1`), the extended Mumford input
`M` and the normalisation `hHodge`. -/
theorem faltingsT7b_normSum
    (Γb : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaCanonicalBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim (dAw[w]))
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat
      hg Γb)
    (hprin : ∀ w : InfinitePlace K, Nonempty (XSigmaUnit C₀ w.embedding hSmooth (Ew[w])))
    (hT1 : ∀ w : InfinitePlace K, XSigmaT1iiGeneral C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w]))
    (hHodge : ∀ w : InfinitePlace K, FaltingsT7bHodgeDz C₀ hregular hdim hSmooth P (fun w => Aw[w])
      (fun w => hCw[w]) ν0 w (Γb w) (dzw[w])) :
    FaltingsT1NNormSum (lam1) M.s (fun w => (Uw[w]).τ) := by
  have hU : ∀ w : InfinitePlace K, ∃ u : XSigmaUnit C₀ w.embedding hSmooth (Ew[w]),
      u.IsGreenNorm (GAw[w]) := fun w => by
    obtain ⟨u⟩ := hprin w
    obtain ⟨a, ha, h⟩ := xSigmaUnit_exists_greenNorm C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) u
    exact ⟨_, h⟩
  choose u hu using hU
  have hvol := fun w : InfinitePlace K => faltingsT7b_norm_vol C₀ hregular hdim hSmooth P
    (fun w => Aw[w]) (fun w => hCw[w]) ν0 hν0Hom hν0Pos omegaHat w (hg w) (Γb w) (u w)
    (xSigmaUnit_isGreenIsometry_of_greenNorm C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) (u w)
      (hu w))
    (fun ν hν E₀ hL hΩ => hT1 w _ (u w) (hu w) ν hν E₀ hL hΩ)
  have hS := fun w : InfinitePlace K => faltingsT7bRefScalar_pos C₀ hregular hdim hSmooth P
    (fun w => Aw[w]) (fun w => hCw[w]) ν0 hν0Pos w (Γb w)
  have hNpos := fun w : InfinitePlace K => actualRRGreenLambdaNorm_pos C₀ hregular hdim hSmooth P
    (fun w => Aw[w]) (fun w => hCw[w]) ν0 hν0Hom hν0Pos omegaHat w _
    (faltingsT7bVol_ne_zero C₀ hregular hdim omegaHat w)
  have hApos : ∀ w : InfinitePlace K, 0 < faltingsT7bAnalyticNorm C₀ hregular hdim hSmooth P
      (fun w => Aw[w]) (fun w => hCw[w]) omegaHat w (Γb w) (u w) := fun w => by
    have h := hNpos w
    rw [hvol w] at h
    exact pos_of_mul_pos_left h (hS w).le
  have hdz : ∀ w : InfinitePlace K, faltingsEllipticL2Norm (P w) (dzw[w]) =
      Real.sqrt (Uw[w]).τ.im := fun w =>
    faltingsEllipticL2Norm_of_isDz _ (P w) _
      (faltingsEllipticGenusOneUniformization_isDz hGI w.embedding (hg w))
  have hdzpos : ∀ w : InfinitePlace K, 0 < faltingsEllipticL2Norm (P w) (dzw[w]) := fun w => by
    rw [hdz w]; exact Real.sqrt_pos.2 (Uw[w]).im_pos
  have hcpos : ∀ w : InfinitePlace K,
      0 < faltingsT7bDzCoordNorm C₀ w.embedding hSmooth (dzw[w]) := fun w => by
    have h := hdzpos w
    rw [← hHodge w] at h
    exact pos_of_mul_pos_right h (hS w).le
  have hdisc : ∀ w : InfinitePlace K, 0 < ‖faltingsT1NDisc (Uw[w])‖ := fun w => by
    rw [faltingsT1NDisc_eq]
    refine norm_pos_iff.2 (mul_ne_zero (pow_ne_zero _ ?_) (faltingsEllipticDelta_ne_zero
      (Uw[w]).im_pos))
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hws : ∀ w : InfinitePlace K, 0 < ‖w.embedding M.s‖ := fun w =>
    norm_pos_iff.2 ((map_ne_zero _).2 M.s_ne_zero)
  unfold FaltingsT1NNormSum
  refine faltingsT7b_sum_aux Finset.univ (fun w => (w.mult : ℝ))
    (fun w => Real.log ‖w.embedding M.s‖ + 12 * Real.log (faltingsT7bAnalyticNorm C₀ hregular hdim
      hSmooth P (fun w => Aw[w]) (fun w => hCw[w]) omegaHat w (Γb w) (u w)))
    (fun w => Real.log ‖faltingsT1NDisc (Uw[w])‖ +
      12 * Real.log (faltingsT7bDzCoordNorm C₀ w.embedding hSmooth (dzw[w])))
    (fun w => Real.log (faltingsT7bRefScalar C₀ hregular hdim hSmooth P (fun w => Aw[w])
      (fun w => hCw[w]) ν0 w (Γb w)))
    (fun w => Real.log ‖w.embedding M.s‖ + 12 * (lam1).logMetric w)
    (fun w => Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (Uw[w]).τ))
    (fun w => ?_) (fun w => ?_) (M.analytic u)
  · change Real.log ‖w.embedding M.s‖ + 12 * Real.log (actualRRGreenLambdaNorm C₀ hregular hdim hSmooth
      P (fun w => Aw[w]) (fun w => hCw[w]) ν0 hν0Hom hν0Pos omegaHat w
        (faltingsT7bVol C₀ hregular hdim omegaHat w)) = _
    rw [hvol w, Real.log_mul (hApos w).ne' (hS w).ne']
    ring
  · beta_reduce
    rw [← faltingsT1N_rhs_eq (P w) (Uw[w]) (dzw[w])
      (faltingsEllipticGenusOneUniformization_isDz hGI w.embedding (hg w)), ← hHodge w,
      Real.log_mul (hdisc w).ne' (pow_pos (mul_pos (hS w) (hcpos w)) _).ne', Real.log_pow,
      Real.log_mul (hS w).ne' (hcpos w).ne']
    push_cast
    ring

/-- **Faltings, Theorem 7(b) (p. 419), closed**: `χ(ω̂) = (1/12) Σ_{v ∈ S} δ_v` for `λ₁ = λ(RΓ(ω̂))`
with the Theorem-1 metric,
`δ_v = log q_v · #(singular points of F_v)` (finite `v`), `δ_w = −ε_w log((2π)¹² ‖Δ‖(τ_w))` (infinite `w`).

Hypotheses besides the paper's context (`C` LCI, integral, regular of dimension ≤ 2, generically smooth
and geometrically irreducible, genus one at every `w` (`hg`); `ν0` a norm on `λ(RΓ(X_w, O))`;
`ω̂` a divisor):
* `Γb` — **GAGA citation** `FaltingsGagaCanonicalBase` at every `w` (GAGA + Serre duality as a
  δ-functor on the fold's lines, with the canonical analytic fibre coordinates);
* `hprin` — `ω̂ ⊗_w ℂ` is the divisor of a meromorphic function on `X_w` (`= dz/η`): at genus one the
  canonical class is trivial (classical; this is where `ω̂ ≅ ω_{X/B}` enters);
* `hT1` — **T1-ii** (`XSigmaT1iiGeneral`, Faltings p. 396, Theorem 1 (ii)), already an accepted
  classical input (it follows from Abel `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`,
  see `faltingsElliptic_theorem7b_closed_abel`);
* `M` — **Mumford/Tate/Deligne input**: `FaltingsEllipticMumfordInput` (N02 at `g = 1`, N04) extended
  by the summed analytic identification of the discriminant section (`FaltingsEllipticMumfordAnalyticInput`);
* `hHodge` — the paper's normalisation of the metric on `λ(RΓ(X_w, O))` (`FaltingsT7bHodgeDz`).
The instance `[∀ w, ConnectedSpace X_w]` follows from `hGI`, `hg` (`faltingsT7b_connectedSpace`).
No free field of a hypothesis occurs in the conclusion (`M.s`, `Γb`, the units do not). -/
theorem faltingsElliptic_theorem7b_closed
    (Γb : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaCanonicalBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim (dAw[w]))
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat
      hg Γb)
    (hprin : ∀ w : InfinitePlace K, Nonempty (XSigmaUnit C₀ w.embedding hSmooth (Ew[w])))
    (hT1 : ∀ w : InfinitePlace K, XSigmaT1iiGeneral C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w]))
    (hHodge : ∀ w : InfinitePlace K, FaltingsT7bHodgeDz C₀ hregular hdim hSmooth P (fun w => Aw[w])
      (fun w => hCw[w]) ν0 w (Γb w) (dzw[w])) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_lambda_normSum C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat hg
    M.toFaltingsEllipticMumfordInput
    (faltingsT7b_normSum C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat hg Γb M hprin hT1
      hHodge)

/-- **Theorem 7(b) closed, with T1-ii from Abel + pair generation**: `hT1` of
`faltingsElliptic_theorem7b_closed` replaced by the accepted classical inputs `XSigmaAbelPrincipal`
(Abel's theorem) and `XSigmaPrincipalPairGenerated` at base points `p₀ w`
(`xSigmaT1iiGeneral_of_pairGenerated`). -/
theorem faltingsElliptic_theorem7b_closed_abel
    (Γb : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaCanonicalBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim (dAw[w]))
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat
      hg Γb)
    (hprin : ∀ w : InfinitePlace K, Nonempty (XSigmaUnit C₀ w.embedding hSmooth (Ew[w])))
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hAbel : ∀ w : InfinitePlace K, XSigmaAbelPrincipal C w.embedding hSmooth (P w)
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w))
    (hgen : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w))
    (hHodge : ∀ w : InfinitePlace K, FaltingsT7bHodgeDz C₀ hregular hdim hSmooth P (fun w => Aw[w])
      (fun w => hCw[w]) ν0 w (Γb w) (dzw[w])) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_closed C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat hg Γb M
    hprin (fun w => xSigmaT1iiGeneral_of_pairGenerated C w.embedding hSmooth (P w) hGI _ (hCw[w])
      (p₀ w) (hAbel w) (hgen w)) hHodge

end Closed

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_refGen_ne_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_gagaScalar_pos
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_gaga_norm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_connectedSpace
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_exists_acyclic
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_deg_eq_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bOmegaZero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bDzCoordNorm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bVol
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bVol_ne_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_logMetric_eq
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bGagaCoord
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bAnalyticNorm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bRefScalar
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bRefScalar_pos
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_geometricEuler_eq_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_norm_vol
#print axioms ArithCoh.Faltings.Elliptic.FaltingsT7bHodgeDz
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_sum_aux
#print axioms ArithCoh.Faltings.Elliptic.FaltingsEllipticMumfordAnalyticInput
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_normSum
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_closed
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_closed_abel
