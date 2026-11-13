import FaltingsTheorem7bClosed
import FaltingsLambdaNormalization

/-! # Theorem 7(b), final: the Hodge normalisation `hHodge` discharged (THETA_PACKAGE_PLAN fu43)

`faltingsElliptic_theorem7b_closed` (rr/FaltingsTheorem7bClosed.lean) had two hypotheses that are
neither citations nor hypotheses of the paper: `hHodge` (`FaltingsT7bHodgeDz`, the normalisation of
the metric `ν0` on `λ(RΓ(X_w, O))`) and `hprin` (`ω̂ ⊗_w ℂ` principal on `X_w`). This file treats
both.

## (a) `hHodge`: the constant, computed

`ν0` must be Faltings' metric on `λ(O) = H⁰(O) ⊗ H¹(O)^{-1}`: `‖1‖ = 1` on `H⁰(O)` and on `H¹(O)` the
metric dual (through **algebraic** Serre duality `H¹(O) ≅ H⁰(Ω¹)^∨`, trace = residue) to the L² metric
`‖ω‖² = (i/2)∫ ω ∧ ω̄` on `H⁰(Ω¹)` (p. 394 and p. 401 "the norm on `λ(RΓ(Ω¹)) = Λ^g Γ(Ω¹)` is the one
determined by the scalar product"). The GAGA citation `Γb` reads `H¹(X_w, O)` through
`e1 : H¹(O) ≃ Ω(0)^∨`, which is pinned by the field `delta` to the *residue* pairing (the analytic
connecting map is `c ↦ c · res`, `res = germCoeff`, no `2πi`).

**The compatibility of the residue pairing with Dolbeault** (classical; e.g. Griffiths–Harris
Ch. 2 §2 and Ch. 1 §1 (Cauchy formula); Forster, *Lectures on Riemann surfaces*, §17): for the class
`δ(c)` of `c ∈ O(p)|_p` (local coordinate `z`), the Dolbeault representative is `∂̄(χ c/z)` (`χ` a
cut-off, `χ = 1` near `p`), and by Stokes on `X ∖ {|z| < r}`,
`∫_X ω ∧ ∂̄(χ c/z) = 2πi · c · Res_p(ω/z) = 2πi · c · res(ω)`. Hence, for every algebraic class
`α ∈ H¹(X_w, O)` and holomorphic `ω`,
`e1(α)(ω) = (1/2πi) ∫_X ω ∧ α_Dol = −(1/2πi) ∫_X α_Dol ∧ ω`.
The tree's analytic Serre pairing `complexFibreIntegratedAnalyticSerrePairing` IS `∫_X α_Dol ∧ t`
(`…_eq_orientedIntegral`, with the literal `dz̄ ∧ dz = 2i dx ∧ dy` orientation, hence its `2i`), `t` the
complementary section of `ω` (`(complexFibreComplementaryUnitCorrectionEquiv).symm ω`). The refined
citation `FaltingsGagaSerreBase` adds exactly this, with the sign of the algebraic connecting map left
as `ε = ±1` (only `|ε| = 1` is used), and that GAGA in degree `0` sends the unit section `1` to the
constant `1`.

**Result of the computation** (`faltingsT7b_lambdaNu0_refScalar_mul_dzCoord`): for the project's
`faltingsLambdaNu0` (Dolbeault-L² metric on `H¹(O)`, canonical unit metric),
`faltingsT7bRefScalar · faltingsT7bDzCoordNorm dz = ‖dz‖_{L²} / π`.
Indeed `|e1(c)(dz)| = (1/2π)·|∫ c_Dol ∧ dz| = (1/2π)·2·‖dz‖` for an L²-unit `c` (`H¹` is a line).
So **`faltingsLambdaNu0` is NOT Faltings' normalisation: it is `1/π` times it** (the Dolbeault L² norm
of `[η̄]` is `‖η‖`, the Serre-dual norm is `‖η‖/π`). `FaltingsT7bHodgeDz` is false for it
(`faltingsT7b_not_hodgeDz_lambdaNu0`). **Fix**: `faltingsLambdaNu0Serre := π · faltingsLambdaNu0`
(equivalently: take on `H¹(O)` the basis orthonormal for `(1/π)·`Dolbeault-L²); for it `hHodge` is
PROVED (`faltingsT7b_hodgeDz_serre`). (The prose of rr/FaltingsLambdaNormalization.lean, "every such
constant is absorbed by `c` of d8", does not apply to Theorem 7(b), whose constant `(2π)¹²` is explicit:
with `faltingsLambdaNu0` the formula would read `−log(2¹² ‖Δ‖)` at each `w`.)

## (b) `hprin`: not derivable in the present tree (exact gap, see fu43)

`hprin` stays a hypothesis (`FaltingsT7bCanonicalPrincipal`). Deriving it from `eOmegaHat` needs facts
the tree does not have: GAGA for `ω_{X_w}` (`H⁰(X_w, ω) ≅` holomorphic forms) or the algebraic
`h⁰(X_w, ω) = h¹(X_w, ω) = 1` / `deg(ω̂ ⊗_w ℂ) = 2g − 2 = 0` (generic degree vs. the number of complex
points of the horizontal primes), and a constructor of `XSigmaUnit` from a non-zero `f ∈ L(E)` with
`deg E = 0` (exact orders: the degree of a principal divisor of a non-unit is not available; the only
degree theorem, `xSigmaUnit_degree_eq_zero`, presupposes the unit). The GAGA field `e0` gives only a
linear isomorphism `H⁰(O(ω̂)_w) ≃ L(E_w)`, no orders.

## Main results
* `faltingsT7b_detLineCoordinate_transport_symm` (generic): coordinates through `cohomologyExteriorTransport`.
* `FaltingsGagaSerreBase` (the refined citation), `faltingsLambdaNu0Serre`.
* `faltingsT7b_lambdaNu0_refScalar_mul_dzCoord`, `faltingsT7b_not_hodgeDz_lambdaNu0`,
  **`faltingsT7b_hodgeDz_serre`**.
* **`faltingsElliptic_theorem7b_final`**: Theorem 7(b) with `ν0 := faltingsLambdaNu0Serre`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether ArithCoh.Faltings.Lambda
open ArithCoh.RelativeCanonical
open scoped Real InnerProductSpace

namespace ArithCoh.Faltings.Elliptic

/-! ### Generic linear algebra -/

section Generic

variable {V0 V1 L W : Type*} [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]

/-- Exterior transport of the top wedge of a basis. -/
theorem faltingsT7b_topExteriorTransport_detVector (e : V0 ≃ₗ[ℂ] L)
    (b : Basis (Fin (finrank ℂ V0)) ℂ V0) :
    topExteriorTransport e (detVector b) =
      detVector ((b.map e).reindex (finCongr e.finrank_eq)) := by
  have h := topExteriorTransport_topDetVector e b
  rw [topDetVector_finrank] at h
  rw [h, ← topDetVector_reindex_finCongr (b.map e) e.finrank_eq, topDetVector_finrank]

/-- **Coordinates through the GAGA transport**: the `(b, c)`-coordinate of `χ⁻¹ t` is the
coordinate of `t` in the transported bases. -/
theorem faltingsT7b_detLineCoordinate_transport_symm (e0 : V0 ≃ₗ[ℂ] L) (e1 : V1 ≃ₗ[ℂ] W)
    (b : Basis (Fin (finrank ℂ V0)) ℂ V0) (c : Basis (Fin (finrank ℂ V1)) ℂ V1)
    (t : CohomologyLine L W) :
    detLineCoordinate b c ((cohomologyExteriorTransport e0 e1).symm t) =
      detLineCoordinate ((b.map e0).reindex (finCongr e0.finrank_eq))
        ((c.map e1).reindex (finCongr e1.finrank_eq)) t := by
  have hT0 : ∀ x : TopExterior L, detCoordinate b ((topExteriorTransport e0).symm x) =
      detCoordinate ((b.map e0).reindex (finCongr e0.finrank_eq)) x := by
    intro x
    conv_lhs => rw [← detVector_reconstruct ((b.map e0).reindex (finCongr e0.finrank_eq)) x]
    rw [LinearEquiv.map_smul, ← faltingsT7b_topExteriorTransport_detVector e0 b,
      LinearEquiv.symm_apply_apply, LinearEquiv.map_smul, detCoordinate_detVector, smul_eq_mul,
      mul_one]
  have key : (detLineCoordinate b c).toLinearMap ∘ₗ
      (cohomologyExteriorTransport e0 e1).symm.toLinearMap =
      (detLineCoordinate ((b.map e0).reindex (finCongr e0.finrank_eq))
        ((c.map e1).reindex (finCongr e1.finrank_eq))).toLinearMap := by
    apply TensorProduct.ext'
    intro x φ
    have hs : (cohomologyExteriorTransport e0 e1).symm (x ⊗ₜ[ℂ] φ) =
        (topExteriorTransport e0).symm x ⊗ₜ[ℂ] (φ ∘ₗ (topExteriorTransport e1).toLinearMap) := by
      apply (cohomologyExteriorTransport e0 e1).injective
      rw [LinearEquiv.apply_symm_apply, cohomologyExteriorTransport_tmul,
        LinearEquiv.apply_symm_apply]
      congr 1
      refine LinearMap.ext fun y => ?_
      simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hs, detLineCoordinate_apply_tmul, detLineCoordinate_apply_tmul, hT0,
      LinearMap.comp_apply, LinearEquiv.coe_coe, faltingsT7b_topExteriorTransport_detVector e1 c]
  exact LinearMap.congr_fun key t

/-- In a line, `|⟪v, u⟫| = ‖v‖` for a unit vector `u`. -/
theorem faltingsT7b_norm_inner_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (h : finrank ℂ E = 1) {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖⟪v, u⟫_ℂ‖ = ‖v‖ := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 h v
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hu, norm_smul, hu]
  simp

/-- The determinant over a one-element index is the coordinate. -/
theorem faltingsT7b_basis_det_unique {ι M : Type*} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    [DecidableEq ι] [Unique ι] (b : Basis ι ℂ M) (v : ι → M) :
    b.det v = b.repr (v default) default := by
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]

/-- Evaluating a functional on a one-vector basis. -/
theorem faltingsT7b_dual_basis_unique {ι M : Type*} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    [Unique ι] (b : Basis ι ℂ M) (φ : Module.Dual ℂ M) (k : ι) (x : M) :
    φ (b k) * b.repr x default = φ x := by
  rw [Subsingleton.elim k default]
  conv_rhs => rw [← b.sum_repr x]
  rw [Fintype.sum_unique, LinearMap.map_smul, smul_eq_mul, mul_comm]

end Generic

/-! ### The refined GAGA citation and the Serre normalisation -/

section Structure

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X] (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local instance faltingsT7bFinalTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hGI : GeometricallyIrreducible (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

/-- A holomorphic one-form of `Ω(0)` as an element of the unit-corrected forms. -/
def faltingsT7bOmegaZeroForm (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) :
    ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth :=
  ⟨ω.val, by rw [← complexFibreAnalyticOmegaSubmodule_zero]; exact ω.property⟩

/-- **Faltings' normalisation of the metric on `λ(RΓ(X_σ, O))`, corrected**: `π` times the project's
`faltingsLambdaNu0` (canonical unit metric). On `H¹(O)` this is the metric dual, through the
residue (algebraic) Serre duality, to `‖ω‖² = (i/2)∫ ω ∧ ω̄`; `faltingsLambdaNu0` uses the
Dolbeault-L² metric of `[η̄]`, which is `π` times larger (module doc). -/
def faltingsLambdaNu0Serre :
    pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ :=
  fun x => π * faltingsLambdaNu0 C σ hSmooth P A (complexFibreCanonicalUnitMetric C σ hSmooth) hGI x

omit [IsIntegral C.X] in
theorem faltingsLambdaNu0Serre_smul (c : ℂ)
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0Serre C σ hSmooth P A hGI (c • x) =
      ‖c‖ * faltingsLambdaNu0Serre C σ hSmooth P A hGI x := by
  unfold faltingsLambdaNu0Serre
  rw [faltingsLambdaNu0_smul]
  ring

omit [IsIntegral C.X] in
theorem faltingsLambdaNu0Serre_pos
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) (hx : x ≠ 0) :
    0 < faltingsLambdaNu0Serre C σ hSmooth P A hGI x :=
  mul_pos Real.pi_pos (faltingsLambdaNu0_pos _ _ _ _ _ _ _ x hx)

variable [ConnectedSpace (ComplexRationalPoint C σ)]
  [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]

local notation "dA" => xSigmaInsertionData C σ hSmooth
  (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected)
  (xSigmaGreen_pos' C σ hSmooth P A hConnected) (xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected)

/-- **GAGA + Serre duality at `O`, compatible with Dolbeault** (refinement of the citation
`FaltingsGagaCanonicalBase`; Serre, GAGA 1956; Serre duality on the compact Riemann surface `X_σ`
with trace = residue; Dolbeault's theorem). Fields beyond `FaltingsGagaCanonicalBase`, both at the
fold line `O` (divisor `0`):

* `e0_one`: GAGA in degree `0` is analytification of sections, so the unit section `1 ∈ H⁰(X_σ, O)`
  goes to the constant function `1 ∈ L(0)`;
* `serre`: the degree-one comparison `e1 : H¹(X_σ, O) ≃ Ω(0)^∨`, which the field `delta` pins to the
  *residue* pairing (`anDelta = c ↦ c · res`, `res = germCoeff`), is `(1/2πi) ∫ ω ∧ α_Dol`, i.e.
  `e1(α)(ω) = ε · (2πi)⁻¹ · ∫_X α_Dol ∧ ω` with `ε = −1` for the standard sign of the connecting map
  (Stokes: `∫_X ω ∧ ∂̄(χ c/z) = 2πi c Res_p(ω/z)`, module doc); `ε = ±1` is left free (the sign
  convention of the algebraic `δ`), only `|ε| = 1` is used. `∫_X α_Dol ∧ ω` is the tree's analytic
  Serre pairing (`complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral`) of the Dolbeault
  class `faltingsLambdaH1Map α` (canonical unit metric, area `A`, partition `P`; the class does not
  depend on them) with the complementary section `(complexFibreComplementaryUnitCorrectionEquiv).symm ω`
  of `ω`. The constant is the classical one: no `2π` is absorbed. -/
structure FaltingsGagaSerreBase extends
    FaltingsGagaCanonicalBase C σ hSmooth P A hConnected hregular hdim (dA) where
  e0_one : (toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e0
      ((faltingsLambdaH0Unit C σ hSmooth hGI).symm 1) = complexFibreAnalyticConst C σ hSmooth 1
  serre : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    ∀ (α : FaltingsLambdaUnitH C σ 1) (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth 0),
      (toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 α ω =
        ε * (2 * π * Complex.I)⁻¹ *
          complexFibreIntegratedAnalyticSerrePairing C σ hSmooth O P A Hc
            (faltingsLambdaH1Map C σ hSmooth P A Hc α)
            ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm
              (faltingsT7bOmegaZeroForm C σ hSmooth ω))

variable {C σ hSmooth P A hConnected hregular hdim hGI}

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The comparison map of the normalisation is injective (from `serre` and `e1` bijective). -/
theorem FaltingsGagaSerreBase.h1Map_injective
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI) :
    Function.Injective (faltingsLambdaH1Map C σ hSmooth P A Hc) := by
  obtain ⟨ε, -, hS⟩ := Γ.serre
  intro x y hxy
  apply (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1.injective
  refine LinearMap.ext fun ω => ?_
  rw [hS, hS, hxy]

omit [IsIntegral C.X] [ConnectedSpace (ComplexRationalPoint C σ)]
  [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
set_option maxHeartbeats 2000000 in
/-- The Dolbeault class of `(complexFibreComplementaryUnitCorrectionEquiv).symm dz` has the L² norm
of `dz` (canonical unit metric). -/
theorem faltingsT7b_complementary_norm (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    ‖(complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
        ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm dz)‖ =
      faltingsEllipticL2Norm P dz := by
  set t := (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm dz
  set v := (complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm t
  have hU : complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P dz =
      complexFibreSmoothFormToL2 C σ hSmooth O P Hc
        (complexFibreComplementaryInverseMetricForm C σ hSmooth O Hc t) := by
    show complexFibreSmoothFormToL2 C σ hSmooth O P Hc
      ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth)
        ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have a1 := complexFibreIntegratedH1_inner C σ hSmooth O P A Hc v v
  have hh : complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth O P A Hc v =
      complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc t :=
    complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic C σ hSmooth O P A Hc t
  rw [hh] at a1
  have a2 := complexFibreIntegratedHarmonicOne_input_inner C σ hSmooth O P A Hc
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc t)
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc t)
  rw [complexFibreComplementaryHolomorphicToHarmonicOne_input, ← hU] at a2
  have hvv : ⟪v, v⟫_ℂ = complexFibreHolomorphicOneFormPairing C σ hSmooth P dz dz :=
    (a1.trans a2.symm).trans (complexFibreHolomorphicOneFormPairing_eq_unitInner C σ hSmooth P dz dz).symm
  have hsq : ‖v‖ ^ 2 = faltingsEllipticL2Norm P dz ^ 2 := by
    rw [faltingsEllipticL2Norm_sq, @norm_sq_eq_re_inner ℂ, hvv]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (faltingsEllipticL2Norm_nonneg P dz) two_ne_zero).1 hsq

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
set_option maxHeartbeats 4000000 in
/-- **The computation of the constant** (genus one): for the project's `faltingsLambdaNu0`
(Dolbeault-L² metric on `H¹(O)`), the GAGA reference scalar at `O` times the coordinate of `1 ⊗ dz` is
`‖dz‖_{L²} / π`, not `‖dz‖_{L²}`. -/
theorem faltingsT7b_lambdaNu0_refScalar_mul_dzCoord
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).scalar
        (faltingsLambdaNu0 C σ hSmooth P A Hc hGI) *
      faltingsT7bDzCoordNorm C σ hSmooth dz = faltingsEllipticL2Norm P dz / π := by
  classical
  set g := Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit with hgdef
  obtain ⟨ε, hε, hS⟩ := Γ.serre
  -- dimensions
  have hΩ1 : finrank ℂ ((dA).Ω 0) = 1 := by
    change finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) = 1
    rw [complexFibreAnalyticOmegaSubmodule_zero]
    exact hg
  have hV0 : finrank ℂ (FaltingsLambdaUnitH C σ 0) = 1 :=
    (faltingsLambdaH0_finrank C σ hSmooth hGI).symm
  have hL1 : finrank ℂ ((dA).L 0) = 1 := g.e0.finrank_eq.symm.trans hV0
  have hD1 : finrank ℂ (Module.Dual ℂ ((dA).Ω 0)) = 1 := Subspace.dual_finrank_eq.trans hΩ1
  have hH1 : finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth O P A Hc) = 1 := by
    rw [← complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth O P A Hc,
      (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).finrank_eq]
    exact hg
  letI : Unique (Fin (finrank ℂ (Module.Dual ℂ ((dA).Ω 0)))) := by rw [hD1]; infer_instance
  letI : Unique (Fin (finrank ℂ ((dA).Ω 0))) := by rw [hΩ1]; infer_instance
  -- the bases
  set b0 := faltingsLambdaH0Basis C σ hSmooth hGI
  set c := faltingsLambdaH1Basis C σ hSmooth P A Hc
  set fL := finBasis ℂ ((dA).L 0)
  set fΩ := finBasis ℂ ((dA).Ω 0)
  set rD := (dA).refDual 0
  set b0' := (b0.map g.e0).reindex (finCongr g.e0.finrank_eq)
  set c' := (c.map g.e1).reindex (finCongr g.e1.finrank_eq)
  -- the reference scalar
  have hscalar : g.scalar (faltingsLambdaNu0 C σ hSmooth P A Hc hGI) =
      ‖b0'.det fL‖ * ‖rD.det c'‖ := by
    change ‖detLineCoordinate b0 c ((cohomologyExteriorTransport g.e0 g.e1).symm
      (detLineVector fL rD))‖ = _
    rw [faltingsT7b_detLineCoordinate_transport_symm, detLineCoordinate_change fL b0' rD c',
      detLineCoordinate_detLineVector, mul_one, norm_mul]
  -- the `L` factor
  have hb0' : ⇑b0' = fun _ => complexFibreAnalyticConst C σ hSmooth 1 := by
    funext i
    simp only [b0', Basis.reindex_apply, Basis.map_apply]
    have h1 := faltingsLambdaH0Basis_apply C σ hSmooth hGI ((finCongr g.e0.finrank_eq).symm i)
    rw [← (faltingsLambdaH0Unit C σ hSmooth hGI).symm_apply_apply
      (faltingsLambdaH0Basis C σ hSmooth hGI _), h1]
    exact Γ.e0_one
  have hLpart : ‖b0'.det fL‖ *
      volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) = 1 := by
    have hL1' : 1 = finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth 0) := hL1.symm
    rw [volAbs, dif_pos hL1']
    have hk : ((fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) ∘
        Fin.cast hL1'.symm) = ⇑b0' := by
      rw [hb0']
      rfl
    change ‖b0'.det fL‖ * ‖fL.det ((fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) ∘
        Fin.cast hL1'.symm)‖ = 1
    rw [hk, ← norm_mul, Basis.det_mul_det, Basis.det_self, norm_one]
  -- the `Ω` factor
  set dzΩ := faltingsT7bOmegaZero C σ hSmooth dz
  have hΩpart : ‖rD.det c'‖ * volAbs (fun _ : Fin 1 => dzΩ) =
      ‖g.e1 (c ((finCongr g.e1.finrank_eq).symm default)) dzΩ‖ := by
    have hΩ1' : 1 = finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) := hΩ1.symm
    rw [volAbs, dif_pos hΩ1']
    change ‖rD.det c'‖ * ‖fΩ.det ((fun _ : Fin 1 => dzΩ) ∘ Fin.cast hΩ1'.symm)‖ = _
    rw [faltingsT7b_basis_det_unique, faltingsT7b_basis_det_unique, ← norm_mul]
    congr 1
    simp only [rD, InsertionData.refDual, Basis.repr_reindex_apply, Basis.dualBasis_repr, c',
      Basis.reindex_apply, Basis.map_apply, Function.comp_apply]
    exact faltingsT7b_dual_basis_unique _ _ _ _
  -- the analytic factor
  set u := faltingsLambdaH1Map C σ hSmooth P A Hc (c ((finCongr g.e1.finrank_eq).symm default))
  have hu : ‖u‖ = 1 := (faltingsLambdaH1Basis_orthonormal C σ hSmooth P A Hc
    Γ.h1Map_injective).1 _
  have he1 : g.e1 (c ((finCongr g.e1.finrank_eq).symm default)) dzΩ =
      ε * (2 * π * Complex.I)⁻¹ * ((2 * Complex.I) *
        ⟪(complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
          ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm dz), u⟫_ℂ) := by
    rw [hS]
    rfl
  have hnorm : ‖g.e1 (c ((finCongr g.e1.finrank_eq).symm default)) dzΩ‖ =
      faltingsEllipticL2Norm P dz / π := by
    rw [he1, norm_mul, norm_mul, norm_mul, faltingsT7b_norm_inner_of_finrank_one hH1 hu,
      faltingsT7b_complementary_norm]
    have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
    rw [hε1, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h2I : ‖2 * Complex.I‖ = 2 := by rw [norm_mul, Complex.norm_I, h2, mul_one]
    rw [h2]
    try rw [h2I]
    field_simp
  -- assemble
  unfold faltingsT7bDzCoordNorm
  rw [hscalar]
  calc ‖b0'.det fL‖ * ‖rD.det c'‖ *
        (volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1) *
          volAbs (fun _ : Fin 1 => faltingsT7bOmegaZero C σ hSmooth dz))
      = (‖b0'.det fL‖ * volAbs (fun _ : Fin 1 => complexFibreAnalyticConst C σ hSmooth 1)) *
          (‖rD.det c'‖ * volAbs (fun _ : Fin 1 => dzΩ)) := by ring
    _ = faltingsEllipticL2Norm P dz / π := by rw [hLpart, hΩpart, hnorm, one_mul]

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- **With the Serre normalisation the constant is right**: `π · (‖dz‖/π) = ‖dz‖`. -/
theorem faltingsT7b_serre_refScalar_mul_dzCoord
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).scalar
        (faltingsLambdaNu0Serre C σ hSmooth P A hGI) *
      faltingsT7bDzCoordNorm C σ hSmooth dz = faltingsEllipticL2Norm P dz := by
  have h := faltingsT7b_lambdaNu0_refScalar_mul_dzCoord Γ hg dz
  change π * (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).scalar
      (faltingsLambdaNu0 C σ hSmooth P A Hc hGI) * faltingsT7bDzCoordNorm C σ hSmooth dz = _
  rw [mul_assoc, h]
  field_simp

end Structure

/-! ### Theorem 7(b) with the Serre normalisation -/

section Final

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local instance faltingsT7bFinalPlaceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding

variable (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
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
local notation "Ew[" w "]" => actualRRDivisorAtPlace C.toProjectiveFlatRelativeCurve hregular hdim
  (InfinitePlace.embedding w) omegaHat
local notation "Uw[" w "]" => faltingsEllipticGenusOneUniformization hGI (InfinitePlace.embedding w)
  (hg w)
local notation "dzw[" w "]" => faltingsEllipticGenusOneDz hGI (InfinitePlace.embedding w) (hg w)
local notation "ν0S" => fun w : InfinitePlace K => faltingsLambdaNu0Serre C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (P w) (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI
local notation "ν0D" => fun w : InfinitePlace K => faltingsLambdaNu0 C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (P w) (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w))
  (complexFibreCanonicalUnitMetric C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth) hGI
local notation "hν0SHom" => fun (w : InfinitePlace K) (c : ℂ) x => faltingsLambdaNu0Serre_smul
  C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
  (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI c x
local notation "hν0SPos" => fun (w : InfinitePlace K) x hx => faltingsLambdaNu0Serre_pos
  C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
  (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI x hx

/-- **`ω̂ ⊗_w ℂ` is principal on every `X_w`** (the hypothesis `hprin` of
`faltingsElliptic_theorem7b_closed`, named). Classically: `O(ω̂) ≅ ω_{X/B}` (`eOmegaHat`) and at genus
one `ω_{X_w} ≅ O` (`dz` has no zeros), so `E_w` is the divisor of the GAGA image of the rational section
`dz/η`. NOT derived here: the tree lacks GAGA for `ω_{X_w}` (or `h⁰(ω_{X_w}) = h¹(ω_{X_w}) = 1`,
`deg E_w = 0`) and a constructor of `XSigmaUnit` from `0 ≠ f ∈ L(E)`, `deg E = 0` (module doc). -/
def FaltingsT7bCanonicalPrincipal : Prop :=
  ∀ w : InfinitePlace K, Nonempty (XSigmaUnit C₀ w.embedding hSmooth (Ew[w]))

/-- **`hHodge` for the Serre normalisation** (proved, from the refined citation). -/
theorem faltingsT7b_hodgeDz_serre
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (w : InfinitePlace K) :
    FaltingsT7bHodgeDz C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w]) (ν0S) w
      ((Γs w).toFaltingsGagaCanonicalBase) (dzw[w]) := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
  exact faltingsT7b_serre_refScalar_mul_dzCoord (Γs w) (hg w) (dzw[w])

/-- **`hHodge` is FALSE for the project's `faltingsLambdaNu0`** (given the refined citation): its value
is `‖dz‖_{L²}/π ≠ ‖dz‖_{L²} = √(Im τ)`. The definitional bug: `faltingsLambdaNu0` puts the
Dolbeault-L² metric on `H¹(O)`, which is `π` times the Serre dual of the L² metric on `H⁰(Ω¹)`. -/
theorem faltingsT7b_not_hodgeDz_lambdaNu0
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (w : InfinitePlace K) :
    ¬ FaltingsT7bHodgeDz C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w]) (ν0D) w
      ((Γs w).toFaltingsGagaCanonicalBase) (dzw[w]) := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
  intro h
  have h1 := faltingsT7b_lambdaNu0_refScalar_mul_dzCoord (Γs w) (hg w) (dzw[w])
  have h2 : faltingsEllipticL2Norm (P w) (dzw[w]) / π = faltingsEllipticL2Norm (P w) (dzw[w]) :=
    h1.symm.trans h
  have hpos : 0 < faltingsEllipticL2Norm (P w) (dzw[w]) := by
    rw [faltingsEllipticL2Norm_of_isDz _ (P w) _
      (faltingsEllipticGenusOneUniformization_isDz hGI w.embedding (hg w))]
    exact Real.sqrt_pos.2 (Uw[w]).im_pos
  rw [div_eq_iff Real.pi_pos.ne'] at h2
  have h3 : π = 1 := by
    have := mul_left_cancel₀ hpos.ne' (h2.symm.trans (mul_one _).symm)
    exact this
  linarith [Real.pi_gt_three]

/-- **Faltings, Theorem 7(b) (p. 419), final**: `χ(ω̂) = (1/12) Σ_v δ_v` for `λ₁ = λ(RΓ(ω̂))` with the
Theorem-1 metric normalised by `ν0 := faltingsLambdaNu0Serre` (Faltings' normalisation: `‖1‖ = 1`,
Serre dual of the L² metric on `H⁰(Ω¹)`), `δ_v = log q_v · #(singular points of F_v)`,
`δ_w = −ε_w log((2π)¹² ‖Δ‖(τ_w))`.

Hypotheses besides the paper's context (`C` LCI, integral, regular of dimension `≤ 2`, generically
smooth, geometrically irreducible, genus one at every `w`):
* `Γs` — **GAGA + Serre duality citation** `FaltingsGagaSerreBase` (= `FaltingsGagaCanonicalBase` +
  `e0_one` + the residue/Dolbeault compatibility `serre`, constant `(2πi)⁻¹` stated exactly);
* `M` — **Mumford/Deligne input** `FaltingsEllipticMumfordAnalyticInput` (accepted citation, fu42);
* `hT1` — **T1-ii** `XSigmaT1iiGeneral` (accepted citation, Faltings p. 396);
* `hprin` — `FaltingsT7bCanonicalPrincipal` (`ω̂ ⊗_w ℂ` principal): **the one remaining non-citation
  hypothesis** (classically: `ω̂ ≅ ω_{X/B}` + genus one; not derivable in the present tree, see fu43).
`hHodge` is no longer a hypothesis (`faltingsT7b_hodgeDz_serre`). -/
theorem faltingsElliptic_theorem7b_final
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P (ν0S) (hν0SHom) (hν0SPos)
      hGI omegaHat hg (fun w => (Γs w).toFaltingsGagaCanonicalBase))
    (hprin : FaltingsT7bCanonicalPrincipal C hregular hdim hSmooth omegaHat)
    (hT1 : ∀ w : InfinitePlace K, XSigmaT1iiGeneral C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w])) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        (ν0S) (hν0SHom) (hν0SPos) omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_closed C hregular hdim hSmooth P (ν0S) (hν0SHom) (hν0SPos) hGI
    omegaHat hg (fun w => (Γs w).toFaltingsGagaCanonicalBase) M hprin hT1
    (faltingsT7b_hodgeDz_serre C hregular hdim hSmooth P hGI hg Γs)

/-- **Theorem 7(b), final, with T1-ii from Abel + pair generation** (`xSigmaT1iiGeneral_of_pairGenerated`). -/
theorem faltingsElliptic_theorem7b_final_abel
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P (ν0S) (hν0SHom) (hν0SPos)
      hGI omegaHat hg (fun w => (Γs w).toFaltingsGagaCanonicalBase))
    (hprin : FaltingsT7bCanonicalPrincipal C hregular hdim hSmooth omegaHat)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hAbel : ∀ w : InfinitePlace K, XSigmaAbelPrincipal C w.embedding hSmooth (P w)
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w))
    (hgen : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w)) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        (ν0S) (hν0SHom) (hν0SPos) omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_final C hregular hdim hSmooth P hGI omegaHat hg Γs M hprin
    (fun w => xSigmaT1iiGeneral_of_pairGenerated C w.embedding hSmooth (P w) hGI _ (hCw[w])
      (p₀ w) (hAbel w) (hgen w))

end Final

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_topExteriorTransport_detVector
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_detLineCoordinate_transport_symm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_norm_inner_of_finrank_one
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_basis_det_unique
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_dual_basis_unique
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7bOmegaZeroForm
#print axioms ArithCoh.Faltings.Elliptic.faltingsLambdaNu0Serre
#print axioms ArithCoh.Faltings.Elliptic.faltingsLambdaNu0Serre_smul
#print axioms ArithCoh.Faltings.Elliptic.faltingsLambdaNu0Serre_pos
#print axioms ArithCoh.Faltings.Elliptic.FaltingsGagaSerreBase
#print axioms ArithCoh.Faltings.Elliptic.FaltingsGagaSerreBase.h1Map_injective
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_complementary_norm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_lambdaNu0_refScalar_mul_dzCoord
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_serre_refScalar_mul_dzCoord
#print axioms ArithCoh.Faltings.Elliptic.FaltingsT7bCanonicalPrincipal
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_hodgeDz_serre
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_not_hodgeDz_lambdaNu0
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_final
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_final_abel
