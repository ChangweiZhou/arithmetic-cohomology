import FaltingsLambdaT1N
import FaltingsLambdaT1ii
import RequestProject.Archimedean.ComplexFibreAnalyticRRGeneral

/-! # Theorem 7(b), the norm identity: pieces (ii) and (iii) (THETA_PACKAGE_PLAN fu39 (C))

`FaltingsT1NNormIdentity lam1 s P U dz` (rr/FaltingsLambdaT1N.lean) is
`‖w(s)‖ · exp(lam1.logMetric w)¹² = ‖g₂³ − 27g₃²‖(τ) · ‖dz‖_{L²}¹²`. Follow-up 39 (C) splits its
proof for `lam1 = λ(RΓ(ω̂))` into (i) the value of the fold metric on `vol` (the λ-metric bridge;
not done here), (ii) `ν(ω̂ ⊗_w ℂ)` from `ν(0)` via T1-ii for `div(dz)` with isometry constant
`‖dz‖_Ar`, (iii) Mumford's `M.s` and the genus-one discriminant/δ identity. This file proves (ii)
and (iii) as standalone theorems.

## (ii) T1-ii with an isometry constant
* `ShiftIsoUpTo d N k`: the data of a `ShiftIso` (multiplication by `f`, `div f = N`), but `f` is an
  isometry `O(N) ≅ O` only up to the constant `k > 0`: `‖a P‖ · κ(D', P) = k · κ(D, P)`. (On `X_σ`:
  `|f| = k · Π_y G(y, ·)^{N y}`, which is what Green's expansion gives for every `f`,
  `xSigmaUnit_greenNorm_up_to_const`.) `ShiftIsoUpTo.normalize` is the exact `ShiftIso` of `k⁻¹ f`.
* **`ShiftIsoUpTo.nu_volFactor`**: if T1-ii holds for the normalized shift (an isometry
  `λ(D₀) ≅ λ(D₀ − N)` at one `D₀`; Faltings, Theorem 1 (ii)), then for every `D`
  `ν(D − N) · |det m_L| · |det m_Ω| · k^{h¹(D)} = ν(D) · k^{h⁰(D)}` for the UNnormalized maps;
  **`ShiftIsoUpTo.nu_volFactor_of_chi`**: if `h⁰(D) = h¹(D)` the constant `k` drops out.
* On `X_σ`: `XSigmaUnit.shiftIsoUpTo` (from `‖a P‖ = k · κ_G(N, P)`), and
  **`xSigmaUnit_genusOne_nu_shift`**: at genus one, for every divisor `D` of degree 0 (analytic
  Riemann–Roch gives `h⁰(D) = h¹(D)`),
  `ν(D − N) · |det(f· : L(D) → L(D − N))| · |det(f⁻¹· : Ω(D) → Ω(D − N))| = ν(D)`, whatever `k` is.
  With `D = 0`, `N = −E_ω` (`f = dz/η`, `η` the rational differential with `div η = E_ω = ω̂ ⊗_w ℂ`,
  `k` the isometry constant `‖dz‖_Ar`-ratio) this is `ν(ω̂ ⊗_w ℂ) · |f| · |f⁻¹ dz-coefficient| = ν(0)`:
  the isometry constant `‖dz‖_Ar` does not enter (`χ(O) = 0` at genus one).

## (iii) The discriminant, Faltings' δ and Mumford's section
* `faltingsT1NDisc_eq`: `g₂³ − 27 g₃² = (2π)¹² Δ(τ)` (the imported Deligne identity);
  `faltingsT1N_rhs_eq`: `‖g₂³ − 27g₃²‖ · ‖dz‖_{L²}¹² = (2π)¹² ‖Δ‖(τ)` (Petersson norm, `‖dz‖² = Im τ`);
* **`faltingsT1NNormIdentity_iff_deltaNorm`**, **`faltingsT1NNormIdentity_iff_log`**,
  **`faltingsT1NNormIdentity_iff_faltingsDelta`**: the norm identity is
  `log ‖w(s)‖ + 12 log ‖1‖_w = log((2π)¹² ‖Δ‖(τ)) = −δ(X_w) + 4 log 2π` (Lemma (c)).
* **`faltingsEllipticMumford_sum_logNorm_eq`**: `Σ_w ε_w log ‖w(M.s)‖` is the same for every Mumford
  input `M` of `lam1` (product formula; `M.s` is determined by its divisor only up to `O_K^×`). Hence
  the PER-PLACE identity cannot be derived for an arbitrary `M` (a unit `u` with `|w(u)| ≠ 1` changes
  one place), while the SUMMED identity is independent of `M` (`faltingsT1NNormSum_congr`).
* **`faltingsElliptic_theorem7b_lambda_normSum`**: Theorem 7(b) with `lam1 = λ(RΓ(ω̂))`, needing only
  the summed identity `FaltingsT1NNormSum` (implied by the per-place one:
  `faltingsT1NNormSum_of_forall`).
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open scoped Real

namespace ArithCoh.Theta.LambdaLine

/-! ### (ii), abstract: shifts that are isometries up to a constant -/

section VolSmul

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- `|det(c v)| = ‖c‖ⁿ |det v|`. -/
theorem volAbs_const_smul (c : ℂ) {n : ℕ} (v : Fin n → V) :
    volAbs (fun i => c • v i) = ‖c‖ ^ n * volAbs v := by
  by_cases h : n = finrank ℂ V
  · subst h
    have hm := ((finBasis ℂ V).det.toMultilinearMap).map_smul_univ (fun _ => c) v
    simp only [AlternatingMap.coe_multilinearMap] at hm
    rw [volAbs_self, volAbs_self, hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, norm_mul, norm_pow]
  · rw [volAbs_of_ne _ h, volAbs_of_ne _ h, mul_zero]

/-- `|det (c · e)| = ‖c‖^{dim} |det e|`. -/
theorem volFactor_trans_smul (e : V ≃ₗ[ℂ] W) (c : ℂ) (hc : c ≠ 0) :
    volFactor (e.trans (LinearEquiv.smulOfNeZero ℂ W c hc)) = ‖c‖ ^ finrank ℂ V * volFactor e := by
  unfold volFactor
  exact volAbs_const_smul c _

end VolSmul

/-- **A shift `O(D) ≅ O(D − N)` that is an isometry up to the constant `k`**: the fields of
`ShiftIso`, with `κ_comm` replaced by `‖a P‖ · κ(D', P) = k · κ(D, P)` (multiplication by `f`,
`div f = N`, with `‖f‖ = k · ‖1‖_{O(N)}`). -/
structure ShiftIsoUpTo {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
    [Module ℂ AΩ] (d : InsertionData X AL AΩ) (N : X →₀ ℤ) (k : ℝ) where
  mL : ∀ D D' : X →₀ ℤ, D - D' = N → d.L D ≃ₗ[ℂ] d.L D'
  mΩ : ∀ D D' : X →₀ ℤ, D - D' = N → d.Ω D ≃ₗ[ℂ] d.Ω D'
  a : X → ℂ
  incL_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.L (subPt D P)),
    d.incL D' P (mL _ _ (sub_subPt P h) x) = mL D D' h (d.incL D P x)
  incΩ_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.Ω D),
    d.incΩ D' P (mΩ D D' h x) = mΩ _ _ (sub_subPt P h) (d.incΩ D P x)
  lead_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (x : d.L D),
    d.lead D' P (mL D D' h x) = a P * d.lead D P x
  res_comm : ∀ (D D' : X →₀ ℤ) (P : X) (h : D - D' = N) (ω : d.Ω (subPt D P)),
    a P * d.res D' P (mΩ _ _ (sub_subPt P h) ω) = d.res D P ω
  κ_comm : ∀ (D D' : X →₀ ℤ) (P : X), D - D' = N → ‖a P‖ * d.κ D' P = k * d.κ D P

namespace ShiftIsoUpTo

variable {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData X AL AΩ} {N : X →₀ ℤ} {k : ℝ} (e : ShiftIsoUpTo d N k)

theorem kinv_ne (hk : 0 < k) : ((k : ℂ))⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.2 hk.ne')

theorem k_ne (hk : 0 < k) : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'

/-- **The normalized shift** (multiplication by `k⁻¹ f` on `L`, by `k f⁻¹` on `Ω`): an exact
`ShiftIso`. -/
def normalize (hk : 0 < k) : ShiftIso d N where
  mL D D' h := (e.mL D D' h).trans (LinearEquiv.smulOfNeZero ℂ _ ((k : ℂ))⁻¹ (kinv_ne hk))
  mΩ D D' h := (e.mΩ D D' h).trans (LinearEquiv.smulOfNeZero ℂ _ (k : ℂ) (k_ne hk))
  a P := ((k : ℂ))⁻¹ * e.a P
  incL_comm D D' P h x := by
    change d.incL D' P (((k : ℂ))⁻¹ • e.mL _ _ (sub_subPt P h) x) =
      ((k : ℂ))⁻¹ • e.mL D D' h (d.incL D P x)
    rw [map_smul, e.incL_comm]
  incΩ_comm D D' P h x := by
    change d.incΩ D' P ((k : ℂ) • e.mΩ D D' h x) =
      (k : ℂ) • e.mΩ _ _ (sub_subPt P h) (d.incΩ D P x)
    rw [map_smul, e.incΩ_comm]
  lead_comm D D' P h x := by
    change d.lead D' P (((k : ℂ))⁻¹ • e.mL D D' h x) = _
    rw [map_smul, e.lead_comm, smul_eq_mul, mul_assoc]
  res_comm D D' P h ω := by
    change ((k : ℂ))⁻¹ * e.a P * d.res D' P ((k : ℂ) • e.mΩ _ _ (sub_subPt P h) ω) = _
    rw [map_smul, smul_eq_mul, ← e.res_comm D D' P h ω]
    field_simp [k_ne hk]
  κ_comm D D' P h := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, mul_assoc,
      e.κ_comm D D' P h, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

/-- **T1-ii with an isometry constant.** If the normalized shift induces an isometry
`λ(D₀) ≅ λ(D₀ − N)` at one divisor (Theorem 1 (ii)), then for every `D` the UNnormalized maps
satisfy `ν(D − N) · |det m_L| · |det m_Ω| · k^{h¹(D)} = ν(D) · k^{h⁰(D)}`. -/
theorem nu_volFactor (hk : 0 < k) {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) {D₀ D₀' : X →₀ ℤ}
    {h₀ : D₀ - D₀' = N} (H : (e.normalize hk).IsIsometryAt ν D₀ D₀' h₀) (D D' : X →₀ ℤ)
    (h : D - D' = N) :
    ν D' * volFactor (e.mL D D' h) * volFactor (e.mΩ D D' h) * k ^ finrank ℂ (d.Ω D) =
      ν D * k ^ finrank ℂ (d.L D) := by
  have H' := (e.normalize hk).isIsometryAt_of hν H D D' h
  rw [ShiftIso.isIsometryAt_iff _ hν.pos, ShiftIso.ratio, div_eq_one_iff_eq (hν.pos D).ne'] at H'
  change ν D' * volFactor ((e.mL D D' h).trans (LinearEquiv.smulOfNeZero ℂ _ ((k : ℂ))⁻¹ _)) *
    volFactor ((e.mΩ D D' h).trans (LinearEquiv.smulOfNeZero ℂ _ (k : ℂ) _)) = ν D at H'
  rw [volFactor_trans_smul, volFactor_trans_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hk] at H'
  rw [← H', inv_pow]
  have hka : (k ^ finrank ℂ (d.L D))⁻¹ * k ^ finrank ℂ (d.L D) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ hk.ne')
  linear_combination (ν D' * volFactor (e.mL D D' h) * volFactor (e.mΩ D D' h) *
    k ^ finrank ℂ (d.Ω D)) * hka.symm

/-- **The isometry constant drops out when `h⁰(D) = h¹(D)`** (`χ(O(D)) = 0`):
`ν(D − N) · |det m_L| · |det m_Ω| = ν(D)` for the unnormalized `f`. -/
theorem nu_volFactor_of_chi (hk : 0 < k) {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν)
    {D₀ D₀' : X →₀ ℤ} {h₀ : D₀ - D₀' = N} (H : (e.normalize hk).IsIsometryAt ν D₀ D₀' h₀)
    (D D' : X →₀ ℤ) (h : D - D' = N) (hχ : finrank ℂ (d.L D) = finrank ℂ (d.Ω D)) :
    ν D' * volFactor (e.mL D D' h) * volFactor (e.mΩ D D' h) = ν D := by
  have h1 := e.nu_volFactor hk hν H D D' h
  rw [hχ] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ hk.ne') h1

end ShiftIsoUpTo

/-! ### (ii) on `X_σ`: genus one -/

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance faltingsT7bPiecesTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]
  (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

/-- **Multiplication by an actual `f` with `‖a P‖ = k · κ_G(N, P)`** (`|f| = k Π G(y,·)^{N y}`, the
form Green's expansion gives for every `f`) is a shift that is an isometry up to `k`. -/
def XSigmaUnit.shiftIsoUpTo {N : ComplexFibreAnalyticDivisor C σ} (u : XSigmaUnit C σ hSmooth N)
    (k : ℝ) (hk : ∀ P, ‖u.a P‖ = k * xSigmaFibreWeight (hSmooth := hSmooth) G N P) :
    ShiftIsoUpTo (xSigmaInsertionData C σ hSmooth G hG hR) N k where
  mL := u.mL
  mΩ := u.mΩ
  a := u.a
  incL_comm := u.incL_comm'
  incΩ_comm := u.incΩ_comm'
  lead_comm := u.lead_comm'
  res_comm := u.res_comm'
  κ_comm D D' P h := by
    have hD : D = N + D' := by rw [← h, sub_add_cancel]
    change ‖u.a P‖ * xSigmaFibreWeight (hSmooth := hSmooth) G D' P =
      k * xSigmaFibreWeight (hSmooth := hSmooth) G D P
    rw [hk P, hD, xSigmaFibreWeight_add G hG hR, mul_assoc]

/-- **(ii) at genus one**: for a Theorem-1 system `ν` on `X_σ` of genus one, an actual meromorphic
`f` with `div f = N` and `|f| = k · Π G(y, ·)^{N y}` (any isometry constant `k > 0`), and T1-ii for
the normalized `k⁻¹ f` at one divisor (`H`), every divisor `D` of degree `0` satisfies
`ν(D − N) · |det(f·)| · |det(f⁻¹·)| = ν(D)`. The constant `k` (at `D = 0`, `N = −(ω̂ ⊗_w ℂ)`,
`f = dz/η`: the `‖dz‖_Ar` constant) does not occur. -/
theorem xSigmaUnit_genusOne_nu_shift (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    {ν : ComplexFibreAnalyticDivisor C σ → ℝ}
    (hν : (xSigmaInsertionData C σ hSmooth G hG hR).IsSystem ν)
    {N : ComplexFibreAnalyticDivisor C σ} (u : XSigmaUnit C σ hSmooth N) {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ P, ‖u.a P‖ = k * xSigmaFibreWeight (hSmooth := hSmooth) G N P)
    {D₀ D₀' : ComplexFibreAnalyticDivisor C σ} {h₀ : D₀ - D₀' = N}
    (H : ((u.shiftIsoUpTo G hG hR k hk).normalize hk0).IsIsometryAt ν D₀ D₀' h₀)
    (D D' : ComplexFibreAnalyticDivisor C σ) (h : D - D' = N)
    (hD : complexFibreAnalyticDivisorDeg D = 0) :
    ν D' * volFactor (u.mL D D' h) * volFactor (u.mΩ D D' h) = ν D := by
  have hRR := (complexFibreAnalyticRiemannRoch_of_genus_pos C σ hSmooth (by rw [hg]; norm_num) D).2.2
  rw [hD, hg] at hRR
  have hχ : finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) =
      finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth D) := by
    push_cast at hRR
    omega
  exact (u.shiftIsoUpTo G hG hR k hk).nu_volFactor_of_chi hk0 hν H D D' h hχ

end XSigma

end ArithCoh.Theta.LambdaLine

/-! ### (iii) The discriminant, Faltings' δ and Mumford's section -/

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.Lambda.RGamma ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexPointInsertion

variable {K : Type} [Field K] [NumberField K]

local instance faltingsT7bPiecesTopologyPlace {C : ProjectiveFlatRelativeCurve K} (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

section Place

variable {C : ProjectiveFlatRelativeCurve K} {w : InfinitePlace K}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {A : ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}

/-- `g₂³ − 27 g₃² = (2π)¹² Δ(τ)` for the lattice `⟨1, τ⟩` of the uniformization. -/
theorem faltingsT1NDisc_eq (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) :
    faltingsT1NDisc U = (2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ :=
  faltingsEllipticDiscriminantIdentity_proof ⟨U.τ, U.im_pos⟩

/-- `‖g₂³ − 27 g₃²‖ · ‖dz‖_{L²}¹² = (2π)¹² ‖Δ‖(τ)` (`‖dz‖² = Im τ`, `‖Δ‖ = (Im τ)⁶ |Δ|`). -/
theorem faltingsT1N_rhs_eq
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) (hdz : U.IsDz dz) :
    ‖faltingsT1NDisc U‖ * faltingsEllipticL2Norm P dz ^ 12 =
      (2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ := by
  have hb : 0 ≤ U.τ.im := U.im_pos.le
  rw [faltingsT1NDisc_eq, faltingsEllipticL2Norm_of_isDz U P dz hdz,
    faltingsEllipticDeltaNorm_eq U.im_pos, norm_mul, norm_pow]
  have h2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have h12 : Real.sqrt U.τ.im ^ 12 = U.τ.im ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt hb]
  rw [h2, h12]
  ring

/-- **The norm identity in terms of the Petersson norm of `Δ`**:
`‖w(s)‖ · ‖1‖_w¹² = (2π)¹² ‖Δ‖(τ)`. -/
theorem faltingsT1NNormIdentity_iff_deltaNorm
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) (s : K)
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) (hdz : U.IsDz dz) :
    FaltingsT1NNormIdentity lam1 s P U dz ↔
      ‖w.embedding s‖ * Real.exp (lam1.logMetric w) ^ 12 =
        (2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ := by
  unfold FaltingsT1NNormIdentity
  rw [faltingsT1N_rhs_eq P U dz hdz]

/-- **Logarithmic form**: `log ‖w(s)‖ + 12 log ‖1‖_w = log((2π)¹² ‖Δ‖(τ))`. -/
theorem faltingsT1NNormIdentity_iff_log
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) {s : K} (hs : s ≠ 0)
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) (hdz : U.IsDz dz) :
    FaltingsT1NNormIdentity lam1 s P U dz ↔
      Real.log ‖w.embedding s‖ + 12 * lam1.logMetric w =
        Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ) := by
  rw [faltingsT1NNormIdentity_iff_deltaNorm lam1 s P U dz hdz]
  have hws : 0 < ‖w.embedding s‖ := norm_pos_iff.2 ((map_ne_zero _).2 hs)
  have hΔ : 0 < faltingsEllipticDeltaNorm U.τ := by
    rw [faltingsEllipticDeltaNorm_eq U.im_pos]
    have := faltingsEllipticDelta_ne_zero U.im_pos
    have := U.im_pos
    positivity
  have hL : Real.log (‖w.embedding s‖ * Real.exp (lam1.logMetric w) ^ 12) =
      Real.log ‖w.embedding s‖ + 12 * lam1.logMetric w := by
    rw [Real.log_mul hws.ne' (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  constructor
  · intro h
    rw [← hL, h]
  · intro h
    rw [← hL] at h
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h

variable {P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {hConnected : PreconnectedSpace (ComplexRationalPoint C w.embedding)}
  {thetaNorm : (Fin 1 → ComplexRationalPoint C w.embedding) → ComplexRationalPoint C w.embedding → ℝ}
  {detNorm : (Fin 1 → ComplexRationalPoint C w.embedding) → ℝ}

/-- **The norm identity in terms of Faltings' δ** (Lemma (c), p. 417, on torus data):
`log ‖w(s)‖ + 12 log ‖1‖_w = −δ(X_w) + 4 log 2π`. -/
theorem faltingsT1NNormIdentity_iff_faltingsDelta
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) {s : K} (hs : s ≠ 0)
    (D : FaltingsEllipticTorusData C w.embedding hSmooth A thetaNorm detNorm)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth)
    (hdz : D.unif.IsDz dz) :
    FaltingsT1NNormIdentity lam1 s P D.unif dz ↔
      Real.log ‖w.embedding s‖ + 12 * lam1.logMetric w =
        -faltingsDelta C w.embedding hSmooth P A hConnected 1 thetaNorm detNorm +
          4 * Real.log (2 * π) := by
  rw [faltingsT1NNormIdentity_iff_log lam1 hs P D.unif dz hdz,
    faltingsElliptic_faltingsDelta_eq_of_data (P := P) (hConnected := hConnected) D]
  have h := faltingsElliptic_log_discriminantNorm D.unif.im_pos
  constructor <;> intro h' <;> linarith

end Place

section Sum

variable {C : ProjectiveFlatRelativeCurve K}

/-- **`12 deg λ₁` from any Mumford section**: `12 deg λ₁ = Σᶠ_v δ_v − Σ_w ε_w (log ‖w(s)‖ + 12 log ‖1‖_w)`. -/
theorem faltingsElliptic_twelve_degree_sectionSum {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K}
    (M : FaltingsEllipticMumfordInput C lam1) :
    12 * lam1.degree =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (Real.log ‖w.embedding M.s‖ + 12 * lam1.logMetric w) := by
  have h := faltingsNoether_degree_eq_section (lam1.tensorPower 12) M.s_ne_zero
  rw [ArithCoh.Parshin.MetrizedFractionalLine.tensorPower_degree] at h
  have hfin : (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (faltingsNoetherSectionOrd (lam1.tensorPower 12) M.s v : ℝ) *
        Real.log (faltingsNoetherResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v := by
    refine finsum_congr fun v => ?_
    rw [M.ord v, faltingsNoetherFiniteDelta]
    push_cast
    ring
  have hinf : ∀ w : InfinitePlace K, faltingsNoetherSectionLogNorm (lam1.tensorPower 12) M.s w =
      Real.log ‖w.embedding M.s‖ + 12 * lam1.logMetric w := by
    intro w
    rw [faltingsNoetherSectionLogNorm, faltingsElliptic_tensorPower_logMetric,
      InfinitePlace.norm_embedding_eq]
    push_cast
    ring
  simp only [hinf] at h
  rw [hfin] at h
  push_cast at h
  linarith

/-- **Mumford's section enters the summed identity only through its divisor**: for two Mumford
inputs `M`, `M'` of the same `λ₁`, `Σ_w ε_w log ‖w(M.s)‖ = Σ_w ε_w log ‖w(M'.s)‖`. -/
theorem faltingsEllipticMumford_sum_logNorm_eq {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K}
    (M M' : FaltingsEllipticMumfordInput C lam1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding M.s‖ =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding M'.s‖ := by
  have h := faltingsElliptic_twelve_degree_sectionSum M
  have h' := faltingsElliptic_twelve_degree_sectionSum M'
  simp only [mul_add, Finset.sum_add_distrib] at h h'
  linarith

/-- **The summed norm identity** at `λ₁` and a Mumford section `s`:
`Σ_w ε_w (log ‖w(s)‖ + 12 log ‖1‖_w) = Σ_w ε_w log((2π)¹² ‖Δ‖(τ_w))`. -/
def FaltingsT1NNormSum (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) (s : K)
    (τ : InfinitePlace K → ℂ) : Prop :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log ‖w.embedding s‖ + 12 * lam1.logMetric w) =
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (τ w))

/-- The summed identity does not depend on the Mumford input. -/
theorem faltingsT1NNormSum_congr {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K}
    (M M' : FaltingsEllipticMumfordInput C lam1) (τ : InfinitePlace K → ℂ) :
    FaltingsT1NNormSum lam1 M.s τ ↔ FaltingsT1NNormSum lam1 M'.s τ := by
  unfold FaltingsT1NNormSum
  have h := faltingsEllipticMumford_sum_logNorm_eq M M'
  simp only [mul_add, Finset.sum_add_distrib]
  constructor <;> intro h' <;> linarith

variable {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

/-- The per-place identity implies the summed one. -/
theorem faltingsT1NNormSum_of_forall {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K} {s : K}
    (hs : s ≠ 0)
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : ∀ w : InfinitePlace K, FaltingsEllipticFibreUniformization C w.embedding hSmooth (A w))
    (dz : ∀ w : InfinitePlace K, ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth)
    (hdz : ∀ w, (U w).IsDz (dz w))
    (hnorm : ∀ w, FaltingsT1NNormIdentity lam1 s (P w) (U w) (dz w)) :
    FaltingsT1NNormSum lam1 s (fun w => (U w).τ) := by
  unfold FaltingsT1NNormSum
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(faltingsT1NNormIdentity_iff_log lam1 hs (P w) (U w) (dz w) (hdz w)).1 (hnorm w)]

end Sum

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

/-- **Theorem 7(b) (p. 419) from the SUMMED norm identity**, `λ₁ = λ(RΓ(ω̂))` built: the only
archimedean input is `FaltingsT1NNormSum` at the genus-one uniformizations, which by
`faltingsT1NNormSum_congr` does not depend on the choice of the Mumford input `M`, and which follows
from the per-place `hnorm` of `faltingsElliptic_theorem7b_lambda_norm` (`faltingsT1NNormSum_of_forall`). -/
theorem faltingsElliptic_theorem7b_lambda_normSum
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
    (M : FaltingsEllipticMumfordInput C.toProjectiveFlatRelativeCurve
      (actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat))
    (hsum : FaltingsT1NNormSum
      (actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) M.s
      (fun w => (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)).τ)) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K),
            faltingsNoetherFiniteDelta C.toProjectiveFlatRelativeCurve v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm
              (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)).τ)) := by
  rw [← actualRRGreenLambdaLine_degree _ _ _ _ _ _ _ _ _ _ omegaHat]
  have h12 := faltingsElliptic_twelve_degree_sectionSum M
  unfold FaltingsT1NNormSum at hsum
  rw [hsum] at h12
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Theta.LambdaLine.volAbs_const_smul
#print axioms ArithCoh.Theta.LambdaLine.ShiftIsoUpTo.normalize
#print axioms ArithCoh.Theta.LambdaLine.ShiftIsoUpTo.nu_volFactor
#print axioms ArithCoh.Theta.LambdaLine.ShiftIsoUpTo.nu_volFactor_of_chi
#print axioms ArithCoh.Theta.LambdaLine.XSigmaUnit.shiftIsoUpTo
#print axioms ArithCoh.Theta.LambdaLine.xSigmaUnit_genusOne_nu_shift
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NDisc_eq
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1N_rhs_eq
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NNormIdentity_iff_deltaNorm
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NNormIdentity_iff_log
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NNormIdentity_iff_faltingsDelta
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_twelve_degree_sectionSum
#print axioms ArithCoh.Faltings.Elliptic.faltingsEllipticMumford_sum_logNorm_eq
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NNormSum_congr
#print axioms ArithCoh.Faltings.Elliptic.faltingsT1NNormSum_of_forall
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_lambda_normSum
