module

public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonLemma62Surface
public import RequestProject.Jorgenson.ForwardRiemannThetaDegeneration

/-!
# Jorgenson's analytic invariant J, in the paper's normalization

Jorgenson (30 May 2019), Theorem 1.2 and (1.14): for a compact Riemann surface X with a positive
(1,1)-form µ, the metric ρ it induces on K and ρ^{1/2} on S (S² ≅ K, the theta-characteristic of
§1),

  J(X) := a(g) = 4 [ log det Δ_{S,ρ^{1/2}} + ½ c_{Δ,µ}(X) − log ‖θ‖²(0,Ω) ],
  c_{Δ,µ}(X) = log det* Δ_{O,µ} − log vol_µ(X),   ‖θ‖²(0,Ω) = (det Im Ω)^{1/2} |θ(0,Ω)|²

(Definition 1.3 is the case X = P¹ with the convention log ‖θ‖² = 0).

**Operators (p. 7).** Δ_O = d*d is the Laplace–Beltrami operator of µ, and
Δ_S = Δ_{S,d} = 2 Δ_{S,∂̄} = D² on S (on P¹ its eigenvalues are (k+1)²).
The AtlasPort operator of `complexFibreIntegratedZetaDeterminant` is ∂̄*∂̄ for the area density
`A` and line metric `H` (`ModelHeat/McKean.lean:14`: ∂̄*∂̄ = ¼(−Δ)); its own Weyl term
`Θ(t) ~ vol/(π t)` (`exists_complexFibreIntegratedHeatTraceAsymptotic`) versus the Laplace-type
`vol/(4π t)` pins the factor: **paper operator = 4 • AtlasPort operator**, for O and for S alike.
(Codex's `plumbingSpinFormLaplacian := (4 : ℂ) • Δ` uses the same factor.)

**This file.**
* `rescaledZeta`, `rescaledZeta_hasDerivAt`: the zeta function of c•Δ is c^{-s} ζ(s), and
  (d/ds)|₀ = −log c · ζ(0) + ζ'(0).
* On an arbitrary `LineAtlas`: `scaledSpectralZeta` (its Dirichlet series is that of the
  rescaled spectrum, `scaledSpectralZeta_eq_tsum`), `scaledZetaDeterminant` = det(cΔ), and the
  scaling lemma `scaledZetaDeterminant_eq_rpow`: det(cΔ) = c^{ζ(0)} · det Δ.
* `paperLogDet` = log det(4Δ) = log det Δ + ζ(0) log 4 (`paperLogDet_eq`).
* The theta term with characteristic: `riemannThetaChar Ω α β` = θ[α,β](0,Ω),
  `thetaCharNormSq Ω α β` = (det Im Ω)^{1/2} |θ[α,β](0,Ω)|²; `thetaCharNormSq_zero` recovers
  `thetaNormSq`; `thetaCharNormSq_genus_zero` = 1 (the paper's genus-0 convention, automatic).
* `paperJ` (with the explicit factor 4 on both operators) and `naiveJ` (AtlasPort operators used
  as they stand); `paperJ_eq_naiveJ_add`: paperJ = naiveJ + 4 log 4 (ζ_S(0) + ½ ζ_O(0)), and
  `paperJ_eq_naiveJ_sub_four_log_two`: if ζ_S(0) = (g−1)/6 and ζ_O(0) = (1−g)/3 − 1 (Seeley +
  Gauss–Bonnet, h⁰(S) = 0), then **J_naive = J_paper + 4 log 2** (review M8), for every g.

No `sorry`, no axioms.
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

/-! ### Constant rescaling of a continued zeta function -/

/-- The continued zeta function of `c • Δ` from that of `Δ`: `c^{-s} ζ(s)`. -/
def rescaledZeta (c : ℝ) (ζ : ℂ → ℂ) (s : ℂ) : ℂ := (c : ℂ) ^ (-s) * ζ s

/-- The Dirichlet terms of `c • Δ`: `(c λ)^{-s} = c^{-s} λ^{-s}` for `c, λ ≥ 0`. -/
theorem rescaled_term {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) (s : ℂ) :
    (((c * lam : ℝ)) : ℂ) ^ (-s) = (c : ℂ) ^ (-s) * (lam : ℂ) ^ (-s) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc hlam]

theorem rescaledZeta_hasDerivAt {c : ℝ} (hc : 0 < c) {ζ : ℂ → ℂ} {ζ' : ℂ}
    (h : HasDerivAt ζ ζ' 0) :
    HasDerivAt (rescaledZeta c ζ) (-(Real.log c : ℂ) * ζ 0 + ζ') 0 := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hp : HasDerivAt (fun s : ℂ => (c : ℂ) ^ (-s))
      ((c : ℂ) ^ (-(0 : ℂ)) * Complex.log c * (-1)) 0 :=
    (hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl hc0)
  have hm := hp.mul h
  unfold rescaledZeta
  convert hm using 1
  rw [← Complex.ofReal_log hc.le]
  simp

theorem rescaledZeta_zero (c : ℝ) (ζ : ℂ → ℂ) : rescaledZeta c ζ 0 = ζ 0 := by
  simp [rescaledZeta]

/-! ### The rescaled AtlasPort determinant and the scaling lemma -/

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The continued spectral zeta function of `c • Δ`, Δ the AtlasPort operator `∂̄*∂̄`. -/
def scaledSpectralZeta (c : ℝ) : ℂ → ℂ :=
  rescaledZeta c (complexFibreIntegratedSpectralZeta 𝔛 P A H)

/-- On `Re s > 1` it is the Dirichlet series of the rescaled positive spectrum `c λ_i`. -/
theorem scaledSpectralZeta_eq_tsum {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re) :
    scaledSpectralZeta 𝔛 P A H c s =
      ∑' i : HeatZetaBridge.PositiveIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H),
        (((c * complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i.val : ℝ)) :
          ℂ) ^ (-s) := by
  rw [scaledSpectralZeta, rescaledZeta, complexFibreIntegratedSpectralZeta_eq_tsum 𝔛 P A H hs,
    ← tsum_mul_left]
  congr 1
  funext i
  rw [rescaled_term hc.le
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i.val)]

theorem complexFibreIntegratedSpectralZeta_hasDerivAt_zero :
    HasDerivAt (complexFibreIntegratedSpectralZeta 𝔛 P A H)
      (deriv (complexFibreIntegratedSpectralZeta 𝔛 P A H) 0) 0 :=
  (complexFibreIntegratedSpectralZeta_differentiable_zero 𝔛 P A H).hasDerivAt

theorem scaledSpectralZeta_deriv_zero {c : ℝ} (hc : 0 < c) :
    deriv (scaledSpectralZeta 𝔛 P A H c) 0 =
      -(Real.log c : ℂ) * (Lemma62Surface.zetaZero 𝔛 P A H : ℂ) +
        deriv (complexFibreIntegratedSpectralZeta 𝔛 P A H) 0 := by
  rw [scaledSpectralZeta, (rescaledZeta_hasDerivAt hc
    (complexFibreIntegratedSpectralZeta_hasDerivAt_zero 𝔛 P A H)).deriv,
    Lemma62Surface.zetaZero_eq]

/-- `det (c • Δ) := exp(-ζ_{cΔ}'(0))` (zero modes omitted, as for `Δ`). -/
def scaledZetaDeterminant (c : ℝ) : ℝ :=
  Real.exp (-(deriv (scaledSpectralZeta 𝔛 P A H c) 0).re)

theorem scaledZetaDeterminant_pos (c : ℝ) : 0 < scaledZetaDeterminant 𝔛 P A H c :=
  Real.exp_pos _

/-- `log det(cΔ) = log det Δ + ζ(0) log c`. -/
theorem log_scaledZetaDeterminant {c : ℝ} (hc : 0 < c) :
    Real.log (scaledZetaDeterminant 𝔛 P A H c) =
      Lemma62Surface.logDet 𝔛 P A H + Real.log c * Lemma62Surface.zetaZero 𝔛 P A H := by
  rw [scaledZetaDeterminant, Real.log_exp, scaledSpectralZeta_deriv_zero 𝔛 P A H hc,
    Lemma62Surface.logDet, complexFibreIntegratedZetaDeterminant_log]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- **Scaling lemma**: `det(c • Δ) = c^{ζ(0)} · det Δ`. -/
theorem scaledZetaDeterminant_eq_rpow {c : ℝ} (hc : 0 < c) :
    scaledZetaDeterminant 𝔛 P A H c =
      c ^ Lemma62Surface.zetaZero 𝔛 P A H * complexFibreIntegratedZetaDeterminant 𝔛 P A H := by
  have h0 := complexFibreIntegratedZetaDeterminant_pos 𝔛 P A H
  have h1 := scaledZetaDeterminant_pos 𝔛 P A H c
  have hr : 0 < c ^ Lemma62Surface.zetaZero 𝔛 P A H := Real.rpow_pos_of_pos hc _
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr (mul_pos hr h0))
  rw [log_scaledZetaDeterminant 𝔛 P A H hc, Real.log_mul hr.ne' h0.ne', Real.log_rpow hc,
    Lemma62Surface.logDet]
  ring

/-! ### The paper's operators: `4 • Δ` -/

/-- The factor between the paper's operators (Δ_O = d*d, Δ_S = 2Δ_∂̄ = D²) and AtlasPort's
`∂̄*∂̄`: exactly 4 (review M8; `ModelHeat/McKean.lean:14`). -/
def paperFactor : ℝ := 4

theorem paperFactor_pos : 0 < paperFactor := by norm_num [paperFactor]

/-- `log det` of the paper's operator `4 • Δ` (zero modes omitted). -/
def paperLogDet : ℝ := Real.log (scaledZetaDeterminant 𝔛 P A H paperFactor)

theorem paperLogDet_eq :
    paperLogDet 𝔛 P A H =
      Lemma62Surface.logDet 𝔛 P A H + Real.log 4 * Lemma62Surface.zetaZero 𝔛 P A H :=
  log_scaledZetaDeterminant 𝔛 P A H paperFactor_pos

/-- `ζ(0)` is unchanged by the rescaling. -/
theorem scaledSpectralZeta_zero (c : ℝ) :
    scaledSpectralZeta 𝔛 P A H c 0 = (Lemma62Surface.zetaZero 𝔛 P A H : ℂ) := by
  rw [scaledSpectralZeta, rescaledZeta_zero, Lemma62Surface.zetaZero_eq]

end ArithCoh.Archimedean.AtlasPort.PaperJ

/-! ### The theta term with characteristic -/

namespace ArithCoh.Jorgenson.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The summand of θ[α,β](0,Ω) = Σ_{n ∈ ℤ^g} exp(πi (n+α)ᵀΩ(n+α) + 2πi (n+α)ᵀβ). -/
def thetaCharTerm (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) (n : ι → ℤ) : ℂ :=
  cexp (π * I * ∑ i, ∑ j, ((n i : ℂ) + α i) * Ω i j * ((n j : ℂ) + α j) +
    2 * π * I * ∑ i, ((n i : ℂ) + α i) * β i)

/-- Theta constant with real characteristic `[α, β]`. -/
def riemannThetaChar (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) : ℂ := ∑' n, thetaCharTerm Ω α β n

/-- Jorgenson's norm (1.2) at the characteristic: (det Im Ω)^{1/2} |θ[α,β](0,Ω)|². -/
def thetaCharNormSq (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) : ℝ :=
  Real.sqrt (imMat Ω).det * ‖riemannThetaChar Ω α β‖ ^ 2

theorem thetaCharTerm_zero (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    thetaCharTerm Ω 0 0 n = thetaTerm Ω n := by
  simp [thetaCharTerm, thetaTerm]

/-- With zero characteristic this is `thetaNormSq`. -/
theorem thetaCharNormSq_zero (Ω : Matrix ι ι ℂ) : thetaCharNormSq Ω 0 0 = thetaNormSq Ω := by
  simp only [thetaCharNormSq, thetaNormSq, riemannThetaChar, riemannTheta, thetaCharTerm_zero]

/-- Genus zero: ‖θ‖² = 1, so log ‖θ‖² = 0, the paper's convention for P¹ (after Def. 1.3). -/
theorem thetaCharNormSq_genus_zero (Ω : Matrix (Fin 0) (Fin 0) ℂ) (α β : Fin 0 → ℝ) :
    thetaCharNormSq Ω α β = 1 := by
  simp [thetaCharNormSq, riemannThetaChar, thetaCharTerm, Matrix.det_isEmpty]

end ArithCoh.Jorgenson.Theta

/-! ### J -/

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

open ArithCoh.Jorgenson.Theta

variable {𝔐O 𝔐S : Type} [TopologicalSpace 𝔐O] [CompactSpace 𝔐O] [T2Space 𝔐O]
  [TopologicalSpace 𝔐S] [CompactSpace 𝔐S] [T2Space 𝔐S]
  (𝔛O : LineAtlas 𝔐O) (PO : ComplexFibreFiniteFramePartition 𝔛O)
  (AO : ComplexFibreSmoothAreaDensity 𝔛O) (HO : ComplexFibreSmoothLineCoefficientMetric 𝔛O)
  (𝔛S : LineAtlas 𝔐S) (PS : ComplexFibreFiniteFramePartition 𝔛S)
  (AS : ComplexFibreSmoothAreaDensity 𝔛S) (HS : ComplexFibreSmoothLineCoefficientMetric 𝔛S)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

/-- The paper's structure constant c_{Δ,µ} = log det*(4Δ_O) − log vol. -/
def paperStructureConst : ℝ :=
  paperLogDet 𝔛O PO AO HO - Real.log (Lemma62Surface.vol 𝔛O PO AO)

/-- **Jorgenson's J** (Theorem 1.2, (1.14)), in the paper's normalization:
`J = 4 [log det(4Δ_S) + ½ (log det*(4Δ_O) − log vol) − log ‖θ[α,β]‖²(0,Ω)]`.
The O-data `(𝔛O, PO, AO, HO)` (trivial line, unit metric) and the S-data `(𝔛S, PS, AS, HS)`
(the spin line with metric ρ^{1/2}) are AtlasPort inputs; on a surface they are built from one
area density (`SurfacePaperJ.lean`). The period matrix and characteristic are explicit inputs. -/
def paperJ : ℝ :=
  4 * (paperLogDet 𝔛S PS AS HS + paperStructureConst 𝔛O PO AO HO / 2 -
    Real.log (thetaCharNormSq Ω α β))

/-- The same expression with the AtlasPort operators `∂̄*∂̄` used as they stand (the trap). -/
def naiveJ : ℝ :=
  4 * (Lemma62Surface.logDet 𝔛S PS AS HS +
    (Lemma62Surface.logDet 𝔛O PO AO HO - Real.log (Lemma62Surface.vol 𝔛O PO AO)) / 2 -
    Real.log (thetaCharNormSq Ω α β))

theorem paperJ_eq_naiveJ_add :
    paperJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β =
      naiveJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β + 4 * Real.log 4 *
        (Lemma62Surface.zetaZero 𝔛S PS AS HS + Lemma62Surface.zetaZero 𝔛O PO AO HO / 2) := by
  unfold paperJ naiveJ paperStructureConst
  rw [paperLogDet_eq, paperLogDet_eq]
  ring

/-- **Review M8, formalized.** With the classical values ζ_S(0) = (g−1)/6 (h⁰(S) = 0) and
ζ_O(0) = (1−g)/3 − 1, the naive AtlasPort expression is off by exactly `4 log 2`, for every g. -/
theorem paperJ_eq_naiveJ_sub_four_log_two (g : ℝ)
    (hS : Lemma62Surface.zetaZero 𝔛S PS AS HS = (g - 1) / 6)
    (hO : Lemma62Surface.zetaZero 𝔛O PO AO HO = (1 - g) / 3 - 1) :
    paperJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β =
      naiveJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β - 4 * Real.log 2 := by
  rw [paperJ_eq_naiveJ_add, hS, hO,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

end ArithCoh.Archimedean.AtlasPort.PaperJ
