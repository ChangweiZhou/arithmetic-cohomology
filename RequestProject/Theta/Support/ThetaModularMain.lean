module

public import RequestProject.Theta.Support.ThetaModularAssembly
public import RequestProject.Theta.Support.ThetaModularCharacterization
public import RequestProject.Theta.Support.ThetaModularL2

/-!
# Marking independence of `‖θ‖` on `Pic_{g−1}` (Faltings support, item 2)

* **`thetaNormLatticeIsometry`**: the analytic core `ThetaNormLatticeIsometry ι` holds for every
  finite `ι`: if `L` (inverse `L'`) maps the period lattice of `Ω` onto that of `Ω'` and
  `Im Ω' = L (Im Ω) Lᴴ`, then `‖θ‖_{Ω'}(Lz) = ‖θ‖_Ω(z + s)` for some `s`. This is the
  `Sp(2g, ℤ)`-transformation law of `‖θ‖` (up to the characteristic shift), proved without
  generators of `Sp(2g, ℤ)` and without the eighth root of unity:
  1. `e^{-π yᵀY⁻¹y} = e^{-π(ᵗz̄Y⁻¹z)/2} |e^{π zᵀY⁻¹z / 2}|` and `Im Ω' = L (Im Ω) Lᴴ` show that
     `F(z) = θ_{Ω'}(Lz) e^{(π/2)(B'(Lz) − B(z))}` (`B(z) = zᵀY⁻¹z`) is entire with
     `e^{-π yᵀY⁻¹y}|F(z)| = det(Y')^{-1/4} ‖θ‖_{Ω'}(Lz)`, which is invariant under `ℤ^g + Ωℤ^g`;
  2. the characterisation `exists_eq_mul_thetaNorm` gives `‖θ‖_{Ω'}(Lz) = c ‖θ‖_Ω(z + s)`;
  3. `eq_one_of_thetaNorm_eq_mul` (Haar measure on the Jacobians) gives `c = 1`.
* **`NondegChainMarking.RiemannClassical.change_marking'`** and
  **`NondegChainMarking.thetaNormPic_change_marking`**: for two non-degenerate chain markings
  `m, m'` of the same surface (with the classical inputs), `thetaNormPic` does not depend on the
  marking.
* On `X_σ`: **`xSigmaThetaNormPic_change_marking`**: the θ-norm on `Pic_{g−1}(X_σ)` computed with
  the chosen marking `xSigmaMarking` agrees with the one computed with any other non-degenerate
  chain marking of rank `g`.
-/

@[expose] public noncomputable section

open Complex Matrix Set
open scoped Real ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The weight as a Hermitian minus a holomorphic quadratic form -/

/-- `(Im Ω)⁻¹` as a complex matrix. -/
abbrev invImC (Ω : Matrix ι ι ℂ) : Matrix ι ι ℂ := ((imMat Ω)⁻¹).map ((↑) : ℝ → ℂ)

/-- The holomorphic quadratic form `zᵀ (Im Ω)⁻¹ z`. -/
def holQuad (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ := ∑ i, ∑ j, z i * invImC Ω i j * z j

/-- The Hermitian form `z̄ᵀ (Im Ω)⁻¹ z`. -/
def hermQuad (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ := star z ⬝ᵥ (invImC Ω *ᵥ z)

theorem thetaWeight_eq_herm_sub_hol (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaWeight Ω z = ((hermQuad Ω z).re - (holQuad Ω z).re) / 2 := by
  simp only [thetaWeight, hermQuad, holQuad, dotProduct, mulVec, Complex.re_sum, imVec,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem differentiable_holQuad (Ω : Matrix ι ι ℂ) : Differentiable ℂ (holQuad Ω) := by
  unfold holQuad
  fun_prop

theorem invImC_eq_inv {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    invImC Ω = ((imMat Ω).map ((↑) : ℝ → ℂ))⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hu := isUnit_det_imMat hΩ.2
  have := congrArg (fun A : Matrix ι ι ℝ => A.map (Complex.ofRealHom : ℝ →+* ℂ))
    (nonsing_inv_mul _ hu)
  simp only [Matrix.map_mul] at this
  simpa [Matrix.map_one] using this

theorem hermQuad_change {Ω Ω' L L' : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (hΩ' : IsSiegel Ω')
    (hLL' : L * L' = 1) (hL'L : L' * L = 1)
    (hY : (imMat Ω').map ((↑) : ℝ → ℂ) = L * (imMat Ω).map ((↑) : ℝ → ℂ) * Lᴴ) (z : ι → ℂ) :
    hermQuad Ω' (L *ᵥ z) = hermQuad Ω z := by
  have hLi : L⁻¹ = L' := Matrix.inv_eq_right_inv hLL'
  have hLHi : (Lᴴ)⁻¹ = L'ᴴ := Matrix.inv_eq_right_inv (by
    rw [← Matrix.conjTranspose_mul, hL'L, Matrix.conjTranspose_one])
  have hA : invImC Ω' = L'ᴴ * invImC Ω * L' := by
    rw [invImC_eq_inv hΩ', invImC_eq_inv hΩ, hY, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hLi,
      hLHi, Matrix.mul_assoc]
  rw [hermQuad, hermQuad, hA, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hL'L, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hL'L, Matrix.conjTranspose_one,
    Matrix.one_mul]

/-! ### The analytic core -/

/-- **The transformation law of `‖θ‖`** under an isomorphism of principally polarised complex
tori (the analytic core of marking independence). -/
theorem thetaNormLatticeIsometry : ThetaNormLatticeIsometry ι := by
  intro Ω Ω' L L' hΩ hΩ' hLL' hL'L hL hL' hY
  set F : (ι → ℂ) → ℂ := fun z => riemannTheta Ω' (L *ᵥ z) *
    cexp (π / 2 * (holQuad Ω' (L *ᵥ z) - holQuad Ω z))
  have hlin : Differentiable ℂ fun z : ι → ℂ => L *ᵥ z :=
    (Matrix.mulVecLin L).toContinuousLinearMap.differentiable
  have hF : Differentiable ℂ F :=
    ((riemannTheta_differentiable hΩ'.2).comp hlin).mul
      ((((differentiable_holQuad Ω').comp hlin).sub (differentiable_holQuad Ω)).const_mul
        _).cexp
  have hd' : 0 < (imMat Ω').det ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ'.2.det_pos _
  -- `e^{-πw(z)} |F(z)| = det(Y')^{-1/4} ‖θ‖_{Ω'}(Lz)`
  have hN : ∀ z, Real.exp (-π * thetaWeight Ω z) * ‖F z‖ =
      thetaNorm Ω' (L *ᵥ z) / (imMat Ω').det ^ (1 / 4 : ℝ) := by
    intro z
    rw [thetaNorm, eq_div_iff hd'.ne']
    simp only [F, norm_mul, Complex.norm_exp]
    rw [thetaWeight_eq_herm_sub_hol Ω, thetaWeight_eq_herm_sub_hol Ω',
      hermQuad_change hΩ hΩ' hLL' hL'L hY]
    have : (π / 2 * (holQuad Ω' (L *ᵥ z) - holQuad Ω z) : ℂ).re =
        π / 2 * ((holQuad Ω' (L *ᵥ z)).re - (holQuad Ω z).re) := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [this]
    have e : Real.exp (-π * (((hermQuad Ω z).re - (holQuad Ω z).re) / 2)) *
        Real.exp (π / 2 * ((holQuad Ω' (L *ᵥ z)).re - (holQuad Ω z).re)) =
        Real.exp (-π * (((hermQuad Ω z).re - (holQuad Ω' (L *ᵥ z)).re) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-π * (((hermQuad Ω z).re - (holQuad Ω z).re) / 2)) *
          (‖riemannTheta Ω' (L *ᵥ z)‖ *
            Real.exp (π / 2 * ((holQuad Ω' (L *ᵥ z)).re - (holQuad Ω z).re))) *
          (imMat Ω').det ^ (1 / 4 : ℝ)
        = (imMat Ω').det ^ (1 / 4 : ℝ) *
          (Real.exp (-π * (((hermQuad Ω z).re - (holQuad Ω z).re) / 2)) *
            Real.exp (π / 2 * ((holQuad Ω' (L *ᵥ z)).re - (holQuad Ω z).re))) *
          ‖riemannTheta Ω' (L *ᵥ z)‖ := by ring
      _ = _ := by rw [e]
  have hper : ∀ v ∈ periodLattice Ω, ∀ z,
      Real.exp (-π * thetaWeight Ω (z + v)) * ‖F (z + v)‖ =
        Real.exp (-π * thetaWeight Ω z) * ‖F z‖ := by
    intro v hv z
    rw [hN, hN, mulVec_add, thetaNorm_add_periodLattice hΩ' _ (hL v hv)]
  obtain ⟨c, s, hcs⟩ := exists_eq_mul_thetaNorm hΩ hF hper
  have hmain : ∀ z, thetaNorm Ω' (L *ᵥ z) =
      ((imMat Ω').det ^ (1 / 4 : ℝ) * c) * thetaNorm Ω (z + s) := by
    intro z
    have := hcs z
    rw [hN, div_eq_iff hd'.ne'] at this
    rw [this]
    ring
  have h1 := eq_one_of_thetaNorm_eq_mul hΩ hΩ' hLL' hL hL' hmain
  refine ⟨s, fun z => ?_⟩
  rw [hmain, h1, one_mul]

/-! ### Marking independence -/

universe u w

open ArithCoh.Jorgenson.Surface

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] {p₀ : M}

namespace NondegChainMarking

/-- **The classical inputs (Riemann's theorem, trivial stabiliser of `Θ`, Jacobi inversion) do
not depend on the marking.** -/
theorem RiemannClassical.change_marking' {m : NondegChainMarking S κ}
    (h : RiemannClassical m p₀) (m' : NondegChainMarking S κ) : RiemannClassical m' p₀ :=
  RiemannClassical.change_marking thetaNormLatticeIsometry h m'

/-- **Marking independence of `‖θ‖` on `Pic_{g−1}`**: for two non-degenerate chain markings of
the same surface, `‖θ‖(P₁ + … + P_g − Q)` is the same. -/
theorem thetaNormPic_change_marking {m m' : NondegChainMarking S κ}
    (h : RiemannClassical m p₀) (h' : RiemannClassical m' p₀) (P : Fin (genus S) → M) (Q : M) :
    thetaNormPic h' P Q = thetaNormPic h P Q :=
  thetaNormPic_change_marking_of thetaNormLatticeIsometry h h' P Q

end NondegChainMarking

/-! ### On `X_σ` -/

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance thetaModularXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance thetaModularXSigmaCompact :
    CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance thetaModularXSigmaT2 :
    T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **Marking independence on `X_σ`**: the θ-norm on `Pic_{g−1}(X_σ)` computed with the chosen
marking `xSigmaMarking` equals the one computed with any non-degenerate chain marking `m'` of
rank `g`. -/
theorem xSigmaThetaNormPic_change_marking
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ))
    {p₀ : ArithCoh.Archimedean.ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarking (hSmooth := hSmooth) (P := P) hConnected).RiemannClassical p₀)
    (m' : NondegChainMarking (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)
      (Fin (genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P))))
    (h' : haveI := hConnected; m'.RiemannClassical p₀)
    (Pt : Fin (genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) →
      ArithCoh.Archimedean.ComplexRationalPoint C σ)
    (Q : ArithCoh.Archimedean.ComplexRationalPoint C σ) :
    (haveI := hConnected; NondegChainMarking.thetaNormPic h' Pt Q) =
      (haveI := hConnected; NondegChainMarking.thetaNormPic h Pt Q) := by
  haveI := hConnected
  exact NondegChainMarking.thetaNormPic_change_marking h h' Pt Q

end XSigma

end ArithCoh.Theta
