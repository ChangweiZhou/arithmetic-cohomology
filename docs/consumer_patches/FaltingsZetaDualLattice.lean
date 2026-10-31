import FaltingsZetaProductOfClosedPoint      -- this worker (uncompiled): frrZetaFacts_of_dual
import RequestProject.Deligne.FRR.ZDualLatticeTrace  -- compiled core, milestone Z15L

/-! # Row Z15 `hdual`: reduction to the two-chart lattice model of `X_K` (worker wF1)

SOURCE ONLY / UNCOMPILED here (FRR's `rr/` closure is not built on our side). The compiled core is
milestone Z15L (receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15L_dual_lattice.txt`):
**`zd_lattice_h1_eq_h0_dual`**: for any field `k` (here `k = K`, the number field), `k ⊆ E ⊆ F`
(`F = K(X)`, `E ⊇ K(x)`, `F/E` finite separable), `x ∈ Eˣ` transcendental over `K`, and `E`-bases
`b₀, b₁` of `F` glued by `b₁ = b₀·g`, `g ∈ GL_r(K[x^±])`:
`h¹(Σ K[x]b₀ᵢ, Σ K[y]b₁ⱼ) = h⁰(Σ K[x]b₀^∨ᵢ, Σ K[y]x⁻²b₁^∨ⱼ)` (Čech, inclusions in `F`), and the dual
lattices are the trace duals (`zd_mem_lat_traceDual_iff`, `zd_mem_lat_dual1_iff`), chartwise `I⁻¹·Oᵛ`
(`zd_traceDual_mul`). No algebraic closure, no Kähler differentials, no complex fibre: it works on `X_K`.

* **`frrZ_hdual_of_latticeModel`**: FRR's `hdual` from `hx` and, for each finite divisor `d`, a lattice
  model `(b₀, b₁, g)` with the two comparisons
  - `hD1`: `faltingsZetaH1 d = dim_K` of the Čech `H¹` of the lattice bundle (FRR's `HR … 1` of `O(D)`,
    tensored to `K`, computed on two affine charts `U₀ = X_K ∖ {x = ∞}`, `U₁ = X_K ∖ {x = 0}` of `X_K`
    with `Γ(U₀, O(D)) = Σ K[x]b₀ᵢ`, `Γ(U₁, O(D)) = Σ K[y]b₁ⱼ`);
  - `hD0`: `faltingsZetaH0 (κ − d) = dim_K` of the Čech `H⁰` of the dual lattice bundle (by session 9,
    `faltingsZetaH0_eq_finrank_generic`, the left side is `dim_K {f : (κ − D + div f)_hor ≥ 0}`, and the
    right side is `Σ K[x]b₀^∨ ∩ Σ K[y]x⁻²b₁^∨ ⊆ K(X)`).
  These two comparisons are the remaining geometric inputs (exact list in docs/FALTINGS_FRR_ROWS.md,
  § Z15 session 12); they are NOT supplied here.
* `frrZetaFacts_of_latticeModel`: `FaltingsZetaGenericCurveFacts` from that model (via
  `frrZetaFacts_of_dual`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Deligne ArithCoh.Deligne.FRR
open scoped Classical

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

variable {E : Type} [Field E] [Algebra K E] [Algebra E C.X.functionField]
  [IsScalarTower K E C.X.functionField] [FiniteDimensional E C.X.functionField]
  [Algebra.IsSeparable E C.X.functionField]

/-- **`hdual` from a two-chart lattice model of `X_K`** (the comparisons `hD` are the open inputs). -/
theorem frrZ_hdual_of_latticeModel (κ : RR.Prime C →₀ ℤ) {x : Eˣ} (hx : Transcendental K (x : E))
    (hD : ∀ d : RR.Prime C →₀ ℤ, ∃ (r : ℕ) (b0 b1 : Basis (Fin r) E C.X.functionField)
      (g g' : Matrix (Fin r) (Fin r) (LaurentPolynomial K)) (hgg : g * g' = 1) (hg'g : g' * g = 1)
      (hg : ∀ j, b1 j = ∑ i, zdφ01 K x (g i j) • b0 i),
      faltingsZetaH1 C hregular hdim d =
          finrank K (zdLat (zdφ01 K x) b0 ⧸ LinearMap.range (zdLatCech x hg)) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (LinearMap.ker (zdLatCech x (zd_dual_transition hgg hg)))) :
    ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d) := by
  intro d
  obtain ⟨r, b0, b1, g, g', hgg, hg'g, hg, h1, h0⟩ := hD d
  rw [h1, h0]
  exact zd_lattice_h1_eq_h0_dual hx hgg hg'g hg

/-- `FaltingsZetaGenericCurveFacts` from the two-chart lattice model. -/
theorem frrZetaFacts_of_latticeModel (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) (κ : RR.Prime C →₀ ℤ) {x : Eˣ}
    (hx : Transcendental K (x : E))
    (hD : ∀ d : RR.Prime C →₀ ℤ, ∃ (r : ℕ) (b0 b1 : Basis (Fin r) E C.X.functionField)
      (g g' : Matrix (Fin r) (Fin r) (LaurentPolynomial K)) (hgg : g * g' = 1) (hg'g : g' * g = 1)
      (hg : ∀ j, b1 j = ∑ i, zdφ01 K x (g i j) • b0 i),
      faltingsZetaH1 C hregular hdim d =
          finrank K (zdLat (zdφ01 K x) b0 ⧸ LinearMap.range (zdLatCech x hg)) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (LinearMap.ker (zdLatCech x (zd_dual_transition hgg hg)))) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of_dual C hregular hdim σ hSmooth hGI κ
    (frrZ_hdual_of_latticeModel C hregular hdim κ hx hD)

end ArithCoh.Faltings.Zeta
