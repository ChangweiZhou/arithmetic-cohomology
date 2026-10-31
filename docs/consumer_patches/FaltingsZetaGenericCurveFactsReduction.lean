import FaltingsZetaCorollary                -- `FaltingsZetaGenericCurveFacts` (rr/FaltingsZetaCorollary.lean:105 at 1b7722d70)
import FaltingsOriginalNativeUnitRankSeed   -- `originalNativeUnitH0_rank` (FRR, SOURCE ONLY / UNCOMPILED at 1b7722d70)
import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing  -- `finiteGenericDegreeHom`
import RequestProject.Deligne.FRR.ZCliffordProduct

/-! # `FaltingsZetaGenericCurveFacts`: what is discharged and what each field reduces to (worker wF1)

SOURCE ONLY / UNCOMPILED (FRR's closure of `FaltingsZetaCorollary` is not built on our side). Our compiled
core is `RequestProject/Deligne/FRR/ZCliffordProduct.lean` (receipt `RECEIPT_2026-10-31_Z15C_clifford_product.txt`).

* `h0_unit`. As stated (no hypothesis on `X_K`), the field is NOT a theorem: for `L/K` finite with `L ≠ K`,
  `X = ℙ¹_{𝓞_L}` is an integral projective flat relative curve over `𝓞_K` with `H⁰(X_K, O) = L`, so
  `originalHRRank C O 0 = [L : K] ≠ 1`. With FRR's own hypotheses `hSmooth`, `hGI` it is FRR's
  `originalNativeUnitH0_rank` (`frrZetaFacts_h0_unit` below). FRR must thread `σ`, `hSmooth`, `hGI` into the
  places that build an `hF : FaltingsZetaGenericCurveFacts`.
* `serre`. FRR's named duality Prop `ArakelovAlgebraicSerreDualityRank` (rr/FaltingsArakelovAdmissibleOmegaGaga.lean:169)
  is only the `D = 0` case `h¹(O) = h⁰(ω)`; `serre` needs duality for every `O(D)`. `frrZetaFacts_serre_of` is the
  exact reduction: duality `h¹(D) = h⁰(κ − D)` for one divisor `κ` of degree `2g − 2`, and `h⁰(D) = 0` for `deg D < 0`.
* `clifford`. `frrZetaFacts_clifford_of`: from `h0_unit`, the same duality, `h⁰(κ) = g`, and the product
  inequality `h⁰(D) + h⁰(κ − D) ≤ h⁰(κ) + 1` (both positive), via our compiled `frrClifford_of_product`.
  The product inequality itself is our compiled `frrVal_finrank_add_le_mul` applied to `V = H⁰(D)`,
  `W = H⁰(κ − D)` inside the function field of `X_{K'}`, `K'/K` finite with `X(K') ≠ ∅`, after flat base change
  of `originalHRRank` (consumer patch FaltingsRRBaseChangeFinrank.lean); the identification of FRR's
  `divisorSheaf` sections with `{f : D + div f ≥ 0}` and `V·W ⊆ H⁰(D + E)` are FRR-side and not yet written.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

theorem frrZetaFacts_h0_unit (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 = 1 :=
  originalNativeUnitH0_rank C σ hSmooth hGI

theorem frrZetaDegree_sub (a b : RR.Prime C →₀ ℤ) :
    faltingsZetaDegree C hregular hdim (a - b) =
      faltingsZetaDegree C hregular hdim a - faltingsZetaDegree C hregular hdim b :=
  (finiteGenericDegreeHom (RR.primeGenericDegree C hregular hdim)).map_sub a b

/-- **Reduction of `serre`** to duality for all `O(D)` and vanishing of `h⁰` in negative degree. -/
theorem frrZetaFacts_serre_of (κ : RR.Prime C →₀ ℤ)
    (hκ : faltingsZetaDegree C hregular hdim κ = 2 * (faltingsZetaGenus C : ℝ) - 2)
    (hdual : ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d))
    (hneg : ∀ d, faltingsZetaDegree C hregular hdim d < 0 → faltingsZetaH0 C hregular hdim d = 0)
    (d : RR.Prime C →₀ ℤ)
    (hd : 2 * (faltingsZetaGenus C : ℝ) - 2 < faltingsZetaDegree C hregular hdim d) :
    faltingsZetaH1 C hregular hdim d = 0 := by
  rw [hdual]
  exact hneg _ (by rw [frrZetaDegree_sub, hκ]; linarith)

/-- **Reduction of `clifford`** to `h0_unit`, duality, `h⁰(κ) = g` and the product inequality. -/
theorem frrZetaFacts_clifford_of (κ : RR.Prime C →₀ ℤ)
    (h0 : originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 = 1)
    (hdual : ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d))
    (hκ0 : faltingsZetaH0 C hregular hdim κ = faltingsZetaGenus C)
    (hmul : ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1)
    (d : RR.Prime C →₀ ℤ) (hd0 : 0 ≤ faltingsZetaDegree C hregular hdim d)
    (hd : faltingsZetaDegree C hregular hdim d ≤ 2 * (faltingsZetaGenus C : ℝ) - 2) :
    2 * (faltingsZetaH0 C hregular hdim d : ℝ) ≤ faltingsZetaDegree C hregular hdim d + 2 := by
  have he := faltingsZeta_euler C hregular hdim d
  rw [hdual, h0] at he
  refine ArithCoh.Deligne.FRR.frrClifford_of_product _ _ (faltingsZetaGenus C) _ ?_
    (fun a b => hκ0 ▸ hmul d a b) hd0 hd
  push_cast at he; linarith

end ArithCoh.Faltings.Zeta
