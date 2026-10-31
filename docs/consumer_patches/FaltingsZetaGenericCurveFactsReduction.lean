import FaltingsZetaCorollary                -- `FaltingsZetaGenericCurveFacts` (rr/FaltingsZetaCorollary.lean:105 at 1b7722d70)
import FaltingsOriginalNativeUnitRankSeed   -- `originalNativeUnitH0_rank` (FRR, SOURCE ONLY / UNCOMPILED at 1b7722d70)
import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing  -- `finiteGenericDegreeHom`
import RequestProject.Deligne.FRR.ZCliffordProduct
import FaltingsZetaH0NegativeDegree         -- (ii) `faltingsZetaH0_eq_zero_of_degree_neg` (this worker, consumer patch)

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
  of `originalHRRank` (consumer patch FaltingsRRBaseChangeFinrank.lean). The identification
  `H⁰(X, O(D)) ≃+ L(φ_D)`, `L(φ_D) ⊆ {f : D + div f ≥ 0}` and `H⁰(D)·H⁰(E) ⊆ H⁰(D + E)` are in
  FaltingsZetaH0NegativeDegree.lean (session 8).
* **Final discharge shape** (FRR's request, session 8): `frrZetaFacts_of σ hSmooth hGI κ hdual hmul :
  FaltingsZetaGenericCurveFacts C hregular hdim`. `h0_unit` is FRR's `originalNativeUnitH0_rank`; the
  vanishing `h⁰(D) = 0` for `deg D < 0` is PROVED (`faltingsZetaH0_eq_zero_of_degree_neg`); `h⁰(κ) = g`
  and `deg κ = 2g − 2` are DERIVED from `hdual` and FRR's Euler formula. The two remaining inputs are
  exactly A06's all-`D` duality `hdual` and the product inequality `hmul` (= compiled
  `frrVal_finrank_add_le_mul` once (iv)/(v) land).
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

/-- `O(0) = O_X` for FRR's `divisorSheaf` (FRR's `RR.divisorSheaf_eq`, `RR.finiteSheafList_nil`). -/
theorem frrZetaDivisorSheaf_zero :
    RR.divisorSheaf C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) 0) =
      SheafOfModules.unit C.X.ringCatSheaf := by
  rw [RR.divisorSheaf_eq]
  change RR.finiteSheafList C hregular hdim 0 (0 : RR.Prime C →₀ ℤ).support.toList = _
  rw [Finsupp.support_zero, Finset.toList_empty, RR.finiteSheafList_nil]

/-- **Final discharge shape**: `hSmooth → hGI → FaltingsZetaGenericCurveFacts`, with A06's all-`D` duality
for one `κ` and the product inequality as the only remaining inputs. -/
theorem frrZetaFacts_of (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) (κ : RR.Prime C →₀ ℤ)
    (hdual : ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d))
    (hmul : ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1) :
    FaltingsZetaGenericCurveFacts C hregular hdim := by
  have h0 := frrZetaFacts_h0_unit C σ hSmooth hGI
  have hκ0 : faltingsZetaH0 C hregular hdim κ = faltingsZetaGenus C := by
    have h := hdual 0
    rw [sub_zero] at h
    rw [← h]
    show originalHRRank C (RR.divisorSheaf C hregular hdim (includeFinite _ _ 0)) 1 = _
    rw [frrZetaDivisorSheaf_zero]
    rfl
  have hκ1 : faltingsZetaH1 C hregular hdim κ = 1 := by
    rw [hdual κ, sub_self]
    show originalHRRank C (RR.divisorSheaf C hregular hdim (includeFinite _ _ 0)) 0 = 1
    rw [frrZetaDivisorSheaf_zero, h0]
  have hκ : faltingsZetaDegree C hregular hdim κ = 2 * (faltingsZetaGenus C : ℝ) - 2 := by
    have e := faltingsZeta_euler C hregular hdim κ
    rw [hκ0, hκ1, h0] at e
    push_cast at e
    linarith
  exact ⟨h0, frrZetaFacts_serre_of C hregular hdim κ hκ hdual
      (faltingsZetaH0_eq_zero_of_degree_neg C hregular hdim),
    frrZetaFacts_clifford_of C hregular hdim κ h0 hdual hκ0 hmul⟩

end ArithCoh.Faltings.Zeta
