import FaltingsZetaProductInputs            -- FRR (386f4d49b): genericFibre_exists_closedPoint_finite, frrZ_hfin
import FaltingsZetaGenericCurveFactsReduction  -- FRR: frrZetaFacts_of
import RequestProject.Deligne.FRR.ZClosedPointProduct  -- compiled core, milestone Z15F

/-! # Row Z15 `hmul` from `hGI` alone (worker wF1)

SOURCE ONLY / UNCOMPILED here (FRR's `rr/` closure is not built on our side). It is FRR's compiled
`frrZ_hmul_of_rationalPlace` pattern (as in our `FaltingsZetaProductOfDVR.frrZ_hmul_of_dvr`) with the
product inequality supplied by the compiled **`frrZ_finrank_add_le_mul_of_closedPoint`** (milestone Z15F,
receipt `RECEIPT_2026-10-31_Z15F_closed_point_product.txt`), instantiated at
`R = 𝓞 K`, `f = C.f` (so `frrZGenFib K C.f` is `genericFibre C`, `frrZGenBase K` is `genericBaseMap K`,
`pullback.snd` is `genericFibreMap C`), `c = RR.actualRRConst C` (so the `K`-action on `K(X)` is exactly
`frrZConstAlgebraK`), and the closed point `x`, `φ` of FRR's `genericFibre_exists_closedPoint_finite`.
The scheme inputs are discharged by FRR's/Mathlib's: `originalProjectiveCurve_isLocallyNoetherian`,
`C.proper` (universally closed), `NumberField.RingOfIntegers.not_isField`, `C.relDimOne`, and
`RR.actualRRConst_eq_algebraMap` (`hcb`: `germ ⊤ y (actualRRBaseConst C r)` is our `frrZBaseGerm C.f y r`,
definitionally).

* **`frrZ_hmul_of_closedPoint`**: FRR's `hmul` from `hGI` alone.
* **`frrZetaFacts_of_dual`**: `FaltingsZetaGenericCurveFacts` from `σ, hSmooth, hGI, κ, hdual` (`hmul`
  discharged). The only remaining input of Z15's curve facts is `hdual` (A06, all-D duality).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.CanonicalCartier ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Deligne.FRR
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- **FRR's `hmul` from geometric irreducibility of `X_K`.** -/
theorem frrZ_hmul_of_closedPoint (hGI : GeometricallyIrreducible (genericFibreMap C))
    (κ : RR.Prime C →₀ ℤ) :
    ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1 := by
  haveI := frrZ_hfin C hregular hdim
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI := C.proper
  obtain ⟨x, hx, φ, hφ, hfin⟩ := genericFibre_exists_closedPoint_finite C hGI
  have hprod := frrZ_finrank_add_le_mul_of_closedPoint (R := 𝓞 K) K C.f
    (NumberField.RingOfIntegers.not_isField K) (C.relDimOne _) hdim hregular hGI
    (RR.actualRRConst C) (RR.actualRRConst_injective C)
    (fun y r => RR.actualRRConst_eq_algebraMap C y r) x hx φ hφ hfin
  intro d hd he
  obtain ⟨V, hxV, BD, BE, BDE, hm⟩ := frrZ_divisorSheaf_mul C hregular hdim d (κ - d)
  obtain ⟨hDf, hD0⟩ := frrZLK_fg_ne_bot C hregular hdim d hxV BD hd
  obtain ⟨hEf, hE0⟩ := frrZLK_fg_ne_bot C hregular hdim (κ - d) hxV BE he
  haveI : Module.Finite K (frrZLK C (d + (κ - d)) hxV BDE) :=
    Module.Finite.equiv (frrZ_H0Generic C hregular hdim (d + (κ - d)) hxV BDE)
  have key := hprod _ _ hDf hEf hD0 hE0
  have hle := Submodule.finrank_mono (frrZLK_mul_le C hregular hdim d (κ - d) hxV BD BE BDE hm)
  have hκ : faltingsZetaH0 C hregular hdim κ = faltingsZetaH0 C hregular hdim (d + (κ - d)) := by
    rw [add_sub_cancel]
  unfold frrZLK at key hle
  rw [hκ, faltingsZetaH0_eq_finrank_generic C hregular hdim d hxV BD,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (κ - d) hxV BE,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (d + (κ - d)) hxV BDE]
  omega

/-- **`FaltingsZetaGenericCurveFacts` from `hdual`** (`hmul` discharged by `frrZ_hmul_of_closedPoint`). -/
theorem frrZetaFacts_of_dual (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) (κ : RR.Prime C →₀ ℤ)
    (hdual : ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d)) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of C hregular hdim σ hSmooth hGI κ hdual (frrZ_hmul_of_closedPoint C hregular hdim hGI κ)

end ArithCoh.Faltings.Zeta

#print axioms ArithCoh.Faltings.Zeta.frrZ_hmul_of_closedPoint
#print axioms ArithCoh.Faltings.Zeta.frrZetaFacts_of_dual
