import FaltingsZetaProductInputs            -- `frrZ_hfin` (FRR, rr/FaltingsZetaProductInputs.lean at 386f4d49b)
import RequestProject.Deligne.FRR.ZProductOfDVR  -- compiled core, milestone Z15E

/-! # Row Z15 `hmul` from a DVR of `K(X)` with residue field `K'` (worker wF1)

SOURCE ONLY / UNCOMPILED here (FRR's `rr/` closure is not built on our side); it is FRR's compiled
`frrZ_hmul_of_rationalPlace` (rr/FaltingsZetaProductInequality.lean at 386f4d49b) with the data
(K', F', `hdisj`, v, `hK`, `hres`) replaced by the compiled `frrZ_finrank_add_le_mul_of_dvr`
(milestone Z15E, receipt `RECEIPT_2026-10-31_Z15E_product_of_dvr.txt`), and `hfin` by FRR's `frrZ_hfin`.

**`frrZ_hmul_of_dvr`**: FRR's `hmul` from
* a DVR `O` with `K ⊆ O ⊆ K(X) = Frac O` (`IsScalarTower K O K(X)` for FRR's `frrZConstAlgebraK`) and a
  surjective `K`-algebra map `π : O ↠ K'` onto a finite extension `K'/K` (separability is automatic, `K` has
  characteristic 0). FRR's instance: `O` = the stalk of `C.X` at `genericFibreι C x` for the closed point
  `x` of `genericFibre_exists_closedPoint_finite` (a horizontal height-one point: a DVR by `hregular`),
  `K' = κ(x)`, `π` the residue map;
* (iv-b) `IsDomain (K(X) ⊗_K K')` (geometric integrality of `X_K` at its generic point, from `hGI`).
These two are the remaining open inputs (see docs/FALTINGS_FRR_ROWS.md § Z15 session 10).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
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

/-- **`hmul` from a DVR of `K(X)` with residue field `K'`** and (iv-b) `K(X) ⊗_K K'` a domain. -/
theorem frrZ_hmul_of_dvr (κ : RR.Prime C →₀ ℤ) {O K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O C.X.functionField] [IsFractionRing O C.X.functionField]
    [Algebra K O] [IsScalarTower K O C.X.functionField] [Field K'] [Algebra K K'] [FiniteDimensional K K']
    {π : O →ₐ[K] K'} (hπ : Function.Surjective π) [IsDomain (C.X.functionField ⊗[K] K')] :
    ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1 := by
  haveI := frrZ_hfin C hregular hdim
  intro d hd he
  obtain ⟨V, hxV, BD, BE, BDE, hm⟩ := frrZ_divisorSheaf_mul C hregular hdim d (κ - d)
  obtain ⟨hDf, hD0⟩ := frrZLK_fg_ne_bot C hregular hdim d hxV BD hd
  obtain ⟨hEf, hE0⟩ := frrZLK_fg_ne_bot C hregular hdim (κ - d) hxV BE he
  haveI : Module.Finite K (frrZLK C (d + (κ - d)) hxV BDE) :=
    Module.Finite.equiv (frrZ_H0Generic C hregular hdim (d + (κ - d)) hxV BDE)
  have key := frrZ_finrank_add_le_mul_of_dvr hπ _ _ hDf hEf hD0 hE0
  have hle := Submodule.finrank_mono (frrZLK_mul_le C hregular hdim d (κ - d) hxV BD BE BDE hm)
  have hκ : faltingsZetaH0 C hregular hdim κ = faltingsZetaH0 C hregular hdim (d + (κ - d)) := by
    rw [add_sub_cancel]
  unfold frrZLK at key hle
  rw [hκ, faltingsZetaH0_eq_finrank_generic C hregular hdim d hxV BD,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (κ - d) hxV BE,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (d + (κ - d)) hxV BDE]
  omega

end ArithCoh.Faltings.Zeta
