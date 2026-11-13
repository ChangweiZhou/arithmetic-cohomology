import FaltingsZetaGenericSections          -- (iii) on X_K: frrZ_H0Generic, faltingsZetaH0_eq_finrank_generic (this worker)
import RequestProject.Deligne.FRR.ZBaseChangeProduct

/-! # Row Z15 `hmul` from the compiled product inequality (worker wF1)

SOURCE ONLY / UNCOMPILED here (FRR's closure is not built on our side). Compiled core (milestone Z15B,
receipt `RECEIPT_2026-10-31_Z15B_basechange_product.txt`): `RequestProject/Deligne/FRR/ZBaseChangeProduct.lean`
(`frrZ_finrank_add_le_mul_of_baseChange`, from `frrVal_finrank_add_le_mul`). FRR names at gifted-allen 66c7f01f3.

* `frrZLK d hxV B = K·L(φ_D) ⊆ K(X)`, so `h⁰(D) = finrank_K (frrZLK d …)` (`faltingsZetaH0_eq_finrank_generic`).
* `frrZLK_mul_le`: `K·L(D) · K·L(E) ≤ K·L(D + E)` on the common cover of `frrZ_divisorSheaf_mul`.
* **`frrZ_hmul_of_rationalPlace`**: FRR's `hmul` (the input of `frrZetaFacts_of` /
  `faltingsZetaZ15_genericCurveFacts`), from
  - (iv)/(v) data: a field `K'/K`, a field `F'` over `K(X)` and `K'` with `K' ⊗_K K(X) ↪ F'` (`hdisj`), and a
    valuation `v` of `F'` trivial on `K'` with residue field `K'` (`hK`, `hres`). FRR's instance:
    `K'` = residue field of a closed point of `X_K` (finite over `K`), `F' = K'(X_{K'})`, `v` = order at the
    `K'`-rational point; `hdisj` is geometric integrality of `X_K` (`hGI` + `hSmooth`).
  - `hfin`: `K ⊗_{O_K} H⁰(X, O(D))` finite-dimensional (coherence of `H⁰` over `O_K`; FRR's
    `OKModel`/`OKDuality` carry this as `h0 : Module.Finite (𝓞 K) (HR …)` too). Only `D = κ` is used.
  These inputs are NOT yet produced on FRR's X_K; see docs/FALTINGS_FRR_ROWS.md § Z15 session 9.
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

/-- `K·L(φ_D) ⊆ K(X)`. -/
abbrev frrZLK (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    Submodule K C.X.functionField :=
  Submodule.span K (frrZRatSubmodule (frrZ_cover_generic hxV) (baseHom C.f) (frrZ_const_eq_germ C)
    (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) :
      Set C.X.functionField)

theorem frrZLK_mul_le (d e : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (BD : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (BE : ∀ p ∈ e.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (BDE : ∀ p ∈ (d + e).support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (hm : ∀ s t, ∃ u, ((frrZ_divisorSheaf_H0Equiv C hregular hdim (d + e) hxV BDE u : _) : C.X.functionField) =
        (frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV BD s : C.X.functionField) *
          (frrZ_divisorSheaf_H0Equiv C hregular hdim e hxV BE t : C.X.functionField)) :
    frrZLK C d hxV BD * frrZLK C e hxV BE ≤ frrZLK C (d + e) hxV BDE := by
  unfold frrZLK
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨u, hu⟩ := hm ((frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV BD).symm ⟨x, hx⟩)
    ((frrZ_divisorSheaf_H0Equiv C hregular hdim e hxV BE).symm ⟨y, hy⟩)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hu
  change x * y ∈ frrZRatSpace _ _ _
  rw [← hu]
  exact (frrZ_divisorSheaf_H0Equiv C hregular hdim (d + e) hxV BDE u).2

theorem frrZLK_fg_ne_bot (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (h : 0 < faltingsZetaH0 C hregular hdim d) :
    (frrZLK C d hxV B).FG ∧ frrZLK C d hxV B ≠ ⊥ := by
  rw [faltingsZetaH0_eq_finrank_generic C hregular hdim d hxV B] at h
  change 0 < Module.finrank K (frrZLK C d hxV B) at h
  refine ⟨Module.Finite.iff_fg.mp (Module.finite_of_finrank_pos h), fun hb => ?_⟩
  rw [hb, finrank_bot] at h
  exact lt_irrefl 0 h

/-- **`hmul` from a `K'`-rational place** (inputs (iv)/(v) and finiteness of `H⁰`, see the header). -/
theorem frrZ_hmul_of_rationalPlace (κ : RR.Prime C →₀ ℤ)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K K'] [Algebra K' F'] [Algebra C.X.functionField F']
    [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K C.X.functionField F']
    (hdisj : Function.Injective
      ((IsScalarTower.toAlgHom K C.X.functionField F').toLinearMap.liftBaseChange K'))
    (v : AddValuation F' (WithTop ℤ)) (hK : ∀ c : K', c ≠ 0 → v (algebraMap K' F' c) = 0)
    (hres : ∀ f g : F', f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K', v f < v (f - c • g))
    (hfin : ∀ d, Module.Finite K (K ⊗[𝓞 K] FaltingsZetaH0Lattice C hregular hdim d)) :
    ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1 := by
  intro d hd he
  obtain ⟨V, hxV, BD, BE, BDE, hm⟩ := frrZ_divisorSheaf_mul C hregular hdim d (κ - d)
  obtain ⟨hDf, hD0⟩ := frrZLK_fg_ne_bot C hregular hdim d hxV BD hd
  obtain ⟨hEf, hE0⟩ := frrZLK_fg_ne_bot C hregular hdim (κ - d) hxV BE he
  haveI : Module.Finite K (frrZLK C (d + (κ - d)) hxV BDE) :=
    Module.Finite.equiv (frrZ_H0Generic C hregular hdim (d + (κ - d)) hxV BDE)
  have key := frrZ_finrank_add_le_mul_of_baseChange hdisj v hK hres _ _ hDf hEf hD0 hE0
  have hle := Submodule.finrank_mono (frrZLK_mul_le C hregular hdim d (κ - d) hxV BD BE BDE hm)
  have hκ : faltingsZetaH0 C hregular hdim κ = faltingsZetaH0 C hregular hdim (d + (κ - d)) := by
    rw [add_sub_cancel]
  unfold frrZLK at key hle
  rw [hκ, faltingsZetaH0_eq_finrank_generic C hregular hdim d hxV BD,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (κ - d) hxV BE,
    faltingsZetaH0_eq_finrank_generic C hregular hdim (d + (κ - d)) hxV BDE]
  omega

end ArithCoh.Faltings.Zeta
