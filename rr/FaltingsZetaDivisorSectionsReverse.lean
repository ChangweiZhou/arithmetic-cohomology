import FaltingsZetaH0NegativeDegree       -- frrZ_ordAt_phi, frrZ_mem_L_effective, frrZ_divisorSheaf_H0Equiv (this worker)
import FaltingsCanonicalCartierKrullStep  -- frrCanonical_stalk_uniqueFactorization, frrCanonical_span_prime_height
import RequestProject.Deligne.FRR.ZNormalSections

/-! # Row Z15 (iii) completed on FRR's surface: `H⁰(X, O(D)) = {f : D + div f ≥ 0} ∪ {0}`

SOURCE ONLY / UNCOMPILED here (FRR's closure is not built on our side). Compiled core:
`RequestProject/Deligne/FRR/ZNormalSections.lean` (receipt `RECEIPT_2026-10-31_Z15N_normal_sections.txt`).

* `frrZ_ordAt_mem_stalk`: `ord_q a ≥ 0 ⇒ a ∈ O_{X,q}` (`frrCanonicalOrdFun_spec` + compiled
  `frrZ_dvr_mem_of_exponent_nonneg`).
* `frrZ_mem_stalk_of_ord_nonneg`: `ord_y a ≥ 0` at every codimension-one `y ⤳ x` ⇒ `a ∈ O_{X,x}` (FRR's UFD stalk
  `frrCanonical_stalk_uniqueFactorization`, `frrCanonical_heightOne_point`, as in FRR's `frrCanonical_krull_step`,
  + compiled `frrZ_ufd_isInteger_of_local`).
* `frrZ_mem_L_of_effective`: `D + div f ≥ 0 ⇒ f ∈ L(φ_D)` (compiled `frrZ_exists_section_of_stalks` on each `V x`).
* **`frrZ_mem_L_iff`**: `f ∈ L(φ_D) ↔ D + div f ≥ 0` for `f ≠ 0`; with `frrZ_divisorSheaf_H0Equiv` this is (iii):
  `H⁰(X, O(D)) ≃+ L(φ_D)` and `L(φ_D) ∖ {0} = {f : D + div f ≥ 0}`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.CanonicalCartier ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Deligne.FRR
open scoped Classical

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `ord_q a ≥ 0 ⇒ a ∈ O_{X,q}`. -/
theorem frrZ_ordAt_mem_stalk (q : RR.Prime C) (a : C.X.functionFieldˣ)
    (h : 0 ≤ frrCanonicalOrdAt C hregular q.1 q.2 a) :
    ∃ c : C.X.presheaf.stalk q.1, (a : C.X.functionField) = algebraMap _ _ c := by
  haveI := frrCanonical_stalk_dvr C hregular q.1 q.2
  obtain ⟨u, hu⟩ := frrCanonicalOrdFun_spec (R := C.X.presheaf.stalk q.1) (K := C.X.functionField) a
  exact ⟨_, hu.trans (frrZ_dvr_mem_of_exponent_nonneg _ u _ h)⟩

include hdim in
/-- **Normality of the stalk**: `ord_y a ≥ 0` at every codimension-one `y ⤳ x` ⇒ `a ∈ O_{X,x}`. -/
theorem frrZ_mem_stalk_of_ord_nonneg (x : C.X) (a : C.X.functionFieldˣ)
    (h : ∀ (y : C.X) (hy : ringKrullDim (C.X.presheaf.stalk y) = 1), y ⤳ x →
      0 ≤ frrCanonicalOrdAt C hregular y hy a) :
    ∃ r : C.X.presheaf.stalk x, algebraMap _ C.X.functionField r = a := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI := frrCanonical_stalk_uniqueFactorization C hregular hdim x
  exact frrZ_ufd_isInteger_of_local (R := C.X.presheaf.stalk x) (a : C.X.functionField) (fun π hπ => by
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    obtain ⟨y, hy1, hyx, hmem⟩ :=
      frrCanonical_heightOne_point (Ideal.span {π}) (frrCanonical_span_prime_height hπ)
    obtain ⟨c, hc⟩ := frrZ_ordAt_mem_stalk C hregular ⟨y, hy1⟩ a (h y hy1 hyx)
    obtain ⟨r, s, hs, hrs⟩ := hmem a ⟨c, hc⟩
    exact ⟨r, s, fun hd => hs (Ideal.mem_span_singleton.mpr hd), hrs⟩)

include hdim in
/-- **(iii), reverse inclusion**: `D + div f ≥ 0 ⇒ f ∈ L(φ_D)`. -/
theorem frrZ_mem_L_of_effective (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (f : C.X.functionFieldˣ) (hD : 0 ≤ d + RR.actualRRFiniteOrdDivisor C hregular f) :
    (f : C.X.functionField) ∈ frrZRatSpace V (frrZ_cover_generic hxV)
      (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) := by
  intro x
  let a : C.X.functionFieldˣ :=
    f * ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p
  obtain ⟨t, ht⟩ := frrZ_exists_section_of_stalks (frrZ_cover_generic hxV x) (a : C.X.functionField)
    (fun z hz => frrZ_mem_stalk_of_ord_nonneg C hregular hdim z a (fun y hy hyz => by
      have hyV : y ∈ V x := hyz.mem_open (V x).isOpen hz
      have hq := hD ⟨y, hy⟩
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
        RR.actualRRFiniteOrdDivisor_apply] at hq
      show 0 ≤ frrCanonicalOrdAt C hregular y hy (f * _)
      rw [frrCanonicalOrdAt_mul, frrZ_ordAt_phi hregular hxV d B ⟨y, hy⟩ x hyV]
      linarith))
  exact ⟨t, ht.trans (Units.val_mul _ _)⟩

include hdim in
/-- **(iii)**: for `f ≠ 0`, `f ∈ L(φ_D) ↔ D + div f ≥ 0` (and `H⁰(X, O(D)) ≃+ L(φ_D)`,
`frrZ_divisorSheaf_H0Equiv`). -/
theorem frrZ_mem_L_iff (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (f : C.X.functionFieldˣ) :
    (f : C.X.functionField) ∈ frrZRatSpace V (frrZ_cover_generic hxV)
        (fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p) ↔
      0 ≤ d + RR.actualRRFiniteOrdDivisor C hregular f :=
  ⟨frrZ_mem_L_effective C hregular d hxV B f, frrZ_mem_L_of_effective C hregular hdim d hxV B f⟩

end ArithCoh.Faltings.Zeta
