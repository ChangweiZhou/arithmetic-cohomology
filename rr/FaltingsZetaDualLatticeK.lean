import FaltingsZetaDualLattice                     -- this worker (uncompiled): frrZ_hdual_of_sections
import FaltingsZetaGenericSections                 -- this worker (uncompiled): frrZConstAlgebraK, frrZ_const_eq_germ, frrZRepD
import FaltingsZetaProductOfClosedPoint            -- this worker (uncompiled): frrZetaFacts_of_dual; FRR genericFibre_exists_closedPoint_finite
import RequestProject.Deligne.FRR.ZKLatticeGlue    -- compiled core, milestones Z15P + Z15Q
import RequestProject.Deligne.FRR.ZKTranscendental -- compiled core, milestone Z15Q
import RequestProject.Deligne.FRR.ZKLatticeH1      -- compiled core, milestone Z15R
import RequestProject.Deligne.FRR.ZKLatticeH0      -- compiled core, milestone Z15R
import RequestProject.Deligne.FRR.ZKDualOrders     -- compiled core, milestone Z15S
import RequestProject.Deligne.FRR.ZKCokerBaseChange -- compiled core, milestone Z15T

/-! # Row Z15 `hdual`: (R1') and (R2) discharged on FRR's surface (worker wF1, session 14)

SOURCE ONLY / UNCOMPILED here (FRR's `rr/` closure is not built on our side). Compiled cores: milestones
Z15P (`RECEIPT_2026-10-31_Z15P_K_pushout.txt`) and Z15Q (`RECEIPT_2026-10-31_Z15Q_lattice_chart.txt`).

* `frrZ_constK_hK`: FRR's `frrZConstAlgebraK` restricts on `𝓞 K` to the generic germ of the constants (the
  input `hK` of `ZKSecField`/`ZKChartField`/`ZKLatticeChart`).
* **`frrZ_htr`**: `K(X)` has an element transcendental over `K` (closed point of `X_K` from FRR's
  `genericFibre_exists_closedPoint_finite`, DVR stalk from Z15F, `frrZK_exists_transcendental_of_stalk`).
* **`frrZ_hη`**: the generic point of `X` lies on both charts `V₀`, `V₁` of `frrZKChart` (`frrZK_generic_mem_V`).
* `frrZ_hx`: `x = ℓ₁/ℓ₀ ∈ K(X)` is transcendental over `K` (`frrZKx_transcendental`).
* `frrZI0`, `frrZI1`: `Iᵢ = K·Γ(Vᵢ, O(D))` inside `K(X)` for FRR's cover data of `O(D)` (`frrZRatOn` of the
  `φ_D` of `frrCanonicalRep_divisorSheaf`; `Γ(Vᵢ, chartModule) ≃ L_{Vᵢ}(φ_D)` by `frrZChartRatOnEquiv`).
* **`frrZ_hdual_of_comparisons`**: FRR's exact `hdual` with `E = K(x)`, `x = frrZKUnit`; finiteness and
  separability of `K(X)/K(x)` (`frrZKx_finiteDimensional`, `frrZKx_isSeparable`), `hfrac` (`frrZKUnit_hfrac`),
  the generators `a₀`, `a₁` (`frrZK_lattice0/1`) and `hglue` (`frrZK_hglue`) are all discharged; the ONLY
  remaining inputs are the two comparisons (R3) `hD1` and (R4) `hD0`, for the lattices `I₀(d)`, `I₁(d)` and
  `κ` (exact statement of `hcmp` below; open, see docs/FALTINGS_FRR_ROWS.md § Z15 session 14 handoff).
* `frrZetaFacts_of_comparisons`: `FaltingsZetaGenericCurveFacts` from the same comparisons.
* **`frrZ_hdual_of_lattice_comparisons`** (Z15R, `frrZK_h1_finrank_eq`, `zd_h0_dual_finrank`): the comparisons in basis-free
  form, `faltingsZetaH1 d = dim_K I₀₁(d) / (I₀(d) + I₁(d))` (`I₀₁ = K·Γ(V₀ ⊓ V₁, O(D))`) and
  `faltingsZetaH0 (κ − d) = dim_K (I₀(d)ᵛ ∩ x⁻² I₁(d)ᵛ)` (trace duals over `K(x)`); `frrZetaFacts_of_lattice_comparisons`.
* (session 15) `frrZI0_le_I01`, `frrZI1_le_I01`, **`frrZ_h1_lattice_baseChange`** ((R3) step 6, Z15T
  `zd_finrank_coker_cech2` + `zd_range_cech2_incl`): `dim_ℂ coker(cech2 (ℂ ⊗ incl₀) (ℂ ⊗ incl₁)) = dim_K I₀₁ ⧸ (I₀ + I₁)`,
  the right-hand side of the (R3) hypothesis of `frrZ_hdual_of_lattice_comparisons`. (R4): Z15S `zd_trDual0_places`,
  `zd_trDual1_places`, `zdKappa`, `zd_dual_places_iff` give the `hD0` hypothesis once the chart places
  `Uᵢ = {q horizontal, q ∈ Vᵢ} ≃ HeightOneSpectrum Aᵢ` (with `ord_q = zdOrd`) and the chart order description of `Iᵢ(d)`
  are supplied; exact list in docs/FALTINGS_FRR_ROWS.md § wF1 handoff (session 15).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IntermediateField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Deligne ArithCoh.Deligne.FRR ArithCoh.RelativeCanonical
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- `hK` for FRR's `frrZConstAlgebraK`. -/
theorem frrZ_constK_hK (r : 𝓞 K) :
    algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r) :=
  (IsFractionRing.lift_algebraMap (RR.actualRRConst_injective C) r).trans (frrZ_const_eq_germ C r)

include hregular hdim in
/-- A closed point of `X_K` and its DVR stalk (FRR + Z15F). -/
theorem frrZ_closedPoint_dvr (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    ∃ x : genericFibre C, IsClosed ({x} : Set (genericFibre C)) ∧
      IsDiscreteValuationRing (C.X.presheaf.stalk (genericFibreι C x)) := by
  haveI := frrZ_hfin C hregular hdim
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI := C.proper
  obtain ⟨x, hx, -, -, -⟩ := genericFibre_exists_closedPoint_finite C hGI
  exact ⟨x, hx, frrZ_genericFibre_closedPoint_isDVR (R := 𝓞 K) K C.f
    (NumberField.RingOfIntegers.not_isField K) (C.relDimOne _) hdim hregular x hx⟩

include hregular hdim in
/-- **`htr`**: `K(X)` is not algebraic over `K`. -/
theorem frrZ_htr (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    ∃ g : C.X.functionField, Transcendental K g := by
  obtain ⟨x, -, hdvr⟩ := frrZ_closedPoint_dvr C hregular hdim hGI
  haveI : IsDiscreteValuationRing (C.X.presheaf.stalk (frrZGenFibι K C.f x)) := hdvr
  exact frrZK_exists_transcendental_of_stalk K C.f (RR.actualRRConst C) (RR.actualRRConst_injective C)
    (fun y r => RR.actualRRConst_eq_algebraMap C y r) _ (frrZ_genericFibre_over_bot C.f K x)
    (IsDiscreteValuationRing.not_isField _)

variable (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hGI : GeometricallyIrreducible (genericFibreMap C))

include hregular hdim hGI in
/-- **The generic point of `X` lies on both arithmetic charts.** -/
theorem frrZ_hη : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth ∧ genericPoint C.X ∈ frrZKChartV1 C σ hSmooth :=
  frrZK_generic_mem_V C σ hSmooth (frrZ_constK_hK C) (frrZ_htr C hregular hdim hGI)
    ⟨(frrZ_closedPoint_dvr C hregular hdim hGI).choose⟩

/-- `x = ℓ₁/ℓ₀` is transcendental over `K`. -/
theorem frrZ_hx : Transcendental K (frrZKx C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1) :=
  frrZKx_transcendental C σ hSmooth _ (frrZ_constK_hK C) (frrZ_htr C hregular hdim hGI)

/-- `E = K(x)`. -/
abbrev frrZE := K⟮frrZKx C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1⟯

/-- `x` as a unit of `E`. -/
abbrev frrZxE : (frrZE C hregular hdim σ hSmooth hGI)ˣ := frrZKUnit _ (frrZ_hx C hregular hdim σ hSmooth hGI)

/-- FRR's `φ_D` on its cover `V` (as in `faltingsZetaH0_eq_finrank_generic`). -/
abbrev frrZφD (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    C.X → C.X.functionFieldˣ :=
  fun x => ∏ p ∈ d.support, frrCanonicalPrimeGenOn C (frrZ_cover_generic hxV) d.support B p x ^ d p

/-- **`I₀(d) = K·Γ(V₀, O(D))`.** -/
abbrev frrZI0 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    Submodule K C.X.functionField :=
  Submodule.span K (frrZRatOn V (frrZ_cover_generic hxV) (frrZKChartV0 C σ hSmooth)
    (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZφD C d hxV B) : Set C.X.functionField)

/-- **`I₁(d) = K·Γ(V₁, O(D))`.** -/
abbrev frrZI1 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    Submodule K C.X.functionField :=
  Submodule.span K (frrZRatOn V (frrZ_cover_generic hxV) (frrZKChartV1 C σ hSmooth)
    (frrZ_hη C hregular hdim σ hSmooth hGI).2 (frrZφD C d hxV B) : Set C.X.functionField)

include hregular hdim in
/-- `hgt` for FRR's `O(D)`: the cocycle of `frrCanonicalRep_divisorSheaf`. -/
theorem frrZ_hgtD (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) (i j : C.X) :
    ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨frrZ_cover_generic hxV i, frrZ_cover_generic hxV j⟩ t *
      ((frrZφD C d hxV B j : C.X.functionFieldˣ) : C.X.functionField) = frrZφD C d hxV B i :=
  ⟨(frrZRepD C hregular hdim d hxV B).choose.transition i j, (frrZRepD C hregular hdim d hxV B).choose_spec.1 i j⟩

/-- **`hdual` from the comparisons (R3) `hD1` and (R4) `hD0` alone.** -/
theorem frrZ_hdual_of_comparisons (κ : RR.Prime C →₀ ℤ)
    (hcmp : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
      (r : ℕ) (b0 b1 : Basis (Fin r) (frrZE C hregular hdim σ hSmooth hGI) C.X.functionField)
      (g g' : Matrix (Fin r) (Fin r) (LaurentPolynomial K)) (hgg : g * g' = 1) (hg'g : g' * g = 1)
      (hg : ∀ j, b1 j = ∑ i, zdφ01 K (frrZxE C hregular hdim σ hSmooth hGI) (g i j) • b0 i),
      zdLat (zdφ0 K (frrZxE C hregular hdim σ hSmooth hGI)) b0 = frrZI0 C hregular hdim σ hSmooth hGI d hxV B →
      zdLat (zdφ1 K (frrZxE C hregular hdim σ hSmooth hGI)) b1 = frrZI1 C hregular hdim σ hSmooth hGI d hxV B →
      haveI := frrZKx_finiteDimensional C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_constK_hK C)
      haveI := frrZKx_isSeparable C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_constK_hK C)
      faltingsZetaH1 C hregular hdim d =
          finrank K (zdLat (zdφ01 K (frrZxE C hregular hdim σ hSmooth hGI)) b0 ⧸ LinearMap.range (zdLatCech _ hg)) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (LinearMap.ker (zdLatCech _ (zd_dual_transition hgg hg)))) :
    ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d) := by
  have hη := frrZ_hη C hregular hdim σ hSmooth hGI
  haveI := frrZKx_finiteDimensional C σ hSmooth hη.1 (frrZ_constK_hK C)
  haveI := frrZKx_isSeparable C σ hSmooth hη.1 (frrZ_constK_hK C)
  refine frrZ_hdual_of_sections C hregular hdim κ (E := frrZE C hregular hdim σ hSmooth hGI)
    (frrZKUnit_transcendental _ (frrZ_hx C hregular hdim σ hSmooth hGI))
    (frrZKUnit_hfrac _ (frrZ_hx C hregular hdim σ hSmooth hGI)) fun d => ?_
  obtain ⟨V, hxV, ⟨B⟩⟩ := frrZ_divisorCover C hregular hdim d.support
  have hcov : ∀ x : C.X, ∃ i, x ∈ V i := fun x => ⟨x, hxV x⟩
  have hgt := frrZ_hgtD C hregular hdim d hxV B
  obtain ⟨n0, a0, ha0, hs0⟩ := frrZK_lattice0 C (frrZ_constK_hK C) V (frrZ_cover_generic hxV) σ hSmooth hη.1
    hcov hgt (frrZ_hx C hregular hdim σ hSmooth hGI)
  obtain ⟨n1, a1, ha1, hs1⟩ := frrZK_lattice1 C (frrZ_constK_hK C) V (frrZ_cover_generic hxV) σ hSmooth hη.1
    hη.2 hcov hgt (frrZ_hx C hregular hdim σ hSmooth hGI)
  refine ⟨n0, n1, a0, a1, hs0, hs1,
    frrZK_hglue C (frrZ_constK_hK C) V (frrZ_cover_generic hxV) σ hSmooth hη.1 hη.2 hcov hgt
      (frrZ_hx C hregular hdim σ hSmooth hGI) a0 a1 ha0 ha1,
    fun r b0 b1 g g' hgg hg'g hg hb0 hb1 => hcmp d V hxV B r b0 b1 g g' hgg hg'g hg (hb0.trans ha0) (hb1.trans ha1)⟩

/-- `FaltingsZetaGenericCurveFacts` from the comparisons (R3), (R4). -/
theorem frrZetaFacts_of_comparisons (κ : RR.Prime C →₀ ℤ)
    (hcmp : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
      (r : ℕ) (b0 b1 : Basis (Fin r) (frrZE C hregular hdim σ hSmooth hGI) C.X.functionField)
      (g g' : Matrix (Fin r) (Fin r) (LaurentPolynomial K)) (hgg : g * g' = 1) (hg'g : g' * g = 1)
      (hg : ∀ j, b1 j = ∑ i, zdφ01 K (frrZxE C hregular hdim σ hSmooth hGI) (g i j) • b0 i),
      zdLat (zdφ0 K (frrZxE C hregular hdim σ hSmooth hGI)) b0 = frrZI0 C hregular hdim σ hSmooth hGI d hxV B →
      zdLat (zdφ1 K (frrZxE C hregular hdim σ hSmooth hGI)) b1 = frrZI1 C hregular hdim σ hSmooth hGI d hxV B →
      haveI := frrZKx_finiteDimensional C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_constK_hK C)
      haveI := frrZKx_isSeparable C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_constK_hK C)
      faltingsZetaH1 C hregular hdim d =
          finrank K (zdLat (zdφ01 K (frrZxE C hregular hdim σ hSmooth hGI)) b0 ⧸ LinearMap.range (zdLatCech _ hg)) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (LinearMap.ker (zdLatCech _ (zd_dual_transition hgg hg)))) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of_dual C hregular hdim σ hSmooth hGI κ
    (frrZ_hdual_of_comparisons C hregular hdim σ hSmooth hGI κ hcmp)

/-- `I₀₁(d) = K·Γ(V₀ ⊓ V₁, O(D))`. -/
abbrev frrZI01 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    Submodule K C.X.functionField :=
  Submodule.span K (frrZRatOn V (frrZ_cover_generic hxV) (frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth)
    ⟨(frrZ_hη C hregular hdim σ hSmooth hGI).1, (frrZ_hη C hregular hdim σ hSmooth hGI).2⟩ (frrZφD C d hxV B) :
      Set C.X.functionField)

/-- **`hdual` from the basis-free comparisons** (R3) `dim H¹ = dim I₀₁/(I₀ + I₁)`, (R4) `dim H⁰(κ − D) = dim I₀ᵛ ∩ x⁻²I₁ᵛ`. -/
theorem frrZ_hdual_of_lattice_comparisons (κ : RR.Prime C →₀ ℤ)
    (hcmp : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      faltingsZetaH1 C hregular hdim d =
          finrank K (frrZI01 C hregular hdim σ hSmooth hGI d hxV B ⧸
            (frrZI0 C hregular hdim σ hSmooth hGI d hxV B ⊔ frrZI1 C hregular hdim σ hSmooth hGI d hxV B).comap
              (frrZI01 C hregular hdim σ hSmooth hGI d hxV B).subtype) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (zdTrDual0 (E := frrZE C hregular hdim σ hSmooth hGI) (frrZxE C hregular hdim σ hSmooth hGI)
              (frrZI0 C hregular hdim σ hSmooth hGI d hxV B) ⊓
            zdTrDual1 (frrZxE C hregular hdim σ hSmooth hGI) (frrZI1 C hregular hdim σ hSmooth hGI d hxV B) :
              Submodule K C.X.functionField)) :
    ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d) := by
  have hη := frrZ_hη C hregular hdim σ hSmooth hGI
  haveI := frrZKx_finiteDimensional C σ hSmooth hη.1 (frrZ_constK_hK C)
  haveI := frrZKx_isSeparable C σ hSmooth hη.1 (frrZ_constK_hK C)
  refine frrZ_hdual_of_comparisons C hregular hdim σ hSmooth hGI κ
    fun d V hxV B r b0 b1 g g' hgg hg'g hg hb0 hb1 => ?_
  obtain ⟨h1, h0⟩ := hcmp d V hxV B
  have hcov : ∀ x : C.X, ∃ i, x ∈ V i := fun x => ⟨x, hxV x⟩
  refine ⟨h1.trans (frrZK_h1_finrank_eq C (frrZ_constK_hK C) V (frrZ_cover_generic hxV) σ hSmooth hη.1 hη.2
    hcov (frrZ_hgtD C hregular hdim d hxV B) (frrZ_hx C hregular hdim σ hSmooth hGI) hg hb0 hb1).symm,
    h0.trans ?_⟩
  rw [zd_h0_dual_finrank _ hgg hg, hb0, hb1]

/-- `FaltingsZetaGenericCurveFacts` from the basis-free comparisons. -/
theorem frrZetaFacts_of_lattice_comparisons (κ : RR.Prime C →₀ ℤ)
    (hcmp : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      faltingsZetaH1 C hregular hdim d =
          finrank K (frrZI01 C hregular hdim σ hSmooth hGI d hxV B ⧸
            (frrZI0 C hregular hdim σ hSmooth hGI d hxV B ⊔ frrZI1 C hregular hdim σ hSmooth hGI d hxV B).comap
              (frrZI01 C hregular hdim σ hSmooth hGI d hxV B).subtype) ∧
        faltingsZetaH0 C hregular hdim (κ - d) =
          finrank K (zdTrDual0 (E := frrZE C hregular hdim σ hSmooth hGI) (frrZxE C hregular hdim σ hSmooth hGI)
              (frrZI0 C hregular hdim σ hSmooth hGI d hxV B) ⊓
            zdTrDual1 (frrZxE C hregular hdim σ hSmooth hGI) (frrZI1 C hregular hdim σ hSmooth hGI d hxV B) :
              Submodule K C.X.functionField)) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of_dual C hregular hdim σ hSmooth hGI κ
    (frrZ_hdual_of_lattice_comparisons C hregular hdim σ hSmooth hGI κ hcmp)

/-- `I₀(d) ≤ I₀₁(d)` (restriction from `V₀` to `V₀ ⊓ V₁`). -/
theorem frrZI0_le_I01 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    frrZI0 C hregular hdim σ hSmooth hGI d hxV B ≤ frrZI01 C hregular hdim σ hSmooth hGI d hxV B :=
  Submodule.span_mono fun _ hf => frrZRatOn_mono V (frrZ_cover_generic hxV) inf_le_left _ _ hf

/-- `I₁(d) ≤ I₀₁(d)` (restriction from `V₁` to `V₀ ⊓ V₁`). -/
theorem frrZI1_le_I01 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    frrZI1 C hregular hdim σ hSmooth hGI d hxV B ≤ frrZI01 C hregular hdim σ hSmooth hGI d hxV B :=
  Submodule.span_mono fun _ hf => frrZRatOn_mono V (frrZ_cover_generic hxV) inf_le_right _ _ hf

/-- **(R3) step 6**: the two-chart cokernel of `ℂ ⊗_K Iᵢ` has `dim_ℂ = dim_K I₀₁ ⧸ (I₀ + I₁)`. -/
theorem frrZ_h1_lattice_baseChange (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    letI : Algebra K ℂ := σ.toAlgebra
    Module.finrank ℂ ((ℂ ⊗[K] frrZI01 C hregular hdim σ hSmooth hGI d hxV B) ⧸ LinearMap.range
        (cech2 ((Submodule.inclusion (frrZI0_le_I01 C hregular hdim σ hSmooth hGI d hxV B)).baseChange ℂ)
          ((Submodule.inclusion (frrZI1_le_I01 C hregular hdim σ hSmooth hGI d hxV B)).baseChange ℂ))) =
      finrank K (frrZI01 C hregular hdim σ hSmooth hGI d hxV B ⧸
        (frrZI0 C hregular hdim σ hSmooth hGI d hxV B ⊔ frrZI1 C hregular hdim σ hSmooth hGI d hxV B).comap
          (frrZI01 C hregular hdim σ hSmooth hGI d hxV B).subtype) := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [zd_finrank_coker_cech2, zd_range_cech2_incl]

end ArithCoh.Faltings.Zeta
