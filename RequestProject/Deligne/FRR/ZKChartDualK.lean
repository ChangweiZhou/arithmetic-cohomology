import RequestProject.Deligne.FRR.ZKChartKappaK

/-! # Row Z15 `hdual` (R4): `I₀(d)ᵛ ∩ x⁻²I₁(d)ᵛ` by orders at the horizontal primes (worker wF1)

FRR's cover `V`, local equations `φ` of `O(d)` (`hgt`, `hDφ` = FRR's `frrZ_ordAt_phi`), `Iᵢ(d) = K·L_{Vᵢ}(φ)`:
* **`frrZK_chart0_dual`**, **`frrZK_chart1_dual`**: `z ∈ I₀(d)ᵛ ↔ ∀ q ∈ U₀, d q − κ₀ q ≤ ord_q z`, resp. `x⁻²I₁(d)ᵛ`, `κ₁`
  ((G1) `frrZ_mem_span_ratOn_iff_ord`, (G2) `frrZKPlaceEquivᵢ`/`frrZK_ordᵢ`, (G3) `frrZK_lattice_fractionalIdeal`,
  (G0) `zd_chart0_places`/`zd_chart1_places`);
* **`frrZK_dual_places_iff`**: `z ∈ I₀(d)ᵛ ∩ x⁻²I₁(d)ᵛ ↔ 0 ≤ (κ − d) q + ord_q z` at every horizontal prime `q`
  (`κ = frrZKKappa`; (G4) `frrZK_horizontal_mem_chart`; `zd_dual_places_iff`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open AlgebraicGeometry CategoryTheory NumberField IntermediateField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open scoped nonZeroDivisors Classical

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))
variable (div : C.X.functionFieldˣ → frrZPts C →₀ ℤ) (hdmul : ∀ a b, div (a * b) = div a + div b)
  (hdmem : ∀ y a, 0 ≤ div a y ↔ ∃ r : C.X.presheaf.stalk y.1, algebraMap _ C.X.functionField r = a)
  (hdnormal : ∀ (x : C.X) (a : C.X.functionFieldˣ), (∀ y : frrZPts C, y.1 ⤳ x → 0 ≤ div a y) →
    ∃ r : C.X.presheaf.stalk x, algebraMap _ C.X.functionField r = a)
  (hc0 : ∀ (r : 𝓞 K) (hr : r ≠ 0), 0 ≤ div (frrZKConstUnit C hr))
  (hch : ∀ (r : 𝓞 K) (hr : r ≠ 0) (y : frrZPts C), (C.f y.1).asIdeal = ⊥ → div (frrZKConstUnit C hr) y = 0)
  (hcv : ∀ y : frrZPts C, ¬ (C.f y.1).asIdeal = ⊥ → ∃ (r : 𝓞 K) (hr : r ≠ 0), 1 ≤ div (frrZKConstUnit C hr) y)
  (hpres : ∀ (y : frrZPts C) (a : C.X.functionFieldˣ), ∃ (w : (C.X.presheaf.stalk y.1)ˣ) (ϖ : C.X.presheaf.stalk y.1),
    Irreducible ϖ ∧ (a : C.X.functionField) = algebraMap _ C.X.functionField (w : C.X.presheaf.stalk y.1) *
      algebraMap _ C.X.functionField ϖ ^ div a y)
  (hdvr : ∀ y : frrZPts C, IsDiscreteValuationRing (C.X.presheaf.stalk y.1))
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)
  (hx : Transcendental K (frrZKx C σ hSmooth hη0))


  {ι : Type} (V : ι → C.X.Opens) (hV : ∀ i, genericPoint C.X ∈ V i) (hcov : ∀ x : C.X, ∃ i, x ∈ V i)
  {φ : ι → C.X.functionFieldˣ}
  (hgt : ∀ i j, ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : C.X.functionField) = φ i)
  (d : frrZPts C →₀ ℤ) (hDφ : ∀ (y : frrZPts C) i, y.1 ∈ V i → div (φ i) y = d y)

include hcov hgt hdmul hdmem hdnormal hDφ hc0 hch hcv hpres in
/-- **(R4) chart 0**: `z ∈ I₀(d)ᵛ ↔ ∀ q ∈ U₀, d q − κ₀ q ≤ ord_q z` (`I₀(d) = K·L_{V₀}(φ)`). -/
theorem frrZK_chart0_dual [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)] (z : C.X.functionField) (hz : z ≠ 0) :
    z ∈ zdTrDual0 (E := K⟮frrZKx C σ hSmooth hη0⟯) (frrZKUnit _ hx)
        (Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField)) ↔
      ∀ u, d u.1 - frrZKKappa0 C hK σ hSmooth hη0 hx u ≤ div (Units.mk0 z hz) u.1 := by
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  obtain ⟨I, hI0, hMI⟩ := frrZK_lattice_fractionalIdeal C hK V hV hcov hgt (frrZKChartV0_affine C σ hSmooth) hη0 _
    (frrZKA0_span C σ hSmooth hη0 hK)
  have hI : ∀ z : C.X.functionField, z ≠ 0 → (z ∈ I ↔ ∀ u : frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥),
      -(fun u => d u.1) u ≤ frrZKOrd C div u z) := by
    intro z hz
    have h := frrZ_mem_span_ratOn_iff_ord V hV hcov Subtype.val φ (baseHom C.f) hK div hdmul hdmem hdnormal d hDφ
      (fun q => (C.f q.1).asIdeal = ⊥) hc0 hch hcv hη0 (Units.mk0 z hz)
    rw [Units.val_mk0] at h
    rw [← FractionalIdeal.mem_coe, ← SetLike.mem_coe, ← hMI, SetLike.mem_coe, h]
    simp only [frrZKOrd, dif_neg hz]
    exact ⟨fun h' u => by linarith [h' u.1 u.2.1 u.2.2], fun h' y hy hyW => by linarith [h' ⟨y, hy, hyW⟩]⟩
  have hδ : (Function.support fun u : frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) =>
      d u.1).Finite :=
    (d.finite_support.preimage (Subtype.val_injective.injOn)).subset fun u hu => hu
  rw [zd_chart0_places hx (fun u => d u.1) hδ _ _ (frrZKPlaceEquiv0 C hK σ hSmooth hη0) (frrZKOrd C div)
    (frrZK_ord0 C hK div hpres σ hSmooth hη0) hI0 hMI hI _ rfl (frrZKA0_finite C σ hSmooth hη0 hK) z hz]
  simp only [frrZKOrd, dif_neg hz]
  rfl

include hcov hgt hdmul hdmem hdnormal hDφ hc0 hch hcv hpres in
/-- **(R4) chart 1**: `z ∈ x⁻²I₁(d)ᵛ ↔ ∀ q ∈ U₁, d q − κ₁ q ≤ ord_q z` (`I₁(d) = K·L_{V₁}(φ)`). -/
theorem frrZK_chart1_dual [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] (z : C.X.functionField) (hz : z ≠ 0) :
    z ∈ zdTrDual1 (E := K⟮frrZKx C σ hSmooth hη0⟯) (frrZKUnit _ hx)
        (Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField)) ↔
      ∀ u, d u.1 - frrZKKappa1 C hK div σ hSmooth hη0 hη1 hx u ≤ div (Units.mk0 z hz) u.1 := by
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  haveI := frrZKx_finiteDimensional C σ hSmooth hη0 hK
  haveI := frrZKx_isSeparable C σ hSmooth hη0 hK
  obtain ⟨I, hI0, hMI⟩ := frrZK_lattice_fractionalIdeal C hK V hV hcov hgt (frrZKChartV1_affine C σ hSmooth) hη1 _
    (frrZKA1_span C σ hSmooth hη1 hK)
  have hI : ∀ z : C.X.functionField, z ≠ 0 → (z ∈ I ↔ ∀ u : frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥),
      -(fun u => d u.1) u ≤ frrZKOrd C div u z) := by
    intro z hz
    have h := frrZ_mem_span_ratOn_iff_ord V hV hcov Subtype.val φ (baseHom C.f) hK div hdmul hdmem hdnormal d hDφ
      (fun q => (C.f q.1).asIdeal = ⊥) hc0 hch hcv hη1 (Units.mk0 z hz)
    rw [Units.val_mk0] at h
    rw [← FractionalIdeal.mem_coe, ← SetLike.mem_coe, ← hMI, SetLike.mem_coe, h]
    simp only [frrZKOrd, dif_neg hz]
    exact ⟨fun h' u => by linarith [h' u.1 u.2.1 u.2.2], fun h' y hy hyW => by linarith [h' ⟨y, hy, hyW⟩]⟩
  have hδ : (Function.support fun u : frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥) =>
      d u.1).Finite :=
    (d.finite_support.preimage (Subtype.val_injective.injOn)).subset fun u hu => hu
  rw [zd_chart1_places hx (fun u => d u.1) hδ _ _ (frrZKPlaceEquiv1 C hK σ hSmooth hη1) (frrZKOrd C div)
    (frrZK_ord1 C hK div hpres σ hSmooth hη1) hI0 hMI hI _ (frrZKy_eq_inv C σ hSmooth hη0 hη1)
    (frrZKA1_finite C σ hSmooth hη1 hK) z hz]
  simp only [frrZKOrd, dif_neg hz]
  rfl

include hcov hgt hdmul hdmem hdnormal hDφ hc0 hch hcv hpres in
/-- **(R4) on the generic fibre**: for `z ≠ 0`, `z ∈ I₀(d)ᵛ ∩ x⁻²I₁(d)ᵛ ↔ (κ − d) + div z ≥ 0` at every horizontal prime,
with `κ = frrZKKappa` independent of `d` (the right side of the `hD0` hypothesis of `frrZ_hdual_of_lattice_comparisons`,
by orders). -/
theorem frrZK_dual_places_iff [IsDedekindDomain (frrZKA0 C σ hSmooth hη0 hK)]
    [IsDedekindDomain (frrZKA1 C σ hSmooth hη1 hK)] (z : C.X.functionField) (hz : z ≠ 0) :
    z ∈ (zdTrDual0 (E := K⟮frrZKx C σ hSmooth hη0⟯) (frrZKUnit _ hx)
          (Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField)) ⊓
        zdTrDual1 (frrZKUnit _ hx)
          (Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField)) :
            Submodule K C.X.functionField) ↔
      ∀ q : frrZPts C, (C.f q.1).asIdeal = ⊥ →
        0 ≤ (frrZKKappa C hK div hpres σ hSmooth hη0 hη1 hx - d) q + div (Units.mk0 z hz) q := by
  rw [Submodule.mem_inf]
  exact zd_dual_places_iff (frrZChartPts (W := frrZKChartV0 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥))
    (frrZChartPts (W := frrZKChartV1 C σ hSmooth) (fun q => (C.f q).asIdeal = ⊥)) _ _ _ _ (fun q => (C.f q.1).asIdeal = ⊥)
    (fun q hq => (frrZK_horizontal_mem_chart C σ hSmooth q.1 hq).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩))
    (fun q hq => hq.1) (fun q hq => hq.1) d (fun q => div (Units.mk0 z hz) q) _ _
    (frrZK_chart0_dual C hK div hdmul hdmem hdnormal hc0 hch hcv hpres σ hSmooth hη0 hx V hV hcov hgt d hDφ z hz)
    (frrZK_chart1_dual C hK div hdmul hdmem hdnormal hc0 hch hcv hpres σ hSmooth hη0 hη1 hx V hV hcov hgt d hDφ z hz)

end ArithCoh.Deligne.FRR
