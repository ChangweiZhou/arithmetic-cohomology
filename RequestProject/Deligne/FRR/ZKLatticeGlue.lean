import RequestProject.Deligne.FRR.ZKLatticeChart

/-! # Row Z15 `hdual` (R2): the lattice `I₁` over `K[y]` and the gluing `hglue` (worker wF1)

Continues `ZKLatticeChart` (`I₀ = K·L_{V₀}(φ)`, `frrZK_lattice0`), with `E = K⟮x⟯`, `x` the unit
`frrZKUnit x hx` of `E`, `y = x⁻¹`:
* `frrZKy_eq_inv`, `frrZKUnit_inv_coe` (`x⁻¹ ∈ E` maps to `y`), `frrZK_unit_zpow_smul`;
* **`frrZK_lattice1`**: `I₁ = K·L_{V₁}(φ) = zdLat (zdφ1 K x) a₁`, spanning `K(X)` over `K⟮x⟯`
  (finite over `K[y]`, `K⟮y⟯ ⊆ K⟮x⟯`);
* `frrZK_glue_side`: for `W` affine, `x₀ ∈ Γ(W)`, `D(x₀) = W₀₁`:
  `(∃ N, x₀ᴺ m ∈ K·L_W(φ)) ↔ m ∈ K·L_{W₀₁}(φ)` (`frrZRatOn_basicOpen_iff`);
* **`frrZK_hglue`**: the input `hglue` of `zd_lattice_model_exists` for `I₀`, `I₁` (both sides are
  `K·Γ(V₀ ⊓ V₁, O(D))`; `V₀ ⊓ V₁ = D(ℓ₁/ℓ₀) = D(ℓ₀/ℓ₁)`, `frrZKChartV_inf_eq0/1`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial NumberField IntermediateField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))
  {ι : Type} (V : ι → C.X.Opens) (hV : ∀ i, genericPoint C.X ∈ V i) {φ : ι → C.X.functionFieldˣ}
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)
  (hcov : ∀ x : C.X, ∃ i, x ∈ V i)
  (hgt : ∀ i j, ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : C.X.functionField) = φ i)
  (hx : Transcendental K (frrZKx C σ hSmooth hη0))

omit [Algebra K C.X.functionField] in
theorem frrZKy_eq_inv : frrZKy C σ hSmooth hη1 = (frrZKx C σ hSmooth hη0)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (frrZKx_mul_y C σ hSmooth hη0 hη1)).symm

theorem frrZKUnit_inv_coe :
    algebraMap K⟮frrZKx C σ hSmooth hη0⟯ C.X.functionField
      (((frrZKUnit _ hx)⁻¹ : (K⟮frrZKx C σ hSmooth hη0⟯)ˣ) : K⟮frrZKx C σ hSmooth hη0⟯) =
      frrZKy C σ hSmooth hη1 := by
  rw [Units.val_inv_eq_inv_val, map_inv₀, frrZKy_eq_inv C σ hSmooth hη0 hη1]
  rfl

omit [Algebra K C.X.functionField] in
theorem frrZK_unit_zpow_smul {E : Type} [Field E] [Algebra E C.X.functionField] (u : Eˣ) (N : ℕ)
    (m : C.X.functionField) :
    ((u ^ (N : ℤ) : Eˣ) : E) • m = (algebraMap E C.X.functionField u) ^ N * m := by
  rw [Algebra.smul_def, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]

include hK hcov hgt in
/-- **(R2) on `V₁`**: `I₁ = K·L_{V₁}(φ)` is a `K[y]`-lattice `zdLat (zdφ1 K x) a₁` spanning `K(X)` over `K(x)`. -/
theorem frrZK_lattice1 : ∃ (n : ℕ) (a : Fin n → C.X.functionField),
    zdLat (zdφ1 K (frrZKUnit _ hx)) a =
      Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField) ∧
    Submodule.span K⟮frrZKx C σ hSmooth hη0⟯ (Set.range a) = ⊤ := by
  have hA := frrZKA1_span C σ hSmooth hη1 hK
  obtain ⟨c, hc0, hc⟩ := frrZRatOn_exists_ne_zero V hV (frrZ_hgt_inv hV hgt) hcov
    (frrZKChartV1_affine C σ hSmooth) hη1
  obtain ⟨c', hc'0, hc'⟩ := frrZRatOn_exists_ne_zero V hV hgt hcov (frrZKChartV1_affine C σ hSmooth) hη1
  obtain ⟨n, a, ha⟩ := frrZK_lattice_fg (frrZKA1 C σ hSmooth hη1 hK) ⟨_, frrZKy_mem C σ hSmooth hη1 hK⟩
    (frrZKA1_finite C σ hSmooth hη1 hK) (((frrZKUnit _ hx)⁻¹ : (K⟮frrZKx C σ hSmooth hη0⟯)ˣ) :
      K⟮frrZKx C σ hSmooth hη0⟯) (frrZKUnit_inv_coe C σ hSmooth hη0 hη1 hx) _
    (fun m hm => frrZK_span_ratOn_germ_mul C hK V hV hη1 (frrZKRatio1 C σ hSmooth) hm) c hc0
    (fun m hm => by
      have := frrZK_span_ratOn_bound C hK V hV hcov hη1 hc hm
      rwa [← hA] at this)
  have hle : K⟮frrZKy C σ hSmooth hη1⟯ ≤ K⟮frrZKx C σ hSmooth hη0⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff, frrZKy_eq_inv C σ hSmooth hη0 hη1]
    exact inv_mem (mem_adjoin_simple_self K _)
  have hspan : Submodule.span K⟮frrZKx C σ hSmooth hη0⟯ ((frrZKA1 C σ hSmooth hη1 hK : Subalgebra K _) : Set C.X.functionField) = ⊤ := by
    refine eq_top_iff.mpr fun f _ => frrZK_span_mono_field hle _ ?_
    rw [frrZK_span_eq_top _ ⟨_, frrZKy_mem C σ hSmooth hη1 hK⟩ (frrZKA1_finite C σ hSmooth hη1 hK)
      (frrZKA1_frac C σ hSmooth hη1 hK)]
    trivial
  refine ⟨n, a, ha, frrZK_lattice_span_top (frrZKA1 C σ hSmooth hη1 hK) hspan
    (zdφ1 K (frrZKUnit _ hx)) a c' hc'0 fun b hb => ?_⟩
  rw [ha]
  have hb' : b ∈ Submodule.span K (Set.range (frrZGerm _ hη1)) := by
    rw [← hA]; exact hb
  exact frrZK_germ_span_le C V hV hη1 hc' hb'

include hK hcov hgt in
/-- One side of the gluing: `(∃ N, x₀ᴺ m ∈ K·L_W(φ)) ↔ m ∈ K·L_{W₀₁}(φ)` for `D(x₀) = W₀₁`. -/
theorem frrZK_glue_side {W W01 : C.X.Opens} (hW : IsAffineOpen W) (x₀ : Γ(C.X, W))
    (hb : C.X.basicOpen x₀ = W01) (hη01 : genericPoint C.X ∈ W01) (m : C.X.functionField) :
    (∃ N : ℕ, frrZGerm W (C.X.basicOpen_le x₀ (hb ▸ hη01)) x₀ ^ N * m ∈
        Submodule.span K (frrZRatOn V hV W (C.X.basicOpen_le x₀ (hb ▸ hη01)) φ : Set C.X.functionField)) ↔
      m ∈ Submodule.span K (frrZRatOn V hV W01 hη01 φ : Set C.X.functionField) := by
  have hη : genericPoint C.X ∈ C.X.basicOpen x₀ := hb ▸ hη01
  have hηW := C.X.basicOpen_le x₀ hη
  rw [frrZK_mem_span_ratOn_iff C hK V hV hη01]
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨r, hr, hrm⟩ := (frrZK_mem_span_ratOn_iff C hK V hV hηW φ _).mp hN
    refine ⟨r, hr, (frrZRatOn_congr V hV hb hη hη01 φ _).mp ?_⟩
    refine (frrZRatOn_basicOpen_iff V hV hgt hcov hW x₀ hη _).mpr ⟨N, ?_⟩
    rwa [mul_left_comm]
  · rintro ⟨r, hr, hrm⟩
    obtain ⟨N, hN⟩ := (frrZRatOn_basicOpen_iff V hV hgt hcov hW x₀ hη _).mp
      ((frrZRatOn_congr V hV hb hη hη01 φ _).mpr hrm)
    refine ⟨N, (frrZK_mem_span_ratOn_iff C hK V hV hηW φ _).mpr ⟨r, hr, ?_⟩⟩
    rwa [mul_left_comm]

include hK hcov hgt in
/-- **`hglue`**: `⋃ₙ x⁻ⁿ I₀ = ⋃ₙ xⁿ I₁` (both are `K·Γ(V₀ ⊓ V₁, O(D))`). -/
theorem frrZK_hglue {n0 n1 : ℕ} (a0 : Fin n0 → C.X.functionField) (a1 : Fin n1 → C.X.functionField)
    (ha0 : zdLat (zdφ0 K (frrZKUnit _ hx)) a0 =
      Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField))
    (ha1 : zdLat (zdφ1 K (frrZKUnit _ hx)) a1 =
      Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField))
    (m : C.X.functionField) :
    (∃ N : ℕ, ((frrZKUnit _ hx ^ (N : ℤ) : (K⟮frrZKx C σ hSmooth hη0⟯)ˣ) : K⟮frrZKx C σ hSmooth hη0⟯) • m ∈
        zdLat (zdφ0 K (frrZKUnit _ hx)) a0) ↔
      (∃ N : ℕ, (((frrZKUnit _ hx)⁻¹ ^ (N : ℤ) : (K⟮frrZKx C σ hSmooth hη0⟯)ˣ) : K⟮frrZKx C σ hSmooth hη0⟯) • m ∈
        zdLat (zdφ1 K (frrZKUnit _ hx)) a1) := by
  have hη01 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth := ⟨hη0, hη1⟩
  simp only [frrZK_unit_zpow_smul, ha0, ha1]
  rw [frrZKUnit_inv_coe C σ hSmooth hη0 hη1 hx]
  have e0 := frrZK_glue_side C hK V hV hcov hgt (frrZKChartV0_affine C σ hSmooth) (frrZKRatio0 C σ hSmooth)
    (frrZKChartV_inf_eq0 C σ hSmooth).symm hη01 m
  have e1 := frrZK_glue_side C hK V hV hcov hgt (frrZKChartV1_affine C σ hSmooth) (frrZKRatio1 C σ hSmooth)
    (frrZKChartV_inf_eq1 C σ hSmooth).symm hη01 m
  exact e0.trans e1.symm

end ArithCoh.Deligne.FRR
