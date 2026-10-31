import RequestProject.Deligne.FRR.ZKChartGeneric
import RequestProject.Deligne.FRR.ZRatOnBasicOpen
import RequestProject.Deligne.FRR.ZKLatticeFG
import RequestProject.Deligne.FRR.ZTensorSpan

/-! # Row Z15 `hdual` (R2): the lattice `I₀ = K·Γ(V₀, O(D))` over `K[x]` (worker wF1)

FRR's `O(D)` is a chart line bundle with transition germs `φᵢ/φⱼ` (`frrCanonicalRep_divisorSheaf`); here `φ`
is any family whose ratios are regular on overlaps (`hgt`), `L_W(φ) = frrZRatOn` (`= Γ(W, O(D))` by
`frrZChartRatOnEquiv`), `K` acting on `K(X)` compatibly with the constants (`hK`).
* `frrZ_hgt_inv` (`hgt` for `φ⁻¹`), `frrZRatOn_congr`;
* **`frrZK_mem_span_ratOn_iff`**: `K·L_W(φ) = {m : ∃ r ∈ 𝓞 K ∖ 0, r m ∈ L_W(φ)}`; `frrZK_span_ratOn_germ_mul`;
* **`frrZK_span_ratOn_bound`** (`c ∈ L_W(φ⁻¹)` ⇒ `c·K·L_W(φ) ⊆ K·germ Γ(W)`), `frrZK_germ_span_le`
  (`c' ∈ L_W(φ)` ⇒ `c'·K·germ Γ(W) ⊆ K·L_W(φ)`), `frrZK_span_mono_field`;
* **`frrZK_lattice0`**: on the chart `V₀` of `ZKChartField`, `I₀ = zdLat (zdφ0 K x) a₀` for finitely many `a₀`,
  and `span_{K(x)} a₀ = K(X)` (`c`, `c'` from `frrZRatOn_exists_ne_zero` for `φ⁻¹`, `φ`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial NumberField IntermediateField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR

/-- The ratio condition `hgt` for `φ⁻¹`. -/
theorem frrZ_hgt_inv {X : Scheme.{0}} [IsIntegral X] {ι : Type} {V : ι → X.Opens}
    (hV : ∀ i, genericPoint X ∈ V i) {φ : ι → X.functionFieldˣ}
    (hgt : ∀ i j, ∃ t : Γ(X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : X.functionField) = φ i)
    (i j : ι) : ∃ t : Γ(X, V i ⊓ V j),
      frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * ((φ⁻¹) j : X.functionField) = (φ⁻¹) i := by
  obtain ⟨t, ht⟩ := hgt j i
  refine ⟨resO (inf_comm (V i) (V j)).le t, ?_⟩
  rw [frrZGerm_res, Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, ← ht]
  have h0 : (φ j : X.functionField) ≠ 0 := (φ j).ne_zero
  have h1 : frrZGerm (V j ⊓ V i) ⟨hV j, hV i⟩ t ≠ 0 := fun h => (φ j).ne_zero (by rw [← ht, h, zero_mul])
  field_simp

theorem frrZRatOn_congr {X : Scheme.{0}} [IsIntegral X] {ι : Type} (V : ι → X.Opens)
    (hV : ∀ i, genericPoint X ∈ V i) {W W' : X.Opens} (h : W = W') (hW : genericPoint X ∈ W)
    (hW' : genericPoint X ∈ W') (φ : ι → X.functionFieldˣ) (f : X.functionField) :
    f ∈ frrZRatOn V hV W hW φ ↔ f ∈ frrZRatOn V hV W' hW' φ := by
  subst h; rfl

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))
  {ι : Type} (V : ι → C.X.Opens) (hV : ∀ i, genericPoint C.X ∈ V i)

include hK in
/-- **`K·L_W(φ) = {m : ∃ r ∈ 𝓞 K ∖ 0, r m ∈ L_W(φ)}`** (`ZTensorSpan`). -/
theorem frrZK_mem_span_ratOn_iff {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (φ : ι → C.X.functionFieldˣ)
    (m : C.X.functionField) :
    m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) ↔
      ∃ r : 𝓞 K, r ≠ 0 ∧ algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) * m ∈ frrZRatOn V hV W hW φ := by
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  let M : Submodule (𝓞 K) C.X.functionField :=
    { (frrZRatOn V hV W hW φ).toAddSubmonoid with
      smul_mem' := fun r f hf => by
        change algebraMap K _ (algebraMap (𝓞 K) K r) * f ∈ frrZRatOn V hV W hW φ
        rw [hK, ← frrZGerm_res le_top hW]
        exact frrZRatOn_germ_mul V hV hW φ _ hf }
  exact frrZ_mem_span_iff (K := K) M m

variable {φ : ι → C.X.functionFieldˣ}

include hK in
/-- `K·L_W(φ)` is stable under `germ Γ(W)`. -/
theorem frrZK_span_ratOn_germ_mul {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (a : Γ(C.X, W))
    {m : C.X.functionField} (hm : m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField)) :
    frrZGerm W hW a * m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) := by
  obtain ⟨r, hr, hrm⟩ := (frrZK_mem_span_ratOn_iff C hK V hV hW φ m).mp hm
  refine (frrZK_mem_span_ratOn_iff C hK V hV hW φ _).mpr ⟨r, hr, ?_⟩
  rw [mul_left_comm]
  exact frrZRatOn_germ_mul V hV hW φ a hrm

include hK in
/-- **`c · K·L_W(φ) ⊆ K·germ Γ(W)`** for `c ∈ L_W(φ⁻¹)`. -/
theorem frrZK_span_ratOn_bound (hcov : ∀ x : C.X, ∃ i, x ∈ V i) {W : C.X.Opens} (hW : genericPoint C.X ∈ W)
    {c : C.X.functionField} (hc : c ∈ frrZRatOn V hV W hW φ⁻¹) {m : C.X.functionField}
    (hm : m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField)) :
    c * m ∈ Submodule.span K (Set.range (frrZGerm W hW)) := by
  obtain ⟨r, hr, hrm⟩ := (frrZK_mem_span_ratOn_iff C hK V hV hW φ m).mp hm
  have h1 := frrZRatOn_mul V hV hW hc hrm
  rw [inv_mul_cancel] at h1
  obtain ⟨t, ht⟩ := (frrZRatOn_one_iff V hV hcov hW _).mp h1
  have hr0 : algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hr)
  have : c * m = (algebraMap (𝓞 K) K r)⁻¹ • frrZGerm W hW t := by
    rw [ht, Algebra.smul_def, map_inv₀]
    field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- `c' · K·germ Γ(W) ⊆ K·L_W(φ)` for `c' ∈ L_W(φ)`. -/
theorem frrZK_germ_span_le {W : C.X.Opens} (hW : genericPoint C.X ∈ W) {c' : C.X.functionField}
    (hc' : c' ∈ frrZRatOn V hV W hW φ) {b : C.X.functionField}
    (hb : b ∈ Submodule.span K (Set.range (frrZGerm W hW))) :
    c' * b ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) := by
  induction hb using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, rfl⟩ := h
    rw [mul_comm]
    exact Submodule.subset_span (frrZRatOn_germ_mul V hV hW φ t hc')
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul e _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ e h

variable (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)
  (hcov : ∀ x : C.X, ∃ i, x ∈ V i)
  (hgt : ∀ i j, ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : C.X.functionField) = φ i)
  (hx : Transcendental K (frrZKx C σ hSmooth hη0))

omit [NumberField K] in
/-- `E = K(x)`-spans over a smaller field `K(y) ⊆ K(x)` are contained in `K(x)`-spans. -/
theorem frrZK_span_mono_field {F : Type} [Field F] [Algebra K F] {E₁ E₂ : IntermediateField K F} (h : E₁ ≤ E₂)
    (S : Set F) : (Submodule.span E₁ S : Set F) ⊆ Submodule.span E₂ S := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem _ h' => exact Submodule.subset_span h'
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul e g _ hg => exact Submodule.smul_mem _ (⟨e, h e.2⟩ : E₂) hg

include hK hcov hgt in
/-- **(R2) on `V₀`**: `I₀ = K·L_{V₀}(φ)` is a `K[x]`-lattice `zdLat a₀` spanning `K(X)` over `K(x)`. -/
theorem frrZK_lattice0 : ∃ (n : ℕ) (a : Fin n → C.X.functionField),
    zdLat (zdφ0 K (frrZKUnit _ hx)) a =
      Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField) ∧
    Submodule.span K⟮frrZKx C σ hSmooth hη0⟯ (Set.range a) = ⊤ := by
  have hA := frrZKA0_span C σ hSmooth hη0 hK
  obtain ⟨c, hc0, hc⟩ := frrZRatOn_exists_ne_zero V hV (frrZ_hgt_inv hV hgt) hcov
    (frrZKChartV0_affine C σ hSmooth) hη0
  obtain ⟨c', hc'0, hc'⟩ := frrZRatOn_exists_ne_zero V hV hgt hcov (frrZKChartV0_affine C σ hSmooth) hη0
  obtain ⟨n, a, ha⟩ := frrZK_lattice_fg (frrZKA0 C σ hSmooth hη0 hK) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩
    (frrZKA0_finite C σ hSmooth hη0 hK) ((frrZKUnit _ hx : K⟮frrZKx C σ hSmooth hη0⟯)) rfl _
    (fun m hm => frrZK_span_ratOn_germ_mul C hK V hV hη0 (frrZKRatio0 C σ hSmooth) hm) c hc0
    (fun m hm => by
      have := frrZK_span_ratOn_bound C hK V hV hcov hη0 hc hm
      rwa [← hA] at this)
  refine ⟨n, a, ha, frrZK_lattice_span_top (frrZKA0 C σ hSmooth hη0 hK)
    (frrZK_span_eq_top _ ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩ (frrZKA0_finite C σ hSmooth hη0 hK)
      (frrZKA0_frac C σ hSmooth hη0 hK)) (zdφ0 K (frrZKUnit _ hx)) a c' hc'0 fun b hb => ?_⟩
  rw [ha]
  have hb' : b ∈ Submodule.span K (Set.range (frrZGerm _ hη0)) := by
    rw [← hA]; exact hb
  exact frrZK_germ_span_le C V hV hη0 hc' hb'

end ArithCoh.Deligne.FRR
