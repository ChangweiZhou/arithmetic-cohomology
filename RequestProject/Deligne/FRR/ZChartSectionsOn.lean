import RequestProject.Deligne.FRR.ZNormalSections

/-! # Sections of a chart line bundle over an arbitrary open `W` (worker wF1, row Z15 `hdual`, (R2))

`ZChartSections` (`frrZRatSpace`, `frrZChartRatEquiv`) over `⊤`, redone over any open `W ∋ η`
(`η` the generic point of the integral scheme `X`), as needed for the affine charts `V₀`, `V₁` of
the arithmetic surface:
* `frrZ_germ_mem_of_cover`: a rational function that is the germ of a section on each `U ⊓ Wₖ`
  (`Wₖ` covering `U`) is the germ of a section on `U` (via `frrZ_exists_section_of_stalks`);
* **`frrZRatOn V hV W hW φ = {f : ∀ i, f φᵢ ∈ germ Γ(W ⊓ Vᵢ)}`**, `frrZRatOn_mono` (restriction),
  `frrZRatOn_germ_mul` (`Γ(W)`-stable), `frrZRatOn_mul`, **`frrZRatOn_one_iff`** (`φ = 1`: germs of `Γ(W)`);
* **`frrZChartRatOnEquiv : Γ(W, chartModule V g) ≃+ frrZRatOn W φ`** (`s ↦ s_{i₀}/φ_{i₀}`), with
  `frrZChartRatOnEquiv_apply`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

/-- **Gluing germs**: `f` is a germ on `U` if it is a germ on every `U ⊓ Wₖ`, `Wₖ` covering `U`. -/
theorem frrZ_germ_mem_of_cover {U : X.Opens} (hU : genericPoint X ∈ U) {κ : Type} (W : κ → X.Opens)
    (hW : ∀ x ∈ U, ∃ k, x ∈ W k) (f : X.functionField)
    (h : ∀ k (hk : genericPoint X ∈ U ⊓ W k), ∃ t : Γ(X, U ⊓ W k), frrZGerm _ hk t = f) :
    ∃ t : Γ(X, U), frrZGerm U hU t = f := by
  refine frrZ_exists_section_of_stalks hU f fun x hx => ?_
  obtain ⟨k, hk⟩ := hW x hx
  have hxk : x ∈ U ⊓ W k := ⟨hx, hk⟩
  obtain ⟨t, ht⟩ := h k (frrZ_generic_mem hxk)
  exact ⟨X.presheaf.germ _ x hxk t, (frrZ_germ_eq_stalk (frrZ_generic_mem hxk) hxk t).symm.trans ht⟩

variable (V : ι → X.Opens) (hV : ∀ i, genericPoint X ∈ V i)

/-- **`L_W(φ) = {f : ∀ i, f φᵢ ∈ germ Γ(W ⊓ Vᵢ)}`.** -/
def frrZRatOn (W : X.Opens) (hW : genericPoint X ∈ W) (φ : ι → X.functionFieldˣ) :
    AddSubgroup X.functionField where
  carrier := {f | ∀ i, ∃ t : Γ(X, W ⊓ V i), frrZGerm (W ⊓ V i) ⟨hW, hV i⟩ t = f * φ i}
  add_mem' {a b} ha hb i := by
    obtain ⟨t, ht⟩ := ha i
    obtain ⟨t', ht'⟩ := hb i
    exact ⟨t + t', by rw [map_add, ht, ht', add_mul]⟩
  zero_mem' i := ⟨0, by rw [map_zero, zero_mul]⟩
  neg_mem' {a} ha i := by
    obtain ⟨t, ht⟩ := ha i
    exact ⟨-t, by rw [map_neg, ht, neg_mul]⟩

theorem mem_frrZRatOn {W : X.Opens} (hW : genericPoint X ∈ W) (φ : ι → X.functionFieldˣ)
    (f : X.functionField) : f ∈ frrZRatOn V hV W hW φ ↔
      ∀ i, ∃ t : Γ(X, W ⊓ V i), frrZGerm (W ⊓ V i) ⟨hW, hV i⟩ t = f * φ i := Iff.rfl

/-- Restriction: `L_W(φ) ⊆ L_{W'}(φ)` for `W' ≤ W`. -/
theorem frrZRatOn_mono {W W' : X.Opens} (hWW : W' ≤ W) (hW' : genericPoint X ∈ W')
    (φ : ι → X.functionFieldˣ) {f : X.functionField} (hf : f ∈ frrZRatOn V hV W (hWW hW') φ) :
    f ∈ frrZRatOn V hV W' hW' φ := fun i => by
  obtain ⟨t, ht⟩ := hf i
  exact ⟨resO (inf_le_inf_right _ hWW) t, by rw [frrZGerm_res, ht]⟩

/-- `L_W(φ)` is a `Γ(W)`-module. -/
theorem frrZRatOn_germ_mul {W : X.Opens} (hW : genericPoint X ∈ W) (φ : ι → X.functionFieldˣ)
    (a : Γ(X, W)) {f : X.functionField} (hf : f ∈ frrZRatOn V hV W hW φ) :
    frrZGerm W hW a * f ∈ frrZRatOn V hV W hW φ := fun i => by
  obtain ⟨t, ht⟩ := hf i
  exact ⟨resO inf_le_left a * t, by rw [map_mul, frrZGerm_res, ht, mul_assoc]⟩

/-- `L_W(φ) · L_W(ψ) ⊆ L_W(φψ)`. -/
theorem frrZRatOn_mul {W : X.Opens} (hW : genericPoint X ∈ W) {φ ψ : ι → X.functionFieldˣ}
    {f f' : X.functionField} (hf : f ∈ frrZRatOn V hV W hW φ) (hf' : f' ∈ frrZRatOn V hV W hW ψ) :
    f * f' ∈ frrZRatOn V hV W hW (φ * ψ) := fun i => by
  obtain ⟨t, ht⟩ := hf i
  obtain ⟨t', ht'⟩ := hf' i
  refine ⟨t * t', ?_⟩
  rw [map_mul, ht, ht', Pi.mul_apply, Units.val_mul]
  ring

/-- **`L_W(1)` is `germ Γ(W)`** (the `Vᵢ` cover `X`). -/
theorem frrZRatOn_one_iff (hcov : ∀ x : X, ∃ i, x ∈ V i) {W : X.Opens} (hW : genericPoint X ∈ W)
    (f : X.functionField) : f ∈ frrZRatOn V hV W hW 1 ↔ ∃ t : Γ(X, W), frrZGerm W hW t = f := by
  constructor
  · intro hf
    refine frrZ_germ_mem_of_cover hW V (fun x _ => hcov x) f fun i _ => ?_
    obtain ⟨t, ht⟩ := hf i
    exact ⟨t, by rw [ht, Pi.one_apply, Units.val_one, mul_one]⟩
  · rintro ⟨t, rfl⟩ i
    exact ⟨resO inf_le_left t, by rw [frrZGerm_res, Pi.one_apply, Units.val_one, mul_one]⟩

variable {V} {g : ChartCocycle V} {φ : ι → X.functionFieldˣ}
  (hg : ∀ i j, frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) * (φ j : X.functionField) = φ i)
  {W : X.Opens} (hW : genericPoint X ∈ W)

include hg in
theorem frrZChartOn_germ_cross (s : ChartSec V g W) (i j : ι) :
    frrZGerm (W ⊓ V i) ⟨hW, hV i⟩ (s.1 i) * (φ j : X.functionField) = frrZGerm (W ⊓ V j) ⟨hW, hV j⟩ (s.1 j) * φ i := by
  have hW' : genericPoint X ∈ (W ⊓ (V i ⊓ V j) : X.Opens) := ⟨hW, hV i, hV j⟩
  have h := congrArg (frrZGerm _ hW') (s.compat i j)
  rw [map_mul, frrZGerm_res, frrZGerm_res, frrZGerm_res] at h
  rw [h, ← hg i j]
  ring

/-- `s_{i₀}/φ_{i₀}` for a section over `W`. -/
def frrZChartRatOn (i₀ : ι) (s : ChartSec V g W) : X.functionField :=
  frrZGerm (W ⊓ V i₀) ⟨hW, hV i₀⟩ (s.1 i₀) * ((φ i₀)⁻¹ : X.functionFieldˣ)

include hg in
theorem frrZChartRatOn_mul_eq (i₀ : ι) (s : ChartSec V g W) (i : ι) :
    frrZChartRatOn hV hW (φ := φ) i₀ s * φ i = frrZGerm (W ⊓ V i) ⟨hW, hV i⟩ (s.1 i) := by
  unfold frrZChartRatOn
  rw [mul_assoc, mul_comm _ (φ i : X.functionField), ← mul_assoc, frrZChartOn_germ_cross hV hg hW s i₀ i,
    mul_assoc, Units.mul_inv, mul_one]

/-- The additive map `Γ(W, chartModule V g) → L_W(φ)`. -/
def frrZChartRatOnHom (i₀ : ι) : ChartSec V g W →+ frrZRatOn V hV W hW φ where
  toFun s := ⟨frrZChartRatOn hV hW (φ := φ) i₀ s, fun i => ⟨s.1 i, (frrZChartRatOn_mul_eq hV hg hW i₀ s i).symm⟩⟩
  map_zero' := by
    apply Subtype.ext
    change frrZGerm _ _ (0 : Γ(X, W ⊓ V i₀)) * _ = 0
    rw [map_zero, zero_mul]
  map_add' s t := by
    apply Subtype.ext
    change frrZGerm _ _ (s.1 i₀ + t.1 i₀) * _ = frrZGerm _ _ (s.1 i₀) * _ + frrZGerm _ _ (t.1 i₀) * _
    rw [map_add, add_mul]

theorem frrZChartRatOnHom_bijective (i₀ : ι) : Function.Bijective (frrZChartRatOnHom hV hg hW i₀) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun s hs => ?_, ?_⟩
  · have h0 : frrZChartRatOn hV hW (φ := φ) i₀ s = 0 := congrArg Subtype.val hs
    apply ChartSec.ext'
    intro i
    apply frrZGerm_injective (W ⊓ V i) ⟨hW, hV i⟩
    rw [← frrZChartRatOn_mul_eq hV hg hW i₀ s i, h0, zero_mul]
    exact (map_zero _).symm
  · rintro ⟨f, hf⟩
    choose t ht using id hf
    let s : ChartSec V g W := ⟨t, by
      intro i j
      have hW' : genericPoint X ∈ (W ⊓ (V i ⊓ V j) : X.Opens) := ⟨hW, hV i, hV j⟩
      apply frrZGerm_injective _ hW'
      rw [map_mul, frrZGerm_res, frrZGerm_res, frrZGerm_res, ht, ht, ← hg i j]
      ring⟩
    refine ⟨s, Subtype.ext ?_⟩
    change frrZGerm _ _ (t i₀) * _ = f
    rw [ht, mul_assoc, Units.mul_inv, mul_one]

/-- **`Γ(W, chartModule V g) ≃+ L_W(φ)`.** -/
def frrZChartRatOnEquiv (i₀ : ι) : ChartSec V g W ≃+ frrZRatOn V hV W hW φ :=
  AddEquiv.ofBijective (frrZChartRatOnHom hV hg hW i₀) (frrZChartRatOnHom_bijective hV hg hW i₀)

theorem frrZChartRatOnEquiv_apply (i₀ : ι) (s : ChartSec V g W) (i : ι) :
    ((frrZChartRatOnEquiv hV hg hW i₀ s : frrZRatOn V hV W hW φ) : X.functionField) * φ i =
      frrZGerm (W ⊓ V i) ⟨hW, hV i⟩ (s.1 i) :=
  frrZChartRatOn_mul_eq hV hg hW i₀ s i

/-- `Γ(W)`-linearity: `a • s ↦ germ a · (s/φ)`. -/
theorem frrZChartRatOnEquiv_smul (i₀ : ι) (a : Γ(X, W)) (s : ChartSec V g W) :
    ((frrZChartRatOnEquiv hV hg hW i₀ (a • s) : frrZRatOn V hV W hW φ) : X.functionField) =
      frrZGerm W hW a * frrZChartRatOnEquiv hV hg hW i₀ s := by
  change frrZGerm _ _ ((a • s).1 i₀) * _ = _ * (frrZGerm _ _ (s.1 i₀) * _)
  rw [ChartSec.smul_apply, map_mul, frrZGerm_res, mul_assoc]

/-- Restriction to `W' ≤ W` is the identity on rational functions. -/
theorem frrZChartRatOnEquiv_res (i₀ : ι) {W' : X.Opens} (hWW : W' ≤ W) (hW' : genericPoint X ∈ W')
    (s : ChartSec V g W) :
    ((frrZChartRatOnEquiv hV hg hW' i₀ (chartRes hWW s) : frrZRatOn V hV W' hW' φ) : X.functionField) =
      frrZChartRatOnEquiv hV hg hW i₀ s := by
  change frrZGerm _ _ ((chartRes hWW s).1 i₀) * _ = frrZGerm _ _ (s.1 i₀) * _
  rw [chartRes_apply, frrZGerm_res]

end ArithCoh.Deligne.FRR
