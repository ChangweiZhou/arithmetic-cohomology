import Mathlib.AlgebraicGeometry.FunctionField
import RequestProject.ProjectiveTwists.FiniteChartGluing
import RequestProject.BaseLinear.SchemeActionCore
import RequestProject.SheafCohomology.H0SectionsCore

/-! # Global sections of a chart line bundle as a Riemann–Roch space (worker wF1, row Z15 (iii))

`X` integral, `V : ι → Opens X` charts all containing the generic point, `g` a chart cocycle
(`chartModule V g`, sections `a_i = g_ij a_j`) whose transitions have germs `φ_i / φ_j` in `K(X)`
(`hg`). This is exactly FRR's `FrrCanonicalRep V hV F φ` (rr/FaltingsCanonicalCartierCocycle.lean),
which FRR proves for `RR.divisorSheaf D` with `φ_x = ∏_p τ_p^{D p}` (`frrCanonicalRep_divisorSheaf`).
* `frrZRatSpace V hV φ = {f ∈ K(X) : ∀ i, f·φ_i ∈ Γ(V_i, O)}` (an additive subgroup of `K(X)`);
* `frrZRatSpace_mul`: `L(φ)·L(ψ) ⊆ L(φψ)`;
* `frrZChartRatEquiv`: `Γ(X, chartModule V g) ≃+ L(φ)`, `s ↦ s_i/φ_i` (independent of `i`);
* `frrZHR0Equiv`: for `F ≅ chartModule V g`, the actual `H⁰ = HR φb F 0` (Mathlib's derived-functor
  `H⁰`) is additively `L(φ)`; `frrZHR0_nontrivial`: a nonzero class gives `f ≠ 0` in `L(φ)`.
`frrZGerm` is FRR's `frrCanonicalGermK` (rr/FaltingsCanonicalCartierPoints.lean) by definition.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

/-- The germ at the generic point (FRR's `frrCanonicalGermK`). -/
abbrev frrZGerm (U : X.Opens) (hU : genericPoint X ∈ U) : Γ(X, U) →+* X.functionField :=
  (X.presheaf.germ U (genericPoint X) hU).hom

theorem frrZGerm_injective (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Injective (frrZGerm U hU) :=
  germ_injective_of_isIntegral X (genericPoint X) hU

theorem frrZGerm_res {U W : X.Opens} (h : W ≤ U) (hW : genericPoint X ∈ W) (s : Γ(X, U)) :
    frrZGerm W hW (resO h s) = frrZGerm U (h hW) s :=
  X.presheaf.germ_res_apply (homOfLE h) _ hW s

variable (V : ι → X.Opens) (hV : ∀ i, genericPoint X ∈ V i)

/-- **The Riemann–Roch space** `L(φ) = {f : ∀ i, f φ_i ∈ Γ(V_i, O)}`. -/
def frrZRatSpace (φ : ι → X.functionFieldˣ) : AddSubgroup X.functionField where
  carrier := {f | ∀ i, ∃ t : Γ(X, V i), frrZGerm (V i) (hV i) t = f * φ i}
  add_mem' {a b} ha hb i := by
    obtain ⟨t, ht⟩ := ha i
    obtain ⟨t', ht'⟩ := hb i
    exact ⟨t + t', by rw [map_add, ht, ht', add_mul]⟩
  zero_mem' i := ⟨0, by rw [map_zero, zero_mul]⟩
  neg_mem' {a} ha i := by
    obtain ⟨t, ht⟩ := ha i
    exact ⟨-t, by rw [map_neg, ht, neg_mul]⟩

theorem mem_frrZRatSpace (φ : ι → X.functionFieldˣ) (f : X.functionField) :
    f ∈ frrZRatSpace V hV φ ↔ ∀ i, ∃ t : Γ(X, V i), frrZGerm (V i) (hV i) t = f * φ i :=
  Iff.rfl

/-- **Multiplication** `L(φ)·L(ψ) ⊆ L(φψ)`. -/
theorem frrZRatSpace_mul {φ ψ : ι → X.functionFieldˣ} {f f' : X.functionField}
    (hf : f ∈ frrZRatSpace V hV φ) (hf' : f' ∈ frrZRatSpace V hV ψ) :
    f * f' ∈ frrZRatSpace V hV (φ * ψ) := by
  intro i
  obtain ⟨t, ht⟩ := hf i
  obtain ⟨t', ht'⟩ := hf' i
  refine ⟨t * t', ?_⟩
  rw [map_mul, ht, ht', Pi.mul_apply, Units.val_mul]
  ring

variable {V} {g : ChartCocycle V} {φ : ι → X.functionFieldˣ}
  (hg : ∀ i j, frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) * (φ j : X.functionField) = φ i)

theorem frrZ_top_mem {U : X.Opens} (h : genericPoint X ∈ U) : genericPoint X ∈ (⊤ ⊓ U : X.Opens) :=
  ⟨trivial, h⟩

include hg in
/-- Cross-multiplied independence: `s_i φ_j = s_j φ_i` in `K(X)`. -/
theorem frrZChart_germ_cross (s : ChartSec V g ⊤) (i j : ι) :
    frrZGerm _ (frrZ_top_mem (hV i)) (s.1 i) * (φ j : X.functionField) =
      frrZGerm _ (frrZ_top_mem (hV j)) (s.1 j) * φ i := by
  have hW : genericPoint X ∈ (⊤ ⊓ (V i ⊓ V j) : X.Opens) := ⟨trivial, hV i, hV j⟩
  have h := congrArg (frrZGerm _ hW) (s.compat i j)
  rw [map_mul, frrZGerm_res, frrZGerm_res, frrZGerm_res] at h
  rw [h, ← hg i j]
  ring

/-- The rational function `s_{i₀}/φ_{i₀}` of a global section. -/
def frrZChartRat (i₀ : ι) (s : ChartSec V g ⊤) : X.functionField :=
  frrZGerm _ (frrZ_top_mem (hV i₀)) (s.1 i₀) * ((φ i₀)⁻¹ : X.functionFieldˣ)

include hg in
theorem frrZChartRat_mul_eq (i₀ : ι) (s : ChartSec V g ⊤) (i : ι) :
    frrZChartRat hV (φ := φ) i₀ s * φ i = frrZGerm _ (frrZ_top_mem (hV i)) (s.1 i) := by
  unfold frrZChartRat
  rw [mul_assoc, mul_comm _ (φ i : X.functionField), ← mul_assoc, frrZChart_germ_cross hV hg s i₀ i,
    mul_assoc, Units.mul_inv, mul_one]

include hg in
theorem frrZChartRat_mem (i₀ : ι) (s : ChartSec V g ⊤) :
    frrZChartRat hV (φ := φ) i₀ s ∈ frrZRatSpace V hV φ := by
  intro i
  refine ⟨resO (le_inf le_top le_rfl : V i ≤ ⊤ ⊓ V i) (s.1 i), ?_⟩
  rw [frrZGerm_res, frrZChartRat_mul_eq hV hg]

/-- The additive map `Γ(X, chartModule V g) → L(φ)`. -/
def frrZChartRatHom (i₀ : ι) : ChartSec V g ⊤ →+ frrZRatSpace V hV φ where
  toFun s := ⟨frrZChartRat hV (φ := φ) i₀ s, frrZChartRat_mem hV hg i₀ s⟩
  map_zero' := by
    apply Subtype.ext
    change frrZGerm _ _ (0 : Γ(X, ⊤ ⊓ V i₀)) * _ = 0
    rw [map_zero, zero_mul]
  map_add' s t := by
    apply Subtype.ext
    change frrZGerm _ _ (s.1 i₀ + t.1 i₀) * _ = frrZGerm _ _ (s.1 i₀) * _ + frrZGerm _ _ (t.1 i₀) * _
    rw [map_add, add_mul]

theorem frrZChartRatHom_injective (i₀ : ι) :
    Function.Injective (frrZChartRatHom hV hg i₀) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have h0 : frrZChartRat hV (φ := φ) i₀ s = 0 := congrArg Subtype.val hs
  apply ChartSec.ext'
  intro i
  apply frrZGerm_injective _ (frrZ_top_mem (hV i))
  rw [← frrZChartRat_mul_eq hV hg i₀ s i, h0, zero_mul]
  exact (map_zero _).symm

theorem frrZChartRatHom_surjective (i₀ : ι) :
    Function.Surjective (frrZChartRatHom hV hg i₀) := by
  rintro ⟨f, hf⟩
  choose t ht using id hf
  let s : ChartSec V g ⊤ := ⟨fun i => resO (inf_le_right : ⊤ ⊓ V i ≤ V i) (t i), by
    intro i j
    have hW : genericPoint X ∈ (⊤ ⊓ (V i ⊓ V j) : X.Opens) := ⟨trivial, hV i, hV j⟩
    apply frrZGerm_injective _ hW
    rw [map_mul, resO_resO, resO_resO, frrZGerm_res, frrZGerm_res, frrZGerm_res, ht, ht, ← hg i j]
    ring⟩
  refine ⟨s, Subtype.ext ?_⟩
  change frrZGerm _ _ (resO _ (t i₀)) * _ = f
  rw [frrZGerm_res, ht, mul_assoc, Units.mul_inv, mul_one]

/-- **`Γ(X, chartModule V g) ≃+ L(φ)`**. -/
def frrZChartRatEquiv (i₀ : ι) : ChartSec V g ⊤ ≃+ frrZRatSpace V hV φ :=
  AddEquiv.ofBijective (frrZChartRatHom hV hg i₀)
    ⟨frrZChartRatHom_injective hV hg i₀, frrZChartRatHom_surjective hV hg i₀⟩

theorem frrZChartRatEquiv_apply (i₀ : ι) (s : ChartSec V g ⊤) (i : ι) :
    ((frrZChartRatEquiv hV hg i₀ s : frrZRatSpace V hV φ) : X.functionField) * φ i =
      frrZGerm _ (frrZ_top_mem (hV i)) (s.1 i) :=
  frrZChartRat_mul_eq hV hg i₀ s i

/-- Sections over `⊤` of an iso of `O_X`-modules. -/
def frrZTopSectionsEquiv {F G : X.Modules} (e : F ≅ G) :
    (modAb F).val.obj (op ⊤) ≃+ (modAb G).val.obj (op ⊤) :=
  (((sheafToPresheaf _ _).mapIso ((SheafOfModules.toSheaf X.ringCatSheaf).mapIso e)).app
    (op ⊤)).addCommGroupIsoToAddEquiv

/-- **The actual `H⁰` of a represented line bundle is `L(φ)`.** -/
def frrZHR0Equiv {R : Type} [CommRing R] (φb : R →+* Γ(X, ⊤)) {F : X.Modules}
    (e : F ≅ chartModule V g) (i₀ : ι) : HR φb F 0 ≃+ frrZRatSpace V hV φ :=
  ((ArithCoh.SheafCoh.H0AddEquiv (modAb F) ⊤).trans (frrZTopSectionsEquiv e)).trans
    (frrZChartRatEquiv hV hg i₀)

include hg in
/-- A nonzero `H⁰` class gives a nonzero `f ∈ L(φ)`. -/
theorem frrZHR0_nontrivial {R : Type} [CommRing R] (φb : R →+* Γ(X, ⊤)) {F : X.Modules}
    (e : F ≅ chartModule V g) (i₀ : ι) (h : Nontrivial (HR φb F 0)) :
    ∃ f : X.functionField, f ≠ 0 ∧ f ∈ frrZRatSpace V hV φ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : HR φb F 0)
  refine ⟨(frrZHR0Equiv hV hg φb e i₀ x : X.functionField), fun h0 => hx ?_, (frrZHR0Equiv hV hg φb e i₀ x).2⟩
  exact (frrZHR0Equiv hV hg φb e i₀).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (frrZHR0Equiv hV hg φb e i₀))).symm))

end ArithCoh.Deligne.FRR
