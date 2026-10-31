import RequestProject.Deligne.FRR.ZChartSections
import RequestProject.Deligne.FRR.ZTensorSpan

/-! # `K ⊗_R H⁰` of a represented line bundle inside `K(X)` (worker wF1, row Z15 (iii) on `X_K`)

Continues `ZChartSections` (`frrZHR0Equiv : HR φb F 0 ≃+ L(φ)`), for `R →+* Γ(X, O)` (FRR: `O_K`).
* `frrZHR0Equiv_smul`: `frrZHR0Equiv (r • x) = germ(φb r) · frrZHR0Equiv x`: the base action on `HR`
  (`baseAct`, through `H0AddEquiv`'s naturality `H0AddEquiv_comp_mk₀`) is multiplication by `φb r`
  on sections, the iso `e` is `O_X`-linear, and `ChartSec`'s scalar action is coordinatewise;
* `frrZRatSubmodule`: `L(φ)` as an `R`-submodule of `K(X)` (`R` acting via `hA`);
* `frrZHR0LinearEquiv : HR φb F 0 ≃ₗ[R] L(φ)`;
* **`frrZGenericH0Equiv : K ⊗[R] HR φb F 0 ≃ₗ[K] K·L(φ)`**, `K = Frac R` acting on `K(X)`, and
  `frrZ_finrank_generic`; with `frrZ_mem_span_iff`, `K·L(φ) = {f : ∃ r ≠ 0, r f ∈ L(φ)}`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}
variable {V : ι → X.Opens} (hV : ∀ i, genericPoint X ∈ V i) {g : ChartCocycle V} {φ : ι → X.functionFieldˣ}
  (hg : ∀ i j, frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) * (φ j : X.functionField) = φ i)

omit [IsIntegral X] in
theorem frrZTopSectionsEquiv_smul {F G : X.Modules} (e : F ≅ G) (a : Γ(X, ⊤))
    (s : (modAb F).val.obj (op ⊤)) :
    frrZTopSectionsEquiv e ((a • (show Γ(F, ⊤) from s)) : Γ(F, ⊤)) =
      (a • (show Γ(G, ⊤) from frrZTopSectionsEquiv e s) : Γ(G, ⊤)) :=
  (e.hom.val.app (op ⊤)).hom.map_smul a s

theorem frrZChartRat_smul (i₀ : ι) (a : Γ(X, ⊤)) (s : ChartSec V g ⊤) :
    frrZChartRat hV (φ := φ) i₀ (a • s) = frrZGerm ⊤ trivial a * frrZChartRat hV (φ := φ) i₀ s := by
  unfold frrZChartRat
  rw [ChartSec.smul_apply, map_mul, frrZGerm_res, mul_assoc]

/-- **`frrZHR0Equiv` is base-linear**: `r` acts on `L(φ)` by the germ of `φb r`. -/
theorem frrZHR0Equiv_smul {R : Type} [CommRing R] (φb : R →+* Γ(X, ⊤)) {F : X.Modules}
    (e : F ≅ chartModule V g) (i₀ : ι) (r : R) (x : HR φb F 0) :
    (frrZHR0Equiv hV hg φb e i₀ (r • x) : X.functionField) =
      frrZGerm ⊤ trivial (φb r) * frrZHR0Equiv hV hg φb e i₀ x := by
  have h1 : ArithCoh.SheafCoh.H0AddEquiv (modAb F) ⊤ (r • x) =
      (baseAct φb F r).val.app (op ⊤) (ArithCoh.SheafCoh.H0AddEquiv (modAb F) ⊤ x) :=
    ArithCoh.SheafCoh.H0AddEquiv_comp_mk₀ ⊤ x _
  change frrZChartRat hV i₀ (frrZTopSectionsEquiv e (ArithCoh.SheafCoh.H0AddEquiv (modAb F) ⊤ (r • x))) = _
  rw [h1, baseAct_app]
  erw [frrZTopSectionsEquiv_smul e]
  rw [frrZChartRat_smul]
  congr 1
  simp [baseSec]

variable {R : Type} [CommRing R] (φb : R →+* Γ(X, ⊤)) [Algebra R X.functionField]
  (hA : ∀ r, algebraMap R X.functionField r = frrZGerm ⊤ trivial (φb r))

/-- `L(φ)` as an `R`-submodule of `K(X)` (`R` acting through `φb` and the generic germ). -/
def frrZRatSubmodule (φ : ι → X.functionFieldˣ) : Submodule R X.functionField where
  toAddSubmonoid := (frrZRatSpace V hV φ).toAddSubmonoid
  smul_mem' r f hf i := by
    obtain ⟨t, ht⟩ := hf i
    refine ⟨resO le_top (φb r) * t, ?_⟩
    change frrZGerm _ _ (resO le_top (φb r) * t) = (r • f) * (φ i : X.functionField)
    rw [map_mul, frrZGerm_res, ht, Algebra.smul_def, hA, mul_assoc]

theorem mem_frrZRatSubmodule (f : X.functionField) :
    f ∈ frrZRatSubmodule hV φb hA φ ↔ f ∈ frrZRatSpace V hV φ := Iff.rfl

/-- **`H⁰ ≃ₗ[R] L(φ)`**: `frrZHR0Equiv` as an `R`-linear equivalence. -/
def frrZHR0LinearEquiv {F : X.Modules} (e : F ≅ chartModule V g) (i₀ : ι) :
    HR φb F 0 ≃ₗ[R] frrZRatSubmodule hV φb hA φ where
  toFun x := ⟨frrZHR0Equiv hV hg φb e i₀ x, (frrZHR0Equiv hV hg φb e i₀ x).2⟩
  invFun f := (frrZHR0Equiv hV hg φb e i₀).symm ⟨f.1, f.2⟩
  left_inv x := by simp
  right_inv f := by simp
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by
    change (frrZHR0Equiv hV hg φb e i₀ (r • x) : X.functionField) = r • _
    rw [frrZHR0Equiv_smul, Algebra.smul_def, hA])

variable [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra K X.functionField] [IsScalarTower R K X.functionField]

/-- **`K ⊗_R H⁰(X, F) ≃ₗ[K] K·L(φ)`** (the generic-fibre sections inside `K(X)`). -/
def frrZGenericH0Equiv {F : X.Modules} (e : F ≅ chartModule V g) (i₀ : ι) :
    K ⊗[R] HR φb F 0 ≃ₗ[K] Submodule.span K (frrZRatSubmodule hV φb hA φ : Set X.functionField) :=
  (LinearEquiv.baseChange R K _ _ (frrZHR0LinearEquiv hV hg φb hA e i₀)).trans
    (frrZTensorSpanEquiv _)

include hg in
/-- **`finrank_K (K ⊗_R H⁰(X, F)) = finrank_K (K·L(φ))`.** -/
theorem frrZ_finrank_generic {F : X.Modules} (e : F ≅ chartModule V g) (i₀ : ι) :
    Module.finrank K (K ⊗[R] HR φb F 0) =
      Module.finrank K (Submodule.span K (frrZRatSubmodule hV φb hA φ : Set X.functionField)) :=
  (frrZGenericH0Equiv hV hg φb hA K e i₀).finrank_eq

end ArithCoh.Deligne.FRR
