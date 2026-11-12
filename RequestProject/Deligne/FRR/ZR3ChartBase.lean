import RequestProject.Deligne.FRR.ZKChartOrders

/-! # Row Z15 `hdual` (R3) steps 4–5: chart sections of a represented line bundle, base-changed (worker wF1)

Mathlib + our tree. `X` integral, `F ≅ chartModule V g` with local equations `φ` (cocycle `hg`), `R →+* Γ(X, ⊤)` lifting
the constants of `K(X)` (`hR`), `K = Frac R` (FRR: `R = 𝓞_K`).
* `frrR3ChartAdd : Γ(F, W) ≃+ L_W(φ)` (`e`, then `frrZChartRatOnEquiv`), `_smul` (`Γ(X, W)`-linear), `_res` (restriction is
  the identity on rational functions);
* **`frrR3ChartLin : Γ(F, W) ≃ₗ[R] L_W(φ)`** for `R` acting through any `ρ : R →+* Γ(X, W)` with `germ ∘ ρ = algebraMap`;
* **`frrR3ChartGen : K ⊗_R Γ(F, W) ≃ₗ[K] K·L_W(φ)`** (`frrZTensorSpanEquiv`), `_tmul`, **`frrR3ChartGen_natural`**
  (`K ⊗ res` is the inclusion `K·L_W(φ) ⊆ K·L_{W'}(φ)`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} {V : ι → X.Opens} (hV : ∀ i, genericPoint X ∈ V i)
  {g : ChartCocycle V} {φ : ι → X.functionFieldˣ}
  (hg : ∀ i j, frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ (g.transition i j) * (φ j : X.functionField) = φ i)
  {R : Type} [CommRing R] [Algebra R X.functionField] (φb : R →+* Γ(X, ⊤))
  (hR : ∀ r, algebraMap R X.functionField r = frrZGerm ⊤ trivial (φb r))
  {F : X.Modules} (e : F ≅ chartModule V g) (i₀ : ι)

/-- Sections of `F` over `W` as rational functions (through the chart model `e`). -/
def frrR3ChartAdd {W : X.Opens} (hW : genericPoint X ∈ W) : Γ(F, W) ≃+ frrZRatOn V hV W hW φ :=
  ((((sheafToPresheaf _ _).mapIso ((SheafOfModules.toSheaf X.ringCatSheaf).mapIso e)).app
    (op W)).addCommGroupIsoToAddEquiv).trans (frrZChartRatOnEquiv hV hg hW i₀)

theorem frrR3ChartAdd_smul {W : X.Opens} (hW : genericPoint X ∈ W) (a : Γ(X, W)) (s : Γ(F, W)) :
    (frrR3ChartAdd hV hg e i₀ hW (a • s) : X.functionField) =
      frrZGerm W hW a * frrR3ChartAdd hV hg e i₀ hW s := by
  have h : (e.hom.val.app (op W)).hom (a • s) = a • (e.hom.val.app (op W)).hom s :=
    (e.hom.val.app (op W)).hom.map_smul a s
  change ((frrZChartRatOnEquiv hV hg hW i₀ ((e.hom.val.app (op W)).hom (a • s)) : frrZRatOn V hV W hW φ) :
    X.functionField) = _
  rw [h]
  exact frrZChartRatOnEquiv_smul hV hg hW i₀ a _

theorem frrR3ChartAdd_res {W W' : X.Opens} (hWW : W' ≤ W) (hW : genericPoint X ∈ W)
    (hW' : genericPoint X ∈ W') (s : Γ(F, W)) :
    (frrR3ChartAdd hV hg e i₀ hW' (F.presheaf.map (homOfLE hWW).op s) : X.functionField) =
      frrR3ChartAdd hV hg e i₀ hW s := by
  have h : (e.hom.val.app (op W')).hom (F.presheaf.map (homOfLE hWW).op s) =
      chartRes hWW ((e.hom.val.app (op W)).hom s) :=
    congrArg (fun z => z s) (e.hom.mapPresheaf.naturality (homOfLE hWW).op)
  change ((frrZChartRatOnEquiv hV hg hW' i₀ ((e.hom.val.app (op W')).hom (F.presheaf.map (homOfLE hWW).op s)) :
    frrZRatOn V hV W' hW' φ) : X.functionField) = _
  rw [h]
  exact frrZChartRatOnEquiv_res hV hg hW i₀ hWW hW' _


/-- **`Γ(F, W) ≃ₗ[R] L_W(φ)`**, `R` acting on `Γ(F, W)` through any `ρ : R → Γ(X, W)` lifting the constants. -/
def frrR3ChartLin {W : X.Opens} (hW : genericPoint X ∈ W) (ρ : R →+* Γ(X, W))
    (hρ : ∀ r, frrZGerm W hW (ρ r) = algebraMap R X.functionField r) :
    letI : Module R Γ(F, W) := Module.compHom _ ρ
    Γ(F, W) ≃ₗ[R] frrZRatOnR V hV φb hR hW φ := by
  letI : Module R Γ(F, W) := Module.compHom _ ρ
  exact
    { toFun := fun s => ⟨frrR3ChartAdd hV hg e i₀ hW s, (frrR3ChartAdd hV hg e i₀ hW s).2⟩
      invFun := fun f => (frrR3ChartAdd hV hg e i₀ hW).symm ⟨f.1, f.2⟩
      left_inv := fun s => by simp
      right_inv := fun f => by simp
      map_add' := fun s t => Subtype.ext (by simp)
      map_smul' := fun r s => Subtype.ext (by
        change (frrR3ChartAdd hV hg e i₀ hW (ρ r • s) : X.functionField) = r • _
        rw [frrR3ChartAdd_smul, hρ, Algebra.smul_def]) }

theorem frrR3ChartLin_apply {W : X.Opens} (hW : genericPoint X ∈ W) (ρ : R →+* Γ(X, W))
    (hρ : ∀ r, frrZGerm W hW (ρ r) = algebraMap R X.functionField r) (s : Γ(F, W)) :
    (frrR3ChartLin hV hg φb hR e i₀ hW ρ hρ s : X.functionField) = frrR3ChartAdd hV hg e i₀ hW s := rfl

section Span
variable [IsDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K X.functionField]
  [IsScalarTower R K X.functionField]

/-- **`K ⊗_R Γ(F, W) ≃ₗ[K] K·L_W(φ)`** (`frrR3ChartLin`, then `frrZTensorSpanEquiv`). -/
def frrR3ChartGen {W : X.Opens} (hW : genericPoint X ∈ W) (ρ : R →+* Γ(X, W))
    (hρ : ∀ r, frrZGerm W hW (ρ r) = algebraMap R X.functionField r) :
    letI : Module R Γ(F, W) := Module.compHom _ ρ
    K ⊗[R] Γ(F, W) ≃ₗ[K] Submodule.span K (frrZRatOnR V hV φb hR hW φ : Set X.functionField) :=
  letI : Module R Γ(F, W) := Module.compHom _ ρ
  (LinearEquiv.baseChange R K _ _ (frrR3ChartLin hV hg φb hR e i₀ hW ρ hρ)).trans (frrZTensorSpanEquiv _)

theorem frrR3ChartGen_tmul {W : X.Opens} (hW : genericPoint X ∈ W) (ρ : R →+* Γ(X, W))
    (hρ : ∀ r, frrZGerm W hW (ρ r) = algebraMap R X.functionField r) (c : K) (s : Γ(F, W)) :
    letI : Module R Γ(F, W) := Module.compHom _ ρ
    frrR3ChartGen hV hg φb hR e i₀ hW ρ hρ (c ⊗ₜ s) =
      c • (⟨frrR3ChartAdd hV hg e i₀ hW s, Submodule.subset_span (frrR3ChartAdd hV hg e i₀ hW s).2⟩ :
        Submodule.span K (frrZRatOnR V hV φb hR hW φ : Set X.functionField)) := by
  letI : Module R Γ(F, W) := Module.compHom _ ρ
  haveI := frrZSpanIncl_isLocalizedModule (K := K) (frrZRatOnR V hV φb hR hW φ)
  simp only [frrR3ChartGen, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  exact (IsLocalizedModule.isBaseChange (nonZeroDivisors R) K
    (frrZSpanIncl (K := K) (frrZRatOnR V hV φb hR hW φ))).equiv_tmul c _

/-- **Restriction**: `K ⊗ res` corresponds to the inclusion `K·L_W(φ) ⊆ K·L_{W'}(φ)`. -/
theorem frrR3ChartGen_natural {W W' : X.Opens} (hWW : W' ≤ W) (hW : genericPoint X ∈ W)
    (hW' : genericPoint X ∈ W') (ρ : R →+* Γ(X, W)) (ρ' : R →+* Γ(X, W'))
    (hρ : ∀ r, frrZGerm W hW (ρ r) = algebraMap R X.functionField r)
    (hρ' : ∀ r, frrZGerm W' hW' (ρ' r) = algebraMap R X.functionField r)
    (res : letI : Module R Γ(F, W) := Module.compHom _ ρ
      letI : Module R Γ(F, W') := Module.compHom _ ρ'
      Γ(F, W) →ₗ[R] Γ(F, W'))
    (hres : ∀ s, res s = F.presheaf.map (homOfLE hWW).op s)
    (h : Submodule.span K (frrZRatOnR V hV φb hR hW φ : Set X.functionField) ≤
      Submodule.span K (frrZRatOnR V hV φb hR hW' φ : Set X.functionField))
    (x : letI : Module R Γ(F, W) := Module.compHom _ ρ
      K ⊗[R] Γ(F, W)) :
    letI : Module R Γ(F, W) := Module.compHom _ ρ
    letI : Module R Γ(F, W') := Module.compHom _ ρ'
    frrR3ChartGen hV hg φb hR e i₀ hW' ρ' hρ' (res.lTensor K x) =
      Submodule.inclusion h (frrR3ChartGen hV hg φb hR e i₀ hW ρ hρ x) := by
  letI : Module R Γ(F, W) := Module.compHom _ ρ
  letI : Module R Γ(F, W') := Module.compHom _ ρ'
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c s =>
    rw [LinearMap.lTensor_tmul, frrR3ChartGen_tmul, frrR3ChartGen_tmul, map_smul]
    congr 1
    apply Subtype.ext
    change (frrR3ChartAdd hV hg e i₀ hW' (res s) : X.functionField) = frrR3ChartAdd hV hg e i₀ hW s
    rw [hres]
    exact frrR3ChartAdd_res hV hg e i₀ hWW hW hW' s

end Span

end ArithCoh.Deligne.FRR
