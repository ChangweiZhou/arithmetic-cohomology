module

public import RequestProject.BaseLinear.OKDuality
public import RequestProject.Curves.P1Tests
public import RequestProject.NumberField.P1Duality


/-!
# Round 4D (X): `ℙ¹_{𝓞_K}` regression for the general `𝓞_K`-model duality

* `p1Base R : R →+* Γ(ℙ¹_R, 𝒪)`: the structure map of `ℙ¹_R = Proj R[X₀,X₁]` (the constant
  global functions, glued from the chart constants with the sheaf property of `𝒪`).
* `baseAct_p1Base`: the general Round-4D base action (`baseAct`, multiplication by the image of
  `r` in `Γ(𝒪)`) on `O(n)` **is** the Round-3B scalar action `scalAb`; hence
  `p1HR_linearEquiv`: the Round-4D module `HR (p1Base R) O(n) j` and the Round-3B module
  `H^j(ℙ¹_R, O(n))` coincide (identity map, `R`-linear).
* `p1OKModel K n : OKGeomModel (p1Base (𝓞 K)) (O(n)) {U₀, U₁}`: the Round-3B complex
  `P_n = [𝓞_K^{(n+1)₊} --0--> 𝓞_K^{(-n-1)₊}]` with an `𝓞_K`-linear quasi-isomorphism to the actual
  `𝓞_K`-linear Čech complex.
* **(B13)** `p1_regression_h1`, `p1_regression_h2` (and `p1_regression_h0`): the Round-4B maps
  `p1NFDuality_h1/h2` (the isomorphisms of `p1_numberField_arithmetic_duality`) are *equal* to the
  general model duality `codiffDuality_h1/h2 (p1OKModel K n)` (B11) followed by the already proved
  identification `p1DualIdent1/0` of the reversed dual with `H^{2-i}(ℙ¹, O(-n-2) ⊗ d_K⁻¹)`
  (proof: `rfl`).  For an arbitrary `𝓞_K`-model see `P1RegressionModels.lean`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.P1Geom ArithCoh.P1Cech

namespace ArithCoh.Curves

variable (R : Type u) [CommRing R]

lemma scalChart_compat (r : R) :
    resO (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R) (scalChart₀ R r) =
      resO (inf_le_right : U₀ R ⊓ U₁ R ≤ U₁ R) (scalChart₁ R r) := by
  apply secEquiv₀₁_injective
  rw [secEquiv₀₁_res₀, secEquiv₀₁_res₁, scalChart₀, scalChart₁,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, Polynomial.toLaurent_C,
    LaurentPolynomial.invert_C]

/-- A global function on `ℙ¹_R` is determined by its restrictions to `U₀` and `U₁`. -/
lemma p1_global_ext {g g' : Γ(P1Proj R, ⊤)}
    (h0 : resO (le_top : U₀ R ≤ ⊤) g = resO le_top g')
    (h1 : resO (le_top : U₁ R ≤ ⊤) g = resO le_top g') : g = g' := by
  apply (twoChartOfFun_bijective (P1_cover R) ⊤).1
  refine TwoChartSec.ext' ?_ ?_
  · have := congrArg (resO (inf_le_right : (⊤ : (P1Proj R).Opens) ⊓ U₀ R ≤ U₀ R)) h0
    simpa only [resO_resO] using this
  · have := congrArg (resO (inf_le_right : (⊤ : (P1Proj R).Opens) ⊓ U₁ R ≤ U₁ R)) h1
    simpa only [resO_resO] using this

/-- The constant function `r` exists globally on `ℙ¹_R` (gluing the chart constants). -/
lemma p1_exists_const (r : R) : ∃ g : Γ(P1Proj R, ⊤),
    resO (le_top : U₀ R ≤ ⊤) g = scalChart₀ R r ∧ resO (le_top : U₁ R ≤ ⊤) g = scalChart₁ R r := by
  have hX : (⊤ : (P1Proj R).Opens) ⊓ (U₀ R ⊓ U₁ R) ≤ U₀ R ⊓ U₁ R := inf_le_right
  have hc := congrArg (resO hX) (scalChart_compat R r)
  rw [resO_resO, resO_resO] at hc
  let p : TwoChartSec (U₀ R) (U₁ R) (1 : Γ(P1Proj R, U₀ R ⊓ U₁ R)) ⊤ :=
    TwoChartSec.mk (resO inf_le_right (scalChart₀ R r)) (resO inf_le_right (scalChart₁ R r)) (by
      rw [map_one, one_mul, resO_resO, resO_resO]
      exact hc)
  obtain ⟨g, hg⟩ := (twoChartOfFun_bijective (P1_cover R) ⊤).2 p
  refine ⟨g, ?_, ?_⟩
  · apply resO_injective (inf_le_right : (⊤ : (P1Proj R).Opens) ⊓ U₀ R ≤ U₀ R) (le_inf le_top le_rfl)
    rw [resO_resO]
    exact congrArg (fun s => s.1.1) hg
  · apply resO_injective (inf_le_right : (⊤ : (P1Proj R).Opens) ⊓ U₁ R ≤ U₁ R) (le_inf le_top le_rfl)
    rw [resO_resO]
    exact congrArg (fun s => s.1.2) hg

/-- The constant global function `r` on `ℙ¹_R`. -/
def p1Const (r : R) : Γ(P1Proj R, ⊤) := (p1_exists_const R r).choose

lemma p1Const_res₀ (r : R) : resO (le_top : U₀ R ≤ ⊤) (p1Const R r) = scalChart₀ R r :=
  (p1_exists_const R r).choose_spec.1

lemma p1Const_res₁ (r : R) : resO (le_top : U₁ R ≤ ⊤) (p1Const R r) = scalChart₁ R r :=
  (p1_exists_const R r).choose_spec.2

/-- **The structure map of `ℙ¹_R`** (`R → Γ(ℙ¹_R, 𝒪)`): `r ↦` the constant global function `r`. -/
def p1Base : R →+* Γ(P1Proj R, ⊤) where
  toFun := p1Const R
  map_one' := p1_global_ext R (by simp [p1Const_res₀, scalChart₀])
    (by simp [p1Const_res₁, scalChart₁])
  map_mul' r s := p1_global_ext R (by simp [p1Const_res₀, scalChart₀])
    (by simp [p1Const_res₁, scalChart₁])
  map_zero' := p1_global_ext R (by simp [p1Const_res₀, scalChart₀])
    (by simp [p1Const_res₁, scalChart₁])
  map_add' r s := p1_global_ext R (by simp [p1Const_res₀, scalChart₀])
    (by simp [p1Const_res₁, scalChart₁])

lemma p1Base_res₀ (r : R) {W : (P1Proj R).Opens} (h : W ≤ U₀ R) :
    resO le_top (p1Base R r) = resO h (scalChart₀ R r) := by
  rw [← p1Const_res₀ R r, resO_resO]; rfl

lemma p1Base_res₁ (r : R) {W : (P1Proj R).Opens} (h : W ≤ U₁ R) :
    resO le_top (p1Base R r) = resO h (scalChart₁ R r) := by
  rw [← p1Const_res₁ R r, resO_resO]; rfl

/-- **The base action of `p1Base` on `O(n)` is the Round-3B scalar action.** -/
theorem baseAct_p1Base (n : ℤ) (r : R) : baseAct (p1Base R) (P1Twist R n) r = scalAb R n r := by
  apply Sheaf.hom_ext; ext W s
  refine (baseAct_app _ _ r W.unop s).trans ?_
  refine TwoChartSec.ext' ?_ ?_
  · show resO inf_le_left (baseSec (p1Base R) W.unop r) * s.1.1 =
      resO inf_le_right (scalChart₀ R r) * s.1.1
    rw [baseSec, resO_resO, p1Base_res₀ R r inf_le_right]
  · show resO inf_le_left (baseSec (p1Base R) W.unop r) * s.1.2 =
      resO inf_le_right (scalChart₁ R r) * s.1.2
    rw [baseSec, resO_resO, p1Base_res₁ R r inf_le_right]

/-- **The `R`-module `H^j(ℙ¹_R, O(n))` of Round 4D (base action of `p1Base`) is the Round-3B
module (scalar action `scalMul`)**: the identity map is `R`-linear. -/
def p1HR_linearEquiv (n : ℤ) (j : ℕ) :
    HR (p1Base R) (P1Twist R n) j ≃ₗ[R] (twistAb R n).H' j ⊤ where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    change H'map (baseAct (p1Base R) (P1Twist R n) r) j ⊤ x = H'map (scalAb R n r) j ⊤ x
    rw [baseAct_p1Base]
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The Round-3B complex as an `𝓞_K`-geometric model -/

section OK

open NumberField ArithCoh.NF

variable (K : Type) [Field K] [NumberField K]

/-- `P_n⁰ ≃ₗ[𝓞_K] H⁰` of the `𝓞_K`-linear actual Čech complex of `O(n)` on `{U₀, U₁}`. -/
def p1OKE0 (n : ℤ) :
    Pn0 (𝓞 K) n ≃ₗ[𝓞 K] TwoTermH0 (cechComplexR (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K))) :=
  (((LinearEquiv.ofTop (LinearMap.ker (p1GlobalCohomologyComplex (𝓞 K) n))
    (LinearMap.ker_eq_top.2 rfl)).symm.trans (p1GlobalCohomologyComplex_H0 (𝓞 K) n)).trans
    (p1HR_linearEquiv (𝓞 K) n 0).symm).trans
    (cechComplexR_H0_sheaf (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K))).symm

/-- `P_n¹ ≃ₗ[𝓞_K] H¹` of the `𝓞_K`-linear actual Čech complex of `O(n)` on `{U₀, U₁}`. -/
def p1OKE1 (n : ℤ) :
    Pn1 (𝓞 K) n ≃ₗ[𝓞 K] TwoTermH1 (cechComplexR (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K))) :=
  (((Submodule.quotEquivOfEqBot (LinearMap.range (p1GlobalCohomologyComplex (𝓞 K) n))
    (LinearMap.range_eq_bot.2 rfl)).symm.trans (p1GlobalCohomologyComplex_H1 (𝓞 K) n)).trans
    (p1HR_linearEquiv (𝓞 K) n 1).symm).trans
    (cechComplexR_H1_sheaf (p1Base (𝓞 K)) (p1Atlas (𝓞 K) n)).symm

omit [NumberField K] in
lemma p1OK_exists_quasiIso (n : ℤ) :
    ∃ f : TwoTermHom (PnD (𝓞 K) (𝓞 K) n)
      (cechComplexR (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K))), IsQuasiIso f :=
  exists_quasiIso_of_zero_differentialR _ rfl (p1OKE0 K n) (p1OKE1 K n)

/-- **The Round-3B complex `P_n = [𝓞_K^{(n+1)₊} --0--> 𝓞_K^{(-n-1)₊}]` as a geometric
`𝓞_K`-model** (`OKGeomModel`) of `O(n)` on `ℙ¹_{𝓞_K}` with its structure map `p1Base` and the
two-chart cover. -/
abbrev p1OKModel (n : ℤ) : OKGeomModel (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)) where
  P0 := Pn0 (𝓞 K) n
  P1 := Pn1 (𝓞 K) n
  d := PnD (𝓞 K) (𝓞 K) n
  toC := (p1OK_exists_quasiIso K n).choose
  quasiIso := (p1OK_exists_quasiIso K n).choose_spec

omit [NumberField K] in
theorem p1OKModel_d (n : ℤ) : (p1OKModel K n).d = p1GlobalCohomologyComplex (𝓞 K) n := rfl

variable [TopologicalSpace (𝓞 K)]

omit [NumberField K] [TopologicalSpace (𝓞 K)] in
/-- The compact cohomology of the `𝓞_K`-model `p1OKModel` is the Round-3B `H^i_ar(ℙ¹, O(n))`. -/
theorem p1OKModel_Har (n : ℤ) :
    H0cmp ((p1OKModel K n).d.restrictScalars ℤ) = H0ar (𝓞 K) n ∧
    H1cmp ((p1OKModel K n).d.restrictScalars ℤ) = H1ar (𝓞 K) n ∧
    H2cmp ((p1OKModel K n).d.restrictScalars ℤ) = H2ar (𝓞 K) n := ⟨rfl, rfl, rfl⟩

/-- **The already proved identification of the geometric dual complex, degree 1:**
`H¹(RHom_{𝓞_K}(P_n, d_K⁻¹)[1]) ≃ H¹(ℙ¹_{𝓞_K}, O(-n-2) ⊗ d_K⁻¹)` (Round 2 Serre duality
`revH1_p1_equiv`, then Round 3B/4A sheaf comparisons). -/
def p1DualIdent1 (n : ℤ) :
    RevH1 (𝓞 K) (PnD (𝓞 K) (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 1 ⊤ :=
  (((revH1_p1_equiv (𝓞 K) n).toAddEquiv.trans
    ((h1TensorEquiv (Dinv ℤ (𝓞 K)) (-n - 2)).symm.trans
      (TensorProduct.congr (P1Twist_sheafH1_linearEquiv (𝓞 K) (-n - 2)).symm
        (LinearEquiv.refl (𝓞 K) (Dinv ℤ (𝓞 K))))).toAddEquiv)).trans
    (sheafH_Dinv_geometric (𝓞 K) 1 (-n - 2)).symm

/-- The identification of the geometric dual complex, degree 2 (`H⁰` of the reversed dual). -/
def p1DualIdent0 (n : ℤ) :
    RevH0 (𝓞 K) (PnD (𝓞 K) (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 0 ⊤ :=
  (((revH0_p1_equiv (𝓞 K) n).toAddEquiv.trans
    ((h0TensorEquiv (Dinv ℤ (𝓞 K)) (-n - 2)).symm.trans
      (TensorProduct.congr (P1Twist_sheafH0_linearEquiv (𝓞 K) (-n - 2)).symm
        (LinearEquiv.refl (𝓞 K) (Dinv ℤ (𝓞 K))))).toAddEquiv)).trans
    (sheafH_Dinv_geometric (𝓞 K) 0 (-n - 2)).symm

/-- **(B13), degree 1.**  The general `𝓞_K`-model duality (B11) for the `ℙ¹` model, followed by the
identification of the geometric dual complex, *is* the Round-4B map `p1NFDuality_h1`:
`p1NFDuality_h1 K n χ = p1DualIdent1 K n (codiffDuality_h1 (p1OKModel K n) χ)`. -/
theorem p1_regression_h1 (n : ℤ) (χ : ContChar (H1ar (𝓞 K) n)) :
    p1NFDuality_h1 K n χ = p1DualIdent1 K n (FiniteProjectiveModel.codiffDuality_h1 (p1OKModel K n) χ) :=
  rfl

omit [TopologicalSpace (𝓞 K)] in
/-- **(B13), degree 2.** -/
theorem p1_regression_h2 (n : ℤ) (χ : ContChar (H2ar (𝓞 K) n)) :
    p1NFDuality_h2 K n χ = p1DualIdent0 K n (FiniteProjectiveModel.codiffDuality_h2 (p1OKModel K n) χ) :=
  rfl

/-- **(B13), degree 0.** Both sides land in `H²(ℙ¹, O(-n-2) ⊗ d_K⁻¹) = 0` / `RevH2 = 0`. -/
theorem p1_regression_h0 (n : ℤ) (χ χ' : ContChar (H0ar (𝓞 K) n)) :
    p1NFDuality_h0 K n χ = p1NFDuality_h0 K n χ' ∧
      FiniteProjectiveModel.codiffDuality_h0 (p1OKModel K n) χ =
        FiniteProjectiveModel.codiffDuality_h0 (p1OKModel K n) χ' := by
  haveI := P1TwistDinv_sheafH2_eq_zero (𝓞 K) (-n - 2)
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end OK

end ArithCoh.Curves
