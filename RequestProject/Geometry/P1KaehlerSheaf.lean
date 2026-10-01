module

public import RequestProject.Geometry.P1TwistSections
public import RequestProject.Geometry.P1Dualizing

/-!
# The glued Kähler differential sheaf on `ℙ¹_R` and `Ω ≅ O(-2)` (T9)

On the chart `U₀ = Spec R[x]` the module of Kähler differentials `Ω¹_{R[x]/R}` is free on `dx`
(`KaehlerDifferential.polynomialEquiv`), on `U₁ = Spec R[y]` it is free on `dy`, and on the
overlap `Ω¹_{R[x,x⁻¹]/R}` is free on `dx` (`P1Dualizing.frame1`).  The overlap relation between
the two frames is read off from the **actual Kähler module**:

  `kaehlerCoeff R := frame1 (dy) ∈ R[x,x⁻¹]`, i.e. `dy = kaehlerCoeff · dx`,

and Round 2 proved `dy = -x⁻² dx` (`P1Dualizing.dy_eq`), so `kaehlerCoeff R = -x⁻²`.

`P1KaehlerSheaf R : (P1Proj R).Modules` is the actual sheaf obtained by gluing `𝒪_{U₀} dx` and
`𝒪_{U₁} dy` along `dy = kaehlerCoeff · dx`.  We prove

* its sections over `U₀`, `U₁`, `U₀ ⊓ U₁` are identified with the Kähler modules
  `Ω¹_{R[x]/R}`, `Ω¹_{R[y]/R}`, `Ω¹_{R[x,x⁻¹]/R}` (`kSec₀`, `kSec₁`, `kSec₀₁`), such that the
  restriction maps of the sheaf become the Kähler functoriality maps `res0Ω` (induced by
  `R[x] → R[x,x⁻¹]`) and `resInfΩ` (induced by `y ↦ x⁻¹`) (`kSec₀₁_res₀`, `kSec₀₁_res₁`);
* **(T9)** `P1Kaehler_iso_twist : P1KaehlerSheaf R ≅ P1Twist R (-2)`, given by the frames
  `dx ↦ e₀`, `dy ↦ -e₁`: the unit `-1` on `U₁` is the recorded frame difference, and the proof
  uses the overlap relation `dy = -x⁻² dx`.

We do **not** claim that `P1KaehlerSheaf R` is the relative dualizing sheaf, nor that it satisfies
the universal property of `Ω¹_{ℙ¹/R}` among sheaves with derivations (see the report).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Geom LaurentPolynomial Polynomial
  KaehlerDifferential ArithCoh.P1Cech ArithCoh.P1Omega

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- The overlap coefficient `κ` with `dy = κ · dx` in `Ω¹_{R[x,x⁻¹]/R}` (read off from the
actual Kähler module via the frame `dx`). -/
def kaehlerCoeff : LaurentPolynomial R := frame1 R (dy R)

/-- `κ = -x⁻²`: this is the Round-2 relation `dy = -x⁻² dx`. -/
theorem kaehlerCoeff_eq : kaehlerCoeff R = -T (-2) := frame1_dy

/-- `dy = κ · dx` in the actual Kähler module. -/
theorem dy_eq_kaehlerCoeff_smul : dy R = kaehlerCoeff R • dx R := by
  rw [kaehlerCoeff_eq, dy_eq]

/-- `κ` as a unit of `R[x,x⁻¹]`. -/
def kaehlerCoeffUnit : (LaurentPolynomial R)ˣ where
  val := kaehlerCoeff R
  inv := -T 2
  val_inv := by rw [kaehlerCoeff_eq, neg_mul_neg, ← T_add]; norm_num
  inv_val := by rw [kaehlerCoeff_eq, neg_mul_neg, ← T_add]; norm_num

/-- The transition unit `κ ∈ Γ(U₀ ⊓ U₁, 𝒪)ˣ` of the Kähler sheaf. -/
def kaehlerUnit : (Γ(P1Proj R, U₀ R ⊓ U₁ R))ˣ :=
  Units.map (secEquiv₀₁ R).symm.toRingHom.toMonoidHom (kaehlerCoeffUnit R)

lemma secEquiv₀₁_kaehlerUnit :
    secEquiv₀₁ R (kaehlerUnit R : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = kaehlerCoeff R := by
  simp [kaehlerUnit, kaehlerCoeffUnit]

/-- **The glued Kähler differential sheaf** on `ℙ¹_R = Proj R[X₀,X₁]`: `𝒪_{U₀} dx` and
`𝒪_{U₁} dy` glued along `dy = κ dx` (`κ` read off from `Ω¹_{R[x,x⁻¹]/R}`). -/
def P1KaehlerSheaf : (P1Proj R).Modules := P1Glued (kaehlerUnit R)

/-! ### Sections are the Kähler modules of the charts -/

/-- `Γ(U₀, Ω) ≃+ Ω¹_{R[x]/R}` (frame `dx`). -/
def kSec₀ : Γ(P1KaehlerSheaf R, U₀ R) ≃+ Ω[R[X]⁄R] :=
  (glSec₀ (kaehlerUnit R)).trans (polynomialEquiv R).symm.toAddEquiv

/-- `Γ(U₁, Ω) ≃+ Ω¹_{R[y]/R}` (frame `dy`). -/
def kSec₁ : Γ(P1KaehlerSheaf R, U₁ R) ≃+ Ω[R[X]⁄R] :=
  (glSec₁ (kaehlerUnit R)).trans (polynomialEquiv R).symm.toAddEquiv

/-- `Γ(U₀ ⊓ U₁, Ω) ≃+ Ω¹_{R[x,x⁻¹]/R}` (frame `dx`). -/
def kSec₀₁ : Γ(P1KaehlerSheaf R, U₀ R ⊓ U₁ R) ≃+ Ω[R[T;T⁻¹]⁄R] :=
  (glSec₀₁ (kaehlerUnit R)).trans (frame1 R).symm.toAddEquiv

variable {R}

lemma frame1_res0Ω (p : R[X]) :
    frame1 R (res0Ω R ((polynomialEquiv R).symm p)) = toLaurent p := by
  rw [polynomialEquiv_symm, res0Ω, LinearMap.restrictScalars_apply, map_smul, map_D,
    ← algebraMap_smul R[T;T⁻¹] p]
  have : D R R[T;T⁻¹] (algebraMap R[X] R[T;T⁻¹] X) = dx R := by
    simp [dx, Polynomial.toLaurent_X]
  rw [this, frame1_smul_dx]
  rfl

/-- **Restriction of forms `U₀ → U₀ ⊓ U₁` is the Kähler map `res0Ω`.** -/
theorem kSec₀₁_res₀ (s : Γ(P1KaehlerSheaf R, U₀ R)) :
    kSec₀₁ R (glRes₀ (kaehlerUnit R) s) = res0Ω R (kSec₀ R s) := by
  apply (frame1 R).injective
  change frame1 R ((frame1 R).symm (glSec₀₁ (kaehlerUnit R) (glRes₀ (kaehlerUnit R) s))) =
    frame1 R (res0Ω R ((polynomialEquiv R).symm (glSec₀ (kaehlerUnit R) s)))
  rw [LinearEquiv.apply_symm_apply, frame1_res0Ω, glSec₀₁_res₀]

/-- **Restriction of forms `U₁ → U₀ ⊓ U₁` is the Kähler map `resInfΩ`** (pull-back along
`y ↦ x⁻¹`, `g(y) dy ↦ g(x⁻¹) d(x⁻¹)`). -/
theorem kSec₀₁_res₁ (s : Γ(P1KaehlerSheaf R, U₁ R)) :
    kSec₀₁ R (glRes₁ (kaehlerUnit R) s) = resInfΩ R (kSec₁ R s) := by
  apply (frame1 R).injective
  change frame1 R ((frame1 R).symm (glSec₀₁ (kaehlerUnit R) (glRes₁ (kaehlerUnit R) s))) =
    frame1 R (resInfΩ R ((polynomialEquiv R).symm (glSec₁ (kaehlerUnit R) s)))
  rw [LinearEquiv.apply_symm_apply, glSec₀₁_res₁, secEquiv₀₁_kaehlerUnit, resInfΩ_apply,
    LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, ← kaehlerCoeff, mul_comm]

/-! ### (T9) `Ω ≅ O(-2)` -/

variable (R)

/-- The overlap identity behind T9: `1 · κ = x⁻² · (-1)`, i.e. `dy = -x⁻² dx`. -/
lemma kaehler_twist_compat :
    resO inf_le_left ((1 : (Γ(P1Proj R, U₀ R))ˣ) : Γ(P1Proj R, U₀ R)) *
        (kaehlerUnit R : Γ(P1Proj R, U₀ R ⊓ U₁ R)) =
      (twistUnit R (-2) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) *
        resO inf_le_right ((-1 : (Γ(P1Proj R, U₁ R))ˣ) : Γ(P1Proj R, U₁ R)) := by
  apply (secEquiv₀₁ R).injective
  simp only [Units.val_one, map_one, one_mul, Units.val_neg, map_neg, mul_neg, mul_one,
    secEquiv₀₁_kaehlerUnit, secEquiv₀₁_twistUnit, kaehlerCoeff_eq]

/-- **(T9) The glued Kähler sheaf is `O(-2)`**: `P1KaehlerSheaf R ≅ P1Twist R (-2)`, via the frame
change `dx ↦ e₀` on `U₀` and `dy ↦ -e₁` on `U₁` (the unit `-1` is the recorded frame
difference).  The proof uses the overlap relation `dy = -x⁻² dx` of the actual Kähler module. -/
def P1Kaehler_iso_twist : P1KaehlerSheaf R ≅ P1Twist R (-2) :=
  twoChartIsoOfUnits 1 (-1) (kaehler_twist_compat R)

/-- The chart form of the T9 isomorphism on `U₀`: the `dx`-coordinate is the `e₀`-coordinate. -/
theorem P1Kaehler_iso_twist_U₀ (s : Γ(P1KaehlerSheaf R, U₀ R)) :
    twistSec₀ R (-2) ((P1Kaehler_iso_twist R).hom.app (U₀ R) s) = glSec₀ (kaehlerUnit R) s := by
  change secEquiv₀ R (resO _ (resO _ (1 : Γ(P1Proj R, U₀ R)) * s.1.1)) = secEquiv₀ R (resO _ s.1.1)
  rw [map_one, one_mul]

/-- The chart form of the T9 isomorphism on `U₁`: the `e₁`-coordinate is minus the
`dy`-coordinate. -/
theorem P1Kaehler_iso_twist_U₁ (s : Γ(P1KaehlerSheaf R, U₁ R)) :
    twistSec₁ R (-2) ((P1Kaehler_iso_twist R).hom.app (U₁ R) s) = -glSec₁ (kaehlerUnit R) s := by
  change secEquiv₁ R (resO _ (resO _ (-1 : Γ(P1Proj R, U₁ R)) * s.1.2)) =
    -secEquiv₁ R (resO _ s.1.2)
  rw [map_neg, map_one, neg_one_mul, map_neg, map_neg]

end ArithCoh.P1Geom
