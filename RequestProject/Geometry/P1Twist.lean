module

public import RequestProject.Geometry.P1Charts
public import RequestProject.Geometry.TwoChartCharts

/-!
# The twisting sheaves `O(n)` on `ℙ¹_R = Proj R[X₀,X₁]`

`P1Twist R n : (P1Proj R).Modules` is an actual sheaf of `𝒪`-modules on Mathlib's scheme
`Proj R[X₀,X₁]`, obtained by gluing the free rank-one sheaves `𝒪_{U₀} e₀` and `𝒪_{U₁} e₁` along the
overlap identification `e₁ = x^n e₀`, where `x = X₁/X₀` is the unit of `Γ(U₀ ⊓ U₁, 𝒪)`
corresponding to `T ∈ R[x,x⁻¹]`, and `x^n` is its `n`-th power in the unit group (for `n < 0` this
is a power of the actual inverse `x⁻¹ = X₀/X₁`).

Main results:

* (T1) `P1Twist_restrict_U₀ : (P1Twist R n).restrict (U₀ R).ι ≅ 𝒪_{U₀}`;
* (T2) `P1Twist_restrict_U₁ : (P1Twist R n).restrict (U₁ R).ι ≅ 𝒪_{U₁}`;
* (T3) `P1Twist_transition`: on `U₀ ⊓ U₁`, in chart coordinates, `(e₀-coordinate) = x^n ·
  (e₁-coordinate)`;
* (T4) `P1Twist_zero_iso : P1Twist R 0 ≅ 𝒪_{ℙ¹}`;
* `P1Twist_mulIso`: multiplication `(a,b) ↦ (x^j a, y^{k-j} b)` … (see `P1GeometricMultiplication`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- `T^n` as a unit of `R[x, x⁻¹]`. -/
def laurentUnit (n : ℤ) : (LaurentPolynomial R)ˣ :=
  ⟨T n, T (-n), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

/-- **The unit `x = X₁/X₀ ∈ Γ(U₀ ⊓ U₁, 𝒪)ˣ`** (with inverse `x⁻¹ = X₀/X₁`). -/
def xUnit : (Γ(P1Proj R, U₀ R ⊓ U₁ R))ˣ :=
  Units.map (secEquiv₀₁ R).symm.toRingHom.toMonoidHom (laurentUnit R 1)

/-- The transition function `x^n` of `O(n)` (a power in the unit group). -/
abbrev twistUnit (n : ℤ) : (Γ(P1Proj R, U₀ R ⊓ U₁ R))ˣ := xUnit R ^ n

variable {R}

lemma secEquiv₀₁_xUnit : secEquiv₀₁ R (xUnit R : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = T 1 := by
  simp [xUnit, laurentUnit]

lemma secEquiv₀₁_xUnit_inv :
    secEquiv₀₁ R (↑(xUnit R)⁻¹ : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = T (-1) := by
  simp [xUnit, laurentUnit]

/-- **In chart coordinates the transition function of `O(n)` is `x^n = T^n`.** -/
theorem secEquiv₀₁_twistUnit (n : ℤ) :
    secEquiv₀₁ R (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [twistUnit, zpow_add_one, Units.val_mul, map_mul, ← twistUnit, ih, secEquiv₀₁_xUnit,
      ← T_add]
  | pred k ih =>
    rw [twistUnit, zpow_sub_one, Units.val_mul, map_mul, ← twistUnit, ih, secEquiv₀₁_xUnit_inv,
      ← T_add, sub_eq_add_neg]

variable (R)

/-- **The twisting sheaf `O(n)` on `ℙ¹_R`**: the actual sheaf of `𝒪`-modules obtained by gluing
`𝒪_{U₀} e₀` and `𝒪_{U₁} e₁` along `e₁ = x^n e₀`. -/
def P1Twist (n : ℤ) : (P1Proj R).Modules :=
  twoChartModule (U₀ R) (U₁ R) (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R))

/-- **(T1)** `O(n)|_{U₀}` is free of rank one: `O(n)|_{U₀} ≅ 𝒪_{U₀}` (restriction along the open
immersion `U₀ ⟶ ℙ¹_R`). -/
def P1Twist_restrict_U₀ (n : ℤ) :
    (P1Twist R n).restrict (U₀ R).ι ≅ SheafOfModules.unit (U₀ R).toScheme.ringCatSheaf :=
  twoChartRestrictIsoLeft (twistUnit R n)

/-- **(T2)** `O(n)|_{U₁}` is free of rank one: `O(n)|_{U₁} ≅ 𝒪_{U₁}`. -/
def P1Twist_restrict_U₁ (n : ℤ) :
    (P1Twist R n).restrict (U₁ R).ι ≅ SheafOfModules.unit (U₁ R).toScheme.ringCatSheaf :=
  twoChartRestrictIsoRight (twistUnit R n)

/-- The `e₀`-coordinate of a section of `O(n)` over `U₀ ⊓ U₁`, in `R[x,x⁻¹]`. -/
def overlapCoord₀ (n : ℤ) : Γ(P1Twist R n, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R :=
  (twoChartSecLeft (twistUnit R n) (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R)).toAddEquiv.trans
    (secEquiv₀₁ R).toAddEquiv

/-- The `e₁`-coordinate of a section of `O(n)` over `U₀ ⊓ U₁`, in `R[x,x⁻¹]`. -/
def overlapCoord₁ (n : ℤ) : Γ(P1Twist R n, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R :=
  (twoChartSecRight (twistUnit R n) (inf_le_right : U₀ R ⊓ U₁ R ≤ U₁ R)).toAddEquiv.trans
    (secEquiv₀₁ R).toAddEquiv

/-- **(T3) The transition of `O(n)` on `U₀ ⊓ U₁` is multiplication by `x^n`**: for every section
`s` over the overlap, `(e₀-coordinate of s) = x^n · (e₁-coordinate of s)` in `R[x,x⁻¹]`. -/
theorem P1Twist_transition (n : ℤ) (s : Γ(P1Twist R n, U₀ R ⊓ U₁ R)) :
    overlapCoord₀ R n s = T n * overlapCoord₁ R n s := by
  have h := twoChartSecLeft_eq_mul_right (twistUnit R n) (le_refl (U₀ R ⊓ U₁ R)) s
  change secEquiv₀₁ R (twoChartSecLeft (twistUnit R n) inf_le_left s) =
    T n * secEquiv₀₁ R (twoChartSecRight (twistUnit R n) inf_le_right s)
  rw [h, map_mul, resO_refl, secEquiv₀₁_twistUnit]

/-- **(T4)** `O(0) ≅ 𝒪_{ℙ¹}`. -/
def P1Twist_zero_iso : P1Twist R 0 ≅ SheafOfModules.unit (P1Proj R).ringCatSheaf :=
  eqToIso (by rw [P1Twist, twistUnit, zpow_zero, Units.val_one]) ≪≫
    twoChartOneIso (P1_cover R)

end ArithCoh.P1Geom
