module

public import RequestProject.Geometry.P1GeometricMultiplication
public import RequestProject.Geometry.P1KaehlerSheaf
public import RequestProject.Geometry.P1Cohomology
public import RequestProject.Geometry.P1TwistTensor

/-!
# Regression tests for the Round-3A `ℙ¹` geometry

All statements below are checked by Lean (this file is part of the build).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.P1Geom.Tests

universe u

variable (R : Type u) [CommRing R]

/-! ### The two standard `awayι` charts of `Proj` -/

example : (Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos).opensRange = U₀ R :=
  Proj.opensRange_awayι _ _ _ _

example : (Proj.awayι (P1Grading R) (Xc 1) (Xc_mem 1) one_pos).opensRange = U₁ R :=
  Proj.opensRange_awayι _ _ _ _

example : U₀ R ⊔ U₁ R = ⊤ := P1_cover R

/-- The chart coordinate `x = X₁/X₀` goes to `x`, and `y = X₀/X₁` goes to `y`. -/
example : chartEquiv 0 1 zero_ne_one_fin2 (chartVar (R := R) 0 1) = Polynomial.X :=
  chartEquiv_chartVar _

example : chartEquiv 1 0 one_ne_zero_fin2 (chartVar (R := R) 1 0) = Polynomial.X :=
  chartEquiv_chartVar _

/-- The transition `y ↦ x⁻¹` on the overlap, at the level of sections of `𝒪`. -/
example : secEquiv₀₁ R (resO inf_le_right ((secEquiv₁ R).symm Polynomial.X)) = T (-1) := by
  rw [secEquiv₀₁_res₁, RingEquiv.apply_symm_apply, Polynomial.toLaurent_X, invert_T]

/-! ### 1–3. Transition functions of `O(0)`, `O(1)`, `O(-1)` -/

example : secEquiv₀₁ R (twistUnit R 0 : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = 1 := by
  rw [secEquiv₀₁_twistUnit, T_zero]

example : secEquiv₀₁ R (twistUnit R 1 : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = T 1 :=
  secEquiv₀₁_twistUnit 1

example : secEquiv₀₁ R (twistUnit R (-1) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = T (-1) :=
  secEquiv₀₁_twistUnit (-1)

/-- T3 for `O(1)`: on the overlap, `e₀`-coordinate `= x · e₁`-coordinate. -/
example (s : Γ(P1Twist R 1, U₀ R ⊓ U₁ R)) : overlapCoord₀ R 1 s = T 1 * overlapCoord₁ R 1 s :=
  P1Twist_transition R 1 s

/-! ### 4–5. Tensor and dual at the level of transition cocycles; `O(0) ≅ 𝒪` -/

/-- `O(1) ⊗ O(-1)`: the product of the transition functions is the transition of `O(0)`. -/
example : twistUnit R 1 * twistUnit R (-1) = twistUnit R 0 := by
  rw [twistUnit, twistUnit, twistUnit, ← zpow_add]; norm_num

/-- `O(2)∨`: the inverse transition function is the transition function of `O(-2)`. -/
example : (twistUnit R 2)⁻¹ = twistUnit R (-2) := by
  rw [twistUnit, twistUnit, zpow_neg]

example : P1Twist R 0 ≅ SheafOfModules.unit (P1Proj R).ringCatSheaf := P1Twist_zero_iso R

/-- `O(1) × O(-1) → O(0)`: the actual section pairing is the product of chart coordinates. -/
example (s : Γ(P1Twist R 1, U₀ R)) (t : Γ(P1Twist R (-1), U₀ R)) :
    twistSec₀ R 0 (twistDualPairing R 1 (U₀ R) s t) = twistSec₀ R 1 s * twistSec₀ R (-1) t :=
  twistDualPairing_sec₀ R 1 s t

/-- `O(2) × O(-2) → O(0)` on the chart `U₁`. -/
example (s : Γ(P1Twist R 2, U₁ R)) (t : Γ(P1Twist R (-2), U₁ R)) :
    twistSec₁ R 0 (twistDualPairing R 2 (U₁ R) s t) = twistSec₁ R 2 s * twistSec₁ R (-2) t :=
  twistDualPairing_sec₁ R 2 s t

/-! ### 6. The standard sections `X₀, X₁ ∈ Γ(ℙ¹, O(1))` -/

/-- Build a global section of `O(n)` from chart data `f ∈ R[x]`, `g ∈ R[y]` with
`f(x) = x^n g(x⁻¹)`. -/
def globalSecMk (n : ℤ) (f g : Polynomial R)
    (h : Polynomial.toLaurent f = T n * invert (Polynomial.toLaurent g)) :
    Γ(P1Twist R n, ⊤) :=
  ⟨(resO (inf_le_right : ⊤ ⊓ U₀ R ≤ U₀ R) ((secEquiv₀ R).symm f),
    resO (inf_le_right : ⊤ ⊓ U₁ R ≤ U₁ R) ((secEquiv₁ R).symm g)), by
    show resO _ (resO _ _) = resO _ _ * resO _ (resO _ _)
    have key : resO (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R) ((secEquiv₀ R).symm f) =
        (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) *
          resO (inf_le_right : U₀ R ⊓ U₁ R ≤ U₁ R) ((secEquiv₁ R).symm g) := by
      apply (secEquiv₀₁ R).injective
      rw [map_mul, secEquiv₀₁_res₀, secEquiv₀₁_res₁, secEquiv₀₁_twistUnit,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, h]
    have := congrArg (resO (inf_le_right : ⊤ ⊓ (U₀ R ⊓ U₁ R) ≤ U₀ R ⊓ U₁ R)) key
    simp only [map_mul, resO_resO] at this ⊢
    exact this⟩

lemma globalSecMk_U₀ (n : ℤ) (f g : Polynomial R) (h) :
    twistSec₀ R n ((P1Twist R n).presheaf.map (homOfLE le_top).op (globalSecMk R n f g h)) = f := by
  change secEquiv₀ R (resO _ (resO _ (resO _ ((secEquiv₀ R).symm f)))) = f
  rw [resO_resO, resO_resO, resO_refl, RingEquiv.apply_symm_apply]

lemma globalSecMk_U₁ (n : ℤ) (f g : Polynomial R) (h) :
    twistSec₁ R n ((P1Twist R n).presheaf.map (homOfLE le_top).op (globalSecMk R n f g h)) = g := by
  change secEquiv₁ R (resO _ (resO _ (resO _ ((secEquiv₁ R).symm g)))) = g
  rw [resO_resO, resO_resO, resO_refl, RingEquiv.apply_symm_apply]

/-- `X₀ ∈ Γ(ℙ¹, O(1))`: chart expressions `1` on `U₀` (frame `e₀ = X₀`) and `y` on `U₁`
(frame `e₁ = X₁`), since `X₀ = (X₀/X₁) X₁`. -/
def sectionX₀ : Γ(P1Twist R 1, ⊤) :=
  globalSecMk R 1 1 Polynomial.X (by
    rw [map_one, Polynomial.toLaurent_X, invert_T, ← T_add]; norm_num)

/-- `X₁ ∈ Γ(ℙ¹, O(1))`: chart expressions `x` on `U₀` and `1` on `U₁`. -/
def sectionX₁ : Γ(P1Twist R 1, ⊤) :=
  globalSecMk R 1 Polynomial.X 1 (by
    rw [map_one, map_one, mul_one, Polynomial.toLaurent_X])

example : twistSec₀ R 1 ((P1Twist R 1).presheaf.map (homOfLE le_top).op (sectionX₀ R)) = 1 :=
  globalSecMk_U₀ R 1 _ _ _

example : twistSec₁ R 1 ((P1Twist R 1).presheaf.map (homOfLE le_top).op (sectionX₀ R)) =
    Polynomial.X :=
  globalSecMk_U₁ R 1 _ _ _

example : twistSec₀ R 1 ((P1Twist R 1).presheaf.map (homOfLE le_top).op (sectionX₁ R)) =
    Polynomial.X :=
  globalSecMk_U₀ R 1 _ _ _

example : twistSec₁ R 1 ((P1Twist R 1).presheaf.map (homOfLE le_top).op (sectionX₁ R)) = 1 :=
  globalSecMk_U₁ R 1 _ _ _

/-! ### 7–8. The differential `dy = -x⁻² dx` and the `Ω`/`O(-2)` cocycles -/

example : P1Omega.dy R = -(T (-2) : LaurentPolynomial R) • P1Omega.dx R := P1Omega.dy_eq R

example : kaehlerCoeff R = -T (-2) := kaehlerCoeff_eq R

/-- The Kähler gluing cocycle is the `O(-2)` cocycle up to the frame unit `-1`. -/
example : secEquiv₀₁ R (kaehlerUnit R : Γ(P1Proj R, U₀ R ⊓ U₁ R)) =
    -secEquiv₀₁ R (twistUnit R (-2) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) := by
  rw [secEquiv₀₁_kaehlerUnit, secEquiv₀₁_twistUnit, kaehlerCoeff_eq]

example : P1KaehlerSheaf R ≅ P1Twist R (-2) := P1Kaehler_iso_twist R

/-! ### 9. T10 for `n = 0, 1, -1, -2` and the resulting cohomology -/

example : actualStandardCech R 0 ≅ round2Cech R 0 := actualStandardCechIso R 0
example : actualStandardCech R 1 ≅ round2Cech R 1 := actualStandardCechIso R 1
example : actualStandardCech R (-1) ≅ round2Cech R (-1) := actualStandardCechIso R (-1)
example : actualStandardCech R (-2) ≅ round2Cech R (-2) := actualStandardCechIso R (-2)

/-- Čech `H⁰` of the actual sheaf `O(1)` is free of rank `2` (basis `X₀, X₁`). -/
example : actualH0 R 1 ≃+ (Fin 2 → R) :=
  (actualH0Equiv R 1).trans (P1Cech.h0Equiv R R 1).toAddEquiv

/-- Čech `H¹` of the actual sheaf `O(-2)` is free of rank `1`. -/
example : actualH1 R (-2) ≃+ (Fin 1 → R) :=
  (actualH1Equiv R (-2)).trans (P1Cech.h1Equiv R R (-2)).toAddEquiv

/-- Čech `H⁰` and `H¹` of the actual sheaf `O(-1)` vanish. -/
example : Subsingleton (actualH1 R (-1)) :=
  (actualH1Equiv R (-1)).toEquiv.subsingleton_congr.2 (P1Cech.H1_subsingleton R R (le_refl (-1 : ℤ)))

/-! ### 10. Multiplication by `X₁` (`k = j = 1`) is Round-2's multiplication by `x` -/

example (n : ℤ) (c : actualC1 R n) :
    cechEquiv₁ R (n + 1) ((geomMul R n (le_refl 1)).app (U₀ R ⊓ U₁ R) c) =
      P1Cech.mulC1 R R 1 (cechEquiv₁ R n c) := by
  exact_mod_cast geomMul_C1 R n (le_refl 1) c

end ArithCoh.P1Geom.Tests
