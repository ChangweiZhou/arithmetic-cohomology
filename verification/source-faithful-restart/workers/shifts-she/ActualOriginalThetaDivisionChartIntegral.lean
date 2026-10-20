import ActualOriginalThetaDivisionChartXFormula

/-! Step 4 (integrality half) of NORMALIZATION_CHART_CONSTRUCTION.txt.

Both literal coordinates of the division point `Qpt E n` are integral over the ORIGINAL
`x`-line ring `A₀ = k[xG]`:

* `x(Q)` is a root of `Φ_N(X) - xG · ΨSq_N(X)`, which is monic over `k[xG]` because `Φ_N` is
  monic of degree `N²` and `deg ΨSq_N ≤ N² - 1` (original Weierstrass coefficients);
* `y(Q)` is a root of the original Weierstrass equation, monic in `Y` with coefficients in
  `k[x(Q)]`.

Hence the affine coordinate ring of the original curve maps into the actual normalization
`coordRing k (xG E) (QFieldX E n)` (the integral closure of `k[xG]` in `QFieldX E n`), with
`x ↦ x(Q)`, `y ↦ y(Q)`; composed with the inclusion this is the literal coordinate map
`coordinateMap`.  Normality (surjectivity onto the normalization after the appropriate
localization) is NOT proved here, so no normalization chart is claimed. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartIntegral
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine AffOrbicurve
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartXFormula
open IntermediateField.algebraAdjoinAdjoin
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- `xG` as an element of the original `x`-line ring `k[xG]`. -/
def xA : A₀ k (xG E) := ⟨xG E, Algebra.subset_adjoin rfl⟩

/-- The monic polynomial over `k[xG]` killed by `x(Q)`. -/
def xPoly : (A₀ k (xG E))[X] :=
  (E.Φ (effLevel n : ℤ)).map (algebraMap k (A₀ k (xG E))) -
    C (xA E) * (E.ΨSq (effLevel n : ℤ)).map (algebraMap k (A₀ k (xG E)))

omit [CharZero k] [E.IsElliptic] in
theorem xPoly_monic : (xPoly E n).Monic := by
  have hinj := (algebraMap k (A₀ k (xG E))).injective
  have hΦ : ((E.Φ (effLevel n : ℤ)).map (algebraMap k (A₀ k (xG E)))).Monic :=
    Polynomial.Monic.map _ (E.leadingCoeff_Φ _)
  refine hΦ.sub_of_left (degree_lt_degree ?_)
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, E.natDegree_Φ]
  have h1 := E.natDegree_ΨSq_le (effLevel n : ℤ)
  have h2 : 1 ≤ (effLevel n : ℤ).natAbs ^ 2 := by
    have := Genuine.effLevel_pos n
    rw [Int.natAbs_natCast]
    exact Nat.one_le_pow _ _ (by omega)
  omega

omit [CharZero k] [E.IsElliptic] in
theorem algebraMap_A₀_comp :
    (algebraMap (A₀ k (xG E)) (Ω E)).comp (algebraMap k (A₀ k (xG E))) = algebraMap k (Ω E) :=
  RingHom.ext fun _ => rfl

theorem xPoly_eval :
    eval₂ (algebraMap (A₀ k (xG E)) (Ω E)) (ptX (Qpt E n)) (xPoly E n) = 0 := by
  rw [xPoly, eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, algebraMap_A₀_comp,
    ← aeval_def, ← aeval_def, show algebraMap (A₀ k (xG E)) (Ω E) (xA E) = xG E from rfl,
    xG_eq_Φ_div_ΨSq E n, div_mul_cancel₀ _ (ΨSq_eval_divisionX_ne_zero E n), sub_self]

/-- **`x(Q)` is integral over the original `x`-line ring `k[xG]`.** -/
theorem ptX_integral : IsIntegral (A₀ k (xG E)) (ptX (Qpt E n)) :=
  ⟨xPoly E n, xPoly_monic E n, xPoly_eval E n⟩

/-- **`y(Q)` is integral over the original `x`-line ring `k[xG]`.** -/
theorem ptY_integral : IsIntegral (A₀ k (xG E)) (ptY (Qpt E n)) := by
  let R := integralClosure (A₀ k (xG E)) (Ω E)
  have hx : ptX (Qpt E n) ∈ R := ptX_integral E n
  have hk : ∀ a : k, algebraMap k (Ω E) a ∈ R := fun a =>
    R.algebraMap_mem (algebraMap k (A₀ k (xG E)) a)
  obtain ⟨h, _⟩ := divisionPoint_some E n
  have he := h.1
  rw [Affine.equation_iff] at he
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
  let b : R := ⟨algebraMap k (Ω E) E.a₁ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₃,
    R.add_mem (R.mul_mem (hk _) hx) (hk _)⟩
  let c : R := ⟨ptX (Qpt E n) ^ 3 + algebraMap k (Ω E) E.a₂ * ptX (Qpt E n) ^ 2 +
      algebraMap k (Ω E) E.a₄ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₆,
    R.add_mem (R.add_mem (R.add_mem (R.pow_mem hx 3) (R.mul_mem (hk _) (R.pow_mem hx 2)))
      (R.mul_mem (hk _) hx)) (hk _)⟩
  have hyInt : IsIntegral R (ptY (Qpt E n)) := by
    refine ⟨X ^ 2 + (C b * X - C c), monic_X_pow_add ?_, ?_⟩
    · refine (degree_sub_le _ _).trans_lt ?_
      exact max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num))
        (degree_C_le.trans_lt (by norm_num))
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
      change ptY (Qpt E n) ^ 2 +
        ((algebraMap k (Ω E) E.a₁ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₃) *
          ptY (Qpt E n) - (ptX (Qpt E n) ^ 3 +
          algebraMap k (Ω E) E.a₂ * ptX (Qpt E n) ^ 2 +
          algebraMap k (Ω E) E.a₄ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₆)) = 0
      have he' : ptY (Qpt E n) ^ 2 + algebraMap k (Ω E) E.a₁ * ptX (Qpt E n) * ptY (Qpt E n) +
          algebraMap k (Ω E) E.a₃ * ptY (Qpt E n) = ptX (Qpt E n) ^ 3 +
          algebraMap k (Ω E) E.a₂ * ptX (Qpt E n) ^ 2 + algebraMap k (Ω E) E.a₄ * ptX (Qpt E n) +
          algebraMap k (Ω E) E.a₆ := he
      linear_combination he'
  haveI : IsScalarTower (A₀ k (xG E)) R (Ω E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (R := A₀ k (xG E)) (A := R) _ hyInt

/-- The inclusion of the marked division field into `Ω`, as a `k[xG]`-algebra map. -/
def valA : QFieldX E n →ₐ[A₀ k (xG E)] Ω E :=
  { (QFieldX E n).val.toRingHom with commutes' := fun _ => rfl }

theorem divisionX_integral : IsIntegral (A₀ k (xG E)) (divisionX E n) :=
  (isIntegral_algHom_iff (valA E n) Subtype.val_injective).mp (ptX_integral E n)

theorem divisionY_integral : IsIntegral (A₀ k (xG E)) (divisionY E n) :=
  (isIntegral_algHom_iff (valA E n) Subtype.val_injective).mp (ptY_integral E n)

/-- The actual normalization of the original `x`-line in the marked division field, viewed as a
`k`-subalgebra of `QFieldX E n`. -/
abbrev normRing : Subalgebra k (QFieldX E n) :=
  (coordRing k (xG E) (QFieldX E n)).restrictScalars k

theorem divisionX_mem : divisionX E n ∈ normRing E n := divisionX_integral E n

theorem divisionY_mem : divisionY E n ∈ normRing E n := divisionY_integral E n

theorem aeval_divisionX_mem (p : k[X]) : aeval (divisionX E n) p ∈ normRing E n := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (normRing E n).algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact (normRing E n).add_mem hp hq
  | monomial m a _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact (normRing E n).mul_mem ((normRing E n).algebraMap_mem a)
        ((normRing E n).pow_mem (divisionX_mem E n) _)

/-- **Every element of the original affine coordinate ring lands in the actual normalization**
of the original `x`-line in `QFieldX E n` under the literal coordinate map. -/
theorem coordinateMap_mem (f : E.toAffine.CoordinateRing) :
    coordinateMap E n f ∈ normRing E n := by
  induction f using AdjoinRoot.induction_on with
  | ih p =>
    rw [coordinateMap, AdjoinRoot.liftAlgHom_mk]
    induction p using Polynomial.induction_on with
    | C a => rw [eval₂_C]; exact aeval_divisionX_mem E n a
    | add p q hp hq => rw [eval₂_add]; exact (normRing E n).add_mem hp hq
    | monomial m a _ =>
        rw [eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
        exact (normRing E n).mul_mem (aeval_divisionX_mem E n a)
          ((normRing E n).pow_mem (divisionY_mem E n) _)

/-- **The original coordinate ring maps into the actual normalization**:
`k[E_aff] → coordRing k xG (QFieldX E n)`, `x ↦ x(Q)`, `y ↦ y(Q)`. -/
def chartPreMap : E.toAffine.CoordinateRing →ₐ[k] normRing E n :=
  (coordinateMap E n).codRestrict (normRing E n) (coordinateMap_mem E n)

theorem chartPreMap_val (f : E.toAffine.CoordinateRing) :
    (chartPreMap E n f : QFieldX E n) = coordinateMap E n f := rfl

theorem chartPreMap_x :
    (chartPreMap E n (Affine.CoordinateRing.mk E.toAffine (C X)) : QFieldX E n) =
      divisionX E n :=
  coordinateMap_x E n

theorem chartPreMap_y :
    (chartPreMap E n (Affine.CoordinateRing.mk E.toAffine X) : QFieldX E n) = divisionY E n :=
  coordinateMap_y E n

theorem chartPreMap_injective : Function.Injective (chartPreMap E n) := fun _ _ h =>
  coordinateMap_injective E n (congrArg Subtype.val h)

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartIntegral
