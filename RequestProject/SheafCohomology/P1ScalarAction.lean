module

public import RequestProject.SheafCohomology.P1SheafCohomologyH2
public import RequestProject.Geometry.P1GeometricMultiplication

/-!
# The `R`-module structure on the sheaf cohomology of `O(n)`

Mathlib's `Sheaf.H'` is a group of `Ext` classes of abelian sheaves and carries no `R`-module
structure. For the twisting sheaf `O(n)` on `ℙ¹_R` we construct one geometrically: for `r ∈ R`,
multiplication by the constant function `r` is an actual endomorphism `scalMul R n r` of the sheaf
of modules `P1Twist R n` (built with `twoChartHom` from the chart functions `r ∈ Γ(U₀, 𝒪)` and
`r ∈ Γ(U₁, 𝒪)`), and `r` acts on `H^q(W, O(n))` through the functoriality of `Ext` in the sheaf
(`H'map`). The module axioms follow from
`scalMul (r s) = scalMul s ≫ scalMul r`, `scalMul 1 = 𝟙`, `scalMul (r + s) = scalMul r + scalMul s`
and `scalMul 0 = 0`.

In chart coordinates `scalMul R n r` is multiplication by the constant polynomial `r`
(`scalMul_C0`, `scalMul_C1`).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- The constant function `r ∈ Γ(U₀, 𝒪)`. -/
def scalChart₀ (r : R) : Γ(P1Proj R, U₀ R) := (secEquiv₀ R).symm (Polynomial.C r)

/-- The constant function `r ∈ Γ(U₁, 𝒪)`. -/
def scalChart₁ (r : R) : Γ(P1Proj R, U₁ R) := (secEquiv₁ R).symm (Polynomial.C r)

variable {R}

lemma scal_compat (n : ℤ) (r : R) :
    resO inf_le_left (scalChart₀ R r) * (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) =
      (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) * resO inf_le_right (scalChart₁ R r) := by
  apply secEquiv₀₁_injective
  rw [map_mul, map_mul, secEquiv₀₁_res₀, secEquiv₀₁_res₁, scalChart₀, scalChart₁,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, Polynomial.toLaurent_C,
    LaurentPolynomial.invert_C, mul_comm]

variable (R)

/-- **Multiplication by a scalar `r ∈ R`**, an actual endomorphism of the sheaf of modules
`O(n)` on `Proj R[X₀,X₁]`. -/
def scalMul (n : ℤ) (r : R) : P1Twist R n ⟶ P1Twist R n :=
  twoChartHom (scalChart₀ R r) (scalChart₁ R r) (scal_compat n r)

/-- The underlying endomorphism of abelian sheaves. -/
abbrev scalAb (n : ℤ) (r : R) : twistAb R n ⟶ twistAb R n :=
  (SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map (scalMul R n r)

variable {R}

lemma scalMul_app_fst (n : ℤ) (r : R) (W : (P1Proj R).Opens) (s : Γ(P1Twist R n, W)) :
    ((scalMul R n r).app W s).1.1 = resO inf_le_right (scalChart₀ R r) * s.1.1 := rfl

lemma scalMul_app_snd (n : ℤ) (r : R) (W : (P1Proj R).Opens) (s : Γ(P1Twist R n, W)) :
    ((scalMul R n r).app W s).1.2 = resO inf_le_right (scalChart₁ R r) * s.1.2 := rfl

lemma scalMul_one (n : ℤ) : scalMul R n 1 = 𝟙 _ := by
  have h0 : scalChart₀ R (1 : R) = 1 := by simp [scalChart₀]
  have h1 : scalChart₁ R (1 : R) = 1 := by simp [scalChart₁]
  ext W s
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ (scalChart₀ R 1) * s.1.1 = s.1.1
    rw [h0, map_one, one_mul]
  · change resO _ (scalChart₁ R 1) * s.1.2 = s.1.2
    rw [h1, map_one, one_mul]

lemma scalMul_mul (n : ℤ) (r s : R) : scalMul R n (r * s) = scalMul R n s ≫ scalMul R n r := by
  have h0 : scalChart₀ R (r * s) = scalChart₀ R r * scalChart₀ R s := by
    simp [scalChart₀, Polynomial.C_mul]
  have h1 : scalChart₁ R (r * s) = scalChart₁ R r * scalChart₁ R s := by
    simp [scalChart₁, Polynomial.C_mul]
  ext W x
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ (scalChart₀ R (r * s)) * x.1.1 =
      resO _ (scalChart₀ R r) * (resO _ (scalChart₀ R s) * x.1.1)
    rw [h0, map_mul, mul_assoc]
  · change resO _ (scalChart₁ R (r * s)) * x.1.2 =
      resO _ (scalChart₁ R r) * (resO _ (scalChart₁ R s) * x.1.2)
    rw [h1, map_mul, mul_assoc]

lemma scalMul_add (n : ℤ) (r s : R) : scalMul R n (r + s) = scalMul R n r + scalMul R n s := by
  have h0 : scalChart₀ R (r + s) = scalChart₀ R r + scalChart₀ R s := by
    simp [scalChart₀, Polynomial.C_add]
  have h1 : scalChart₁ R (r + s) = scalChart₁ R r + scalChart₁ R s := by
    simp [scalChart₁, Polynomial.C_add]
  ext W x
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ (scalChart₀ R (r + s)) * x.1.1 =
      resO _ (scalChart₀ R r) * x.1.1 + resO _ (scalChart₀ R s) * x.1.1
    rw [h0, map_add, add_mul]
  · change resO _ (scalChart₁ R (r + s)) * x.1.2 =
      resO _ (scalChart₁ R r) * x.1.2 + resO _ (scalChart₁ R s) * x.1.2
    rw [h1, map_add, add_mul]

lemma scalMul_zero (n : ℤ) : scalMul R n 0 = 0 := by
  have h0 : scalChart₀ R (0 : R) = 0 := by simp [scalChart₀]
  have h1 : scalChart₁ R (0 : R) = 0 := by simp [scalChart₁]
  ext W x
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ (scalChart₀ R 0) * x.1.1 = 0
    rw [h0, map_zero, zero_mul]
  · change resO _ (scalChart₁ R 0) * x.1.2 = 0
    rw [h1, map_zero, zero_mul]

lemma scalAb_one (n : ℤ) : scalAb R n 1 = 𝟙 _ := by
  change (SheafOfModules.toSheaf _).map (scalMul R n 1) = _
  rw [scalMul_one, CategoryTheory.Functor.map_id]

lemma scalAb_mul (n : ℤ) (r s : R) : scalAb R n (r * s) = scalAb R n s ≫ scalAb R n r := by
  change (SheafOfModules.toSheaf _).map (scalMul R n (r * s)) = _
  rw [scalMul_mul, CategoryTheory.Functor.map_comp]

lemma scalAb_add (n : ℤ) (r s : R) : scalAb R n (r + s) = scalAb R n r + scalAb R n s := by
  change (SheafOfModules.toSheaf _).map (scalMul R n (r + s)) = _
  rw [scalMul_add, Functor.map_add]

lemma scalAb_zero (n : ℤ) : scalAb R n 0 = 0 := by
  change (SheafOfModules.toSheaf _).map (scalMul R n 0) = _
  rw [scalMul_zero, Functor.map_zero]

/-! ### The module structure -/

variable (R) in
/-- **`R`-module structure on `H^q(W, O(n))`**: `r` acts through the sheaf endomorphism
`scalMul R n r` (functoriality of `Ext` in the sheaf). -/
instance twistH'Module (n : ℤ) (q : ℕ) (W : (P1Proj R).Opens) :
    Module R ((twistAb R n).H' q W : AddCommGrpCat.{u}) where
  smul r x := H'map (scalAb R n r) q W x
  one_smul x := by
    change H'map (scalAb R n 1) q W x = x
    rw [scalAb_one]
    exact H'map_id _ _ _ x
  mul_smul r s x := by
    change H'map (scalAb R n (r * s)) q W x =
      H'map (scalAb R n r) q W
        (H'map (scalAb R n s) q W x)
    rw [scalAb_mul]
    exact H'map_comp _ _ _ _ _
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul r s x := by
    change H'map (scalAb R n (r + s)) q W x =
      H'map (scalAb R n r) q W x +
        H'map (scalAb R n s) q W x
    rw [scalAb_add]
    exact H'map_add _ _ _ _ _
  zero_smul x := by
    change H'map (scalAb R n 0) q W x = 0
    rw [scalAb_zero]
    exact H'map_zero _ _ _ _ _

lemma twist_smul_def (n : ℤ) (q : ℕ) (W : (P1Proj R).Opens) (r : R)
    (x : ((twistAb R n).H' q W : AddCommGrpCat.{u})) :
    r • x = H'map (scalAb R n r) q W x := rfl

/-! ### Chart formulas -/

lemma twistSec₀_scalMul (n : ℤ) (r : R) (s : Γ(P1Twist R n, U₀ R)) :
    twistSec₀ R n ((scalMul R n r).app (U₀ R) s) = Polynomial.C r * twistSec₀ R n s := by
  change secEquiv₀ R (resO _ (resO _ (scalChart₀ R r) * s.1.1)) = _ * secEquiv₀ R (resO _ s.1.1)
  rw [map_mul, resO_resO, resO_refl, map_mul, scalChart₀, RingEquiv.apply_symm_apply]

lemma twistSec₁_scalMul (n : ℤ) (r : R) (s : Γ(P1Twist R n, U₁ R)) :
    twistSec₁ R n ((scalMul R n r).app (U₁ R) s) = Polynomial.C r * twistSec₁ R n s := by
  change secEquiv₁ R (resO _ (resO _ (scalChart₁ R r) * s.1.2)) = _ * secEquiv₁ R (resO _ s.1.2)
  rw [map_mul, resO_resO, resO_refl, map_mul, scalChart₁, RingEquiv.apply_symm_apply]

lemma twistSec₀₁_scalMul (n : ℤ) (r : R) (s : Γ(P1Twist R n, U₀ R ⊓ U₁ R)) :
    twistSec₀₁ R n ((scalMul R n r).app (U₀ R ⊓ U₁ R) s) =
      LaurentPolynomial.C r * twistSec₀₁ R n s := by
  change secEquiv₀₁ R (resO _ (resO _ (scalChart₀ R r) * s.1.1)) = _ * secEquiv₀₁ R (resO _ s.1.1)
  rw [map_mul, map_mul, resO_resO]
  congr 1
  rw [show resO _ (scalChart₀ R r) = resO inf_le_left (scalChart₀ R r) from rfl,
    secEquiv₀₁_res₀, scalChart₀, RingEquiv.apply_symm_apply, Polynomial.toLaurent_C]

/-- In degree `0` of the actual Čech complex, `scalMul R n r` is multiplication by `r`. -/
theorem scalMul_C0 (n : ℤ) (r : R) (c : actualC0 R n) :
    cechEquiv₀ R n ((scalMul R n r).app (U₀ R) c.1, (scalMul R n r).app (U₁ R) c.2) =
      r • cechEquiv₀ R n c := by
  refine Prod.ext ?_ ?_
  · change polyFinsupp R (twistSec₀ R n _) = r • polyFinsupp R (twistSec₀ R n c.1)
    rw [twistSec₀_scalMul, Polynomial.C_mul']
    exact Polynomial.toFinsupp_smul _ _
  · change polyFinsupp R (twistSec₁ R n _) = r • polyFinsupp R (twistSec₁ R n c.2)
    rw [twistSec₁_scalMul, Polynomial.C_mul']
    exact Polynomial.toFinsupp_smul _ _

/-- In degree `1` of the actual Čech complex, `scalMul R n r` is multiplication by `r`. -/
theorem scalMul_C1 (n : ℤ) (r : R) (c : actualC1 R n) :
    cechEquiv₁ R n ((scalMul R n r).app (U₀ R ⊓ U₁ R) c) = r • cechEquiv₁ R n c := by
  change laurentFinsupp R (twistSec₀₁ R n _) = r • laurentFinsupp R (twistSec₀₁ R n c)
  rw [twistSec₀₁_scalMul]
  change (LaurentPolynomial.C r * twistSec₀₁ R n c : LaurentPolynomial R) =
    (r • twistSec₀₁ R n c : LaurentPolynomial R)
  rw [Algebra.smul_def]
  rfl

end ArithCoh.P1Geom
