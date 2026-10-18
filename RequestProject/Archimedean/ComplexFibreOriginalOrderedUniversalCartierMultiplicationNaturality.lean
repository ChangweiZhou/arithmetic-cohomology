import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierMultiplication
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalProductQuotientRestriction
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# NATURALITY of genuine ORIGINAL universal Cartier multiplication on affine overlaps

The previous file identified the PINNED Mathlib actual ideal-multiplication map
  Submodule.mulMap' I1(U) I2(U) :
    I1(U) ⊗[O_T(U)] I2(U) → I_D(U)
and proved it BIJECTIVE on every original regular Cartier chart.

A collection of local isomorphisms does NOT yet provide a sheaf morphism:
the genuine multiplication must commute with the actual restriction maps.

We now construct the TRUE sheaf-ideal restrictions, as semilinear maps,
on any original inclusion U⊆V of affine opens in T=X_C×B:
  I1(V)→I1(U), I2(V)→I2(U), I_D(V)→I_D(U).
Membership in their target ideals comes from the ACTUAL
Scheme.IdealSheafData.map_ideal theorem, not from hypothesized
generator transport.

We prove the canonical multiplication square COMMUTES on all
pure tensors of genuine original ideal sections:
  res_D(x*y) = res_I1(x) * res_I2(y).

The proof is the original structure-sheaf restriction ring
homomorphism's map_mul, together with pinned Submodule.mulMap'
representative formula and the actual ideal-sheaf restriction.
This holds uniformly off diagonal and on the nonreduced diagonal.

The map is generator-free and invariant under Cartier frame changes;
the regular frames only prove it is locally an isomorphism.
The NEXT sheafification step is to construct the tensor of the
two genuine I.toModules sheaves and promote this canonical
multiplication, using this overlap naturality, to an isomorphism
  I2 ⊗ I1 ≅ (I1I2).toModules.
Only THEN identify the actual second-insertion kernel.

Source only. No Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean

/-- The literal product of two ideals commutes with ANY
actual ring homomorphism on pure tensors. There is no
choice of principal generator and no flatness condition. -/
theorem idealProductMulMap_ringMap_tmul
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I J : Ideal R)
    (x : I) (y : J) :
    ((Submodule.mulMap'
      (I.map ρ) (J.map ρ)
      ((mapIdealAlongRingHom ρ I x) ⊗ₜ[S]
        (mapIdealAlongRingHom ρ J y)) : (I.map ρ) * (J.map ρ)) : S) =
    ρ ((Submodule.mulMap' I J (x ⊗ₜ[R] y) : I * J) : R) := by
  simp only [Submodule.val_mulMap'_tmul]
  exact (map_mul ρ (x : R) (y : R)).symm

/-- Restriction of an ideal along a ring homomorphism into a target ideal
known to be the image ideal. The underlying map is literally `ρ`. -/
def idealRestrictAlong
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I : Ideal R) (J : Ideal S) (hIJ : I.map ρ = J) :
    I →ₛₗ[ρ] J where
  toFun x := ⟨ρ (x : R), hIJ ▸ Ideal.mem_map_of_mem ρ x.property⟩
  map_add' x y := Subtype.ext (map_add ρ (x : R) (y : R))
  map_smul' a x := Subtype.ext (map_mul ρ a (x : R))

@[simp] theorem idealRestrictAlong_coe
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I : Ideal R) (J : Ideal S) (hIJ : I.map ρ = J) (x : I) :
    ((idealRestrictAlong ρ I J hIJ x : J) : S) = ρ (x : R) := rfl

/-- Ideal multiplication commutes with restriction along a ring
homomorphism, for product ideals presented through equalities `D = I * J`. -/
theorem idealRestrictAlong_mulMap'_tmul
    {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (I J D : Ideal R) (I' J' D' : Ideal S)
    (eD : D = I * J) (eD' : D' = I' * J')
    (hI : I.map ρ = I') (hJ : J.map ρ = J') (hD : D.map ρ = D')
    (x : I) (y : J) :
    idealRestrictAlong ρ D D' hD
        (eD ▸ Submodule.mulMap' I J (x ⊗ₜ[R] y)) =
      eD' ▸ Submodule.mulMap' I' J'
        (idealRestrictAlong ρ I I' hI x ⊗ₜ[S] idealRestrictAlong ρ J J' hJ y) := by
  subst eD eD'
  apply Subtype.ext
  simp [Submodule.val_mulMap'_tmul]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL restriction homomorphism of the FIRST original
tautological ideal sheaf between two real affine opens.
No local equation or artificially given ideal-map hypothesis. -/
noncomputable def complexFibreOriginalOrderedFirstIdealAffineRestrict
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
        Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
      ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE (show U.1 ≤ V.1 from h)).op).hom
    (complexFibreOriginalOrderedAffineFirstIdeal C σ V) →ₛₗ[ρ]
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U) :=
  idealRestrictAlong _ (complexFibreOriginalOrderedAffineFirstIdeal C σ V) (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.map_ideal h)

/-- Literal second original ideal restriction on affine opens. -/
noncomputable def complexFibreOriginalOrderedSecondIdealAffineRestrict
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
        Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
      ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE (show U.1 ≤ V.1 from h)).op).hom
    (complexFibreOriginalOrderedAffineSecondIdeal C σ V) →ₛₗ[ρ]
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U) :=
  idealRestrictAlong _ (complexFibreOriginalOrderedAffineSecondIdeal C σ V) (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.map_ideal h)

/-- Literal original GLOBAL DOUBLE ideal sheaf restriction,
using the actual product ideal I_D on each affine chart. -/
noncomputable def complexFibreOriginalOrderedDoubleIdealAffineRestrict
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
        Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
      ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE (show U.1 ≤ V.1 from h)).op).hom
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ V) →ₛₗ[ρ]
      (complexFibreOriginalOrderedAffineDoubleIdeal C σ U) :=
  idealRestrictAlong _ (complexFibreOriginalOrderedAffineDoubleIdeal C σ V) (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    ((complexFibreOriginalOrderedDoubleIdeal C σ).map_ideal h)

/-- The ACTUAL original universal ideal multiplication is
compatible with the genuine structure-sheaf restrictions on
every affine overlap. This is a typed equality inside the
literal original double-ideal module on U, not a scalar
diagram whose maps were supplied as parameters. -/
theorem complexFibreOriginalOrderedCartierMultiplication_restrict_tmul
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V)
    (x : complexFibreOriginalOrderedAffineFirstIdeal C σ V)
    (y : complexFibreOriginalOrderedAffineSecondIdeal C σ V) :
    complexFibreOriginalOrderedDoubleIdealAffineRestrict C σ h
      ((complexFibreOriginalOrderedAffineDouble_eq_mul C σ V) ▸
        Submodule.mulMap'
          (complexFibreOriginalOrderedAffineFirstIdeal C σ V)
          (complexFibreOriginalOrderedAffineSecondIdeal C σ V)
          (x ⊗ₜ[Γ(complexFibreOriginalOrderedDoubleTotal C σ, V)] y)) =
      (complexFibreOriginalOrderedAffineDouble_eq_mul C σ U) ▸
        Submodule.mulMap'
          (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
          (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
          ((complexFibreOriginalOrderedFirstIdealAffineRestrict C σ h x) ⊗ₜ[
            Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
            (complexFibreOriginalOrderedSecondIdealAffineRestrict C σ h y)) := by
  exact idealRestrictAlong_mulMap'_tmul
    ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
      (homOfLE (show U.1 ≤ V.1 from h)).op).hom
    (complexFibreOriginalOrderedAffineFirstIdeal C σ V)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ V)
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ V)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_eq_mul C σ V)
    (complexFibreOriginalOrderedAffineDouble_eq_mul C σ U)
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.map_ideal h)
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.map_ideal h)
    ((complexFibreOriginalOrderedDoubleIdeal C σ).map_ideal h) x y

end ArithCoh.Archimedean
