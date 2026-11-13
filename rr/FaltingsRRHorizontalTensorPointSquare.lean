import FaltingsSpecGammaTensor
import RequestProject.ClosedImmersion.AffineQuasicoherent
import RequestProject.Archimedean.ThetaFamily.FamilyRigidification

/-!
SOURCE ONLY / UNCOMPILED. Literal affine counit lifting and the tensor-point
square for arbitrary sheaf morphisms. No compiler, build, test, import-view,
or Git action was performed. These declarations introduce neither a metric
nor an assumed pointwise compatibility equation.

The affine lift applies on the horizontal divisor's own Spec-Gamma model;
it does not ask that a B-linear ideal injection extend to the ambient curve.
The last theorem identifies the exact scalar of the two maps at one point.
The separate transport from the horizontal model to the stored arithmetic
point coordinates must be applied before claiming the global RR equation.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

section AffineLift
variable {R : CommRingCat.{0}} (F G : (Spec R).Modules)
  [IsIso F.fromTildeΓ]

/-- Lift an arbitrary map of actual global sections by the canonical affine
counit. Only the source needs a counit isomorphism. In the application the
source is the actual restricted line on the original horizontal divisor. -/
def actualRRAffineGammaLift
    (j : (moduleSpecΓFunctor (R := R)).obj F →ₗ[R]
      (moduleSpecΓFunctor (R := R)).obj G) : F ⟶ G :=
  (asIso F.fromTildeΓ).inv ≫
    (tilde.functor R).map (ModuleCat.ofHom (R := R) (X := (moduleSpecΓFunctor (R := R)).obj F)
      (Y := (moduleSpecΓFunctor (R := R)).obj G) j) ≫ G.fromTildeΓ

/-- The lift has exactly the prescribed global-sections map, not a scalar
multiple of it. This is the adjunction triangle and naturality of toOpen. -/
theorem actualRRAffineGammaLift_apply
    (j : (moduleSpecΓFunctor (R := R)).obj F →ₗ[R]
      (moduleSpecΓFunctor (R := R)).obj G)
    (x : (moduleSpecΓFunctor (R := R)).obj F) :
    (actualRRAffineGammaLift F G j).app ⊤ x = j x := by
  let jj : (moduleSpecΓFunctor (R := R)).obj F ⟶ (moduleSpecΓFunctor (R := R)).obj G :=
    ModuleCat.ofHom (R := R) (X := (moduleSpecΓFunctor (R := R)).obj F)
      (Y := (moduleSpecΓFunctor (R := R)).obj G) j
  change G.fromTildeΓ.app ⊤
    (((tilde.functor R).map jj).app ⊤
      ((asIso F.fromTildeΓ).inv.app ⊤ x)) = j x
  rw [specGammaCounit_inv_section F]
  have hj := congrArg (fun u => u x)
    (tilde.toOpen_map_app jj ⊤)
  change ((tilde.functor R).map jj).app ⊤
      (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj F) ⊤ x) =
    tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj G) ⊤ (j x) at hj
  rw [hj]
  exact ConcreteCategory.congr_hom
    ((tilde.adjunction (R := R)).right_triangle_components G) (j x)

/-- The construction recovers every genuine sheaf map, so the ideal lift is
not an arbitrary extension with merely the same Γ map. -/
theorem actualRRAffineGammaLift_map (j : F ⟶ G) :
    actualRRAffineGammaLift F G
      ((moduleSpecΓFunctor (R := R)).map j).hom = j := by
  have h := Scheme.Modules.fromTildeΓNatTrans.naturality j
  change (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map j) ≫ G.fromTildeΓ =
    F.fromTildeΓ ≫ j at h
  change (asIso F.fromTildeΓ).inv ≫
    (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map j) ≫ G.fromTildeΓ = j
  rw [h]
  exact (asIso F.fromTildeΓ).inv_hom_id_assoc j
end AffineLift

section ActualSpecTensor
variable {R : CommRingCat.{0}} (F G F' G' : (Spec R).Modules)
  [IsIso F.fromTildeΓ] [IsIso G.fromTildeΓ]
  [IsIso F'.fromTildeΓ] [IsIso G'.fromTildeΓ]
  (eF : (moduleSpecΓFunctor (R := R)).obj F ≃ₗ[R] R)
  (eG : (moduleSpecΓFunctor (R := R)).obj G ≃ₗ[R] R)
  (eF' : (moduleSpecΓFunctor (R := R)).obj F' ≃ₗ[R] R)
  (eG' : (moduleSpecΓFunctor (R := R)).obj G' ≃ₗ[R] R)

/-- The already fixed affine tensor comparison is natural for arbitrary
sheaf maps, not only isomorphisms or maps lifted from an ambient scheme.
Its proof uses its existing pure-section normalization, not chosen frames. -/
theorem actualRRSpecGammaTensor_natural
    (f : F ⟶ F') (g : G ⟶ G')
    (z : (moduleSpecΓFunctor (R := R)).obj (sheafTensor F G)) :
    (specGammaTensorIso F' G' eF' eG').hom
      ((moduleSpecΓFunctor (R := R)).map (sheafTensorMap f g) z) =
    TensorProduct.map
      ((moduleSpecΓFunctor (R := R)).map f).hom
      ((moduleSpecΓFunctor (R := R)).map g).hom
      ((specGammaTensorIso F G eF eG).hom z) := by
  let E := specGammaTensorIso F G eF eG
  suffices h : ∀ t,
      (specGammaTensorIso F' G' eF' eG').hom
        ((moduleSpecΓFunctor (R := R)).map (sheafTensorMap f g) (E.inv t)) =
      TensorProduct.map
        ((moduleSpecΓFunctor (R := R)).map f).hom
        ((moduleSpecΓFunctor (R := R)).map g).hom t by
    simpa only [E, Iso.hom_inv_id_apply] using h (E.hom z)
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      rw [show E.inv (x ⊗ₜ[R] y) =
        sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y) from
          specGammaTensorIso_inv_tmul F G eF eG x y]
      change (specGammaTensorIso F' G' eF' eG').hom
        ((sheafTensorMap f g).app ⊤
          (sheafTensorSection F G ⊤ (x ⊗ₜ[Γ(Spec R, ⊤)] y))) = _
      rw [sheafTensorSection_map, specGammaTensorIso_section]
      rfl
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
end ActualSpecTensor

section ScalarFunctional
variable (F G U : (Spec (CommRingCat.of ℂ)).Modules)
  [IsIso (F.fromTildeΓ (R := CommRingCat.of ℂ))] [IsIso (G.fromTildeΓ (R := CommRingCat.of ℂ))]
  [IsIso (U.fromTildeΓ (R := CommRingCat.of ℂ))]
  (eF : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj F ≃ₗ[ℂ] ℂ)
  (eG : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj G ≃ₗ[ℂ] ℂ)
  (eU : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj U ≃ₗ[ℂ] ℂ)

/-- Product coordinate using exactly the normalized Gamma tensor map already
used in actualRRArithmeticTensorPointCoordinates. -/
def actualRRSpecTensorProductCoordinate :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj (sheafTensor F G) ≃ₗ[ℂ] ℂ :=
  (specGammaTensorIso F G eF eG).toLinearEquiv.trans
    ((TensorProduct.congr eF eG).trans (TensorProduct.lid ℂ ℂ))

/-- The point functional of the actual lifted ideal injection. Its value at
the stored coordinate-one vector fixes its scalar without changing frames. -/
def actualRRSpecPointMapScalar (j : G ⟶ U) : ℂ :=
  eU ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map j (eG.symm 1))

theorem actualRRSpecPointMapScalar_apply (j : G ⟶ U)
    (y : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj G) :
    eU ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map j y) =
      actualRRSpecPointMapScalar G U eG eU j * eG y := by
  have hy : y = eG y • eG.symm 1 := by
    apply eG.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hy, map_smul, map_smul]
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  exact mul_comm _ _

/-- THE SAME scalar acts on id_F tensor j in the actual normalized product
coordinate. No tensor norm, metric equality, or Picard-class step is an input. -/
theorem actualRRSpecTensor_sameScalar (j : G ⟶ U)
    (z : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj (sheafTensor F G)) :
    actualRRSpecTensorProductCoordinate F U eF eU
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (sheafTensorMap (𝟙 F) j) z) =
    actualRRSpecPointMapScalar G U eG eU j *
      actualRRSpecTensorProductCoordinate F G eF eG z := by
  change (TensorProduct.lid ℂ ℂ)
    ((TensorProduct.congr eF eU)
      ((specGammaTensorIso F U eF eU).hom
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          (sheafTensorMap (𝟙 F) j) z))) = _
  rw [actualRRSpecGammaTensor_natural F G F U eF eG eF eU (𝟙 F) j]
  let t := (specGammaTensorIso F G eF eG).hom z
  change (TensorProduct.lid ℂ ℂ)
      ((TensorProduct.congr eF eU)
        (TensorProduct.map
          ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map (𝟙 F)).hom
          ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map j).hom t)) =
    actualRRSpecPointMapScalar G U eG eU j *
      (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr eF eG) t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul x y =>
      simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul,
        CategoryTheory.Functor.map_id, ModuleCat.id_apply, ModuleCat.hom_id,
        LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul]
      rw [actualRRSpecPointMapScalar_apply G U eG eU j y]
      ring
  | add x y hx hy =>
      simp only [map_add, mul_add, hx, hy]
end ScalarFunctional
end ArithCoh.Faltings.RiemannRochConstruction
