import RequestProject.Archimedean.ExtensionAffineConormal

/-! The actual categorical scalar-extension comparison has the literal
conormal-quotient normalization. This fixes the generator of the original
affine conormal carrier before comparing the geometric differential. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem extensionScalarsCotangentIso_tmul (P : Algebra.Extension.{0} R A)
    (s : A) (a : P.ker) :
    (extensionScalarsCotangentIso P).hom
      ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).inv
        (s ⊗ₜ[P.Ring] a)) = s • Algebra.Extension.Cotangent.mk a := by
  change P.cotangentEquiv
    ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).hom
      ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).inv
        (s ⊗ₜ[P.Ring] a))) = _
  rw [Iso.inv_hom_id_apply]
  exact P.contangentEquiv_tmul s a

theorem extensionScalarsCotangentIso_unit (P : Algebra.Extension.{0} R A)
    (a : P.ker) :
    (extensionScalarsCotangentIso P).hom
      ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).inv
        ((1 : A) ⊗ₜ[P.Ring] a)) = Algebra.Extension.Cotangent.mk a := by
  rw [extensionScalarsCotangentIso_tmul, one_smul]

theorem extensionScalarsCotangentIso_differential (P : Algebra.Extension.{0} R A)
    (a : P.ker) :
    P.cotangentComplex ((extensionScalarsCotangentIso P).hom
      ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).inv
        ((1 : A) ⊗ₜ[P.Ring] a))) =
      (1 : A) ⊗ₜ[P.Ring] (KaehlerDifferential.D R P.Ring (a : P.Ring)) := by
  rw [extensionScalarsCotangentIso_unit, P.cotangentComplex_mk]

end ArithCoh.Archimedean
