import FaltingsRRActualResiduePolynomialLCI

/-! The second genuine ambient principal refinement is the input making the
horizontal chart a global basic open. It is consumed only by the actual
localized horizontal residue/Jacobian norm comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

private theorem actualAmbientBasic_scalarTower
    (V : (space (𝓞 K) C.dimension).Opens)
    (g : Γ(space (𝓞 K) C.dimension,V)) :
    letI := ambientAlgebra C V
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,V)
      Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g) := by
  letI := ambientAlgebra C V
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  have h := (structureMap (𝓞 K) C.dimension).constToPresheaf.naturality
    (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le g)).op
  have h' := congrArg (fun φ => φ.hom r) h
  simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using h'

/-- The original doubly refined PN chart has precisely its two genuine
inverse relations, preserving the native structural scalar action. -/
def actualAmbientDoublePrincipalPresentation (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :
    letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    Algebra.Presentation (𝓞 K)
      Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g)
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}))
      (Unit ⊕ (Unit ⊕ PEmpty)) := by
  let V := (space (𝓞 K) C.dimension).basicOpen f
  letI := ambientAlgebra C V
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  letI := actualAmbientBasic_scalarTower C V g
  letI := ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).isLocalization_basicOpen g
  exact (Algebra.Presentation.localizationAway
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g) g).comp
      (actualAmbientPrincipalPresentation C a f)


open ArithCoh.DRR.Divisor
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- The ORIGINAL horizontal LCI quotient on the second genuine ambient
principal refinement, with its actual native O_K scalars and original
normal equations plus SAME Cartier equation. -/
def actualHorizontalDoublePrincipalLCIPresentation (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1) :
    letI := (E.ι ≫ C.f).sectionsAlgebra
      ((E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g)
    Algebra.Presentation (𝓞 K)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g)
      (PEmpty ⊕ (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1})))
      (Fin C.dimension ⊕ (Unit ⊕ (Unit ⊕ PEmpty))) := by
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  letI := ambientAlgebra C Z.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
  letI := ((E.ι ≫ C.embedding).app Z.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      (actualAmbientToDivisorSections C E Z.1).commutes r |>.symm)
  exact (actualHorizontalLCIQuotientPresentation C E k Z hV hj).comp
    (actualAmbientDoublePrincipalPresentation C k.2.1 f g)

/-- Explicit square indexing of the doubly refined original presentation. -/
def actualHorizontalDoublePrincipalLCIIndexEquiv (k : actualResidueFrameIndex C) :
    (Fin C.dimension ⊕ (Unit ⊕ (Unit ⊕ PEmpty))) ≃
      (PEmpty ⊕ (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumEmpty Unit PEmpty))).trans
    ((Equiv.sumComm (Fin C.dimension) (Unit ⊕ Unit)).trans
      ((Equiv.sumAssoc Unit Unit (Fin C.dimension)).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
          (finSuccAboveEquiv k.2.1))).trans (Equiv.emptySum PEmpty _).symm)))

end ArithCoh.Faltings.RiemannRochConstruction
