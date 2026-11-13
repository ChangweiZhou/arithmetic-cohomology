import FaltingsRRActualResidueQuotientPresentation
import FaltingsRRActualResidueDifferentialExactness
import Mathlib.Logic.Equiv.Fin.Basic

/-! Actual square polynomial presentation of the ORIGINAL horizontal LCI
quotient on its principal PN chart. Immediate consumer: native A_p principal
order attachment and SAME signed Jacobian, then localized Tate residue norm.
No square presentation, kernel or scalar compatibility is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

variable [IsIntegral E.D]

/-- The original ambient-to-horizontal section map respects the native
structural O_K actions, using the actual surface overBase square. -/
private theorem actualAmbientToDivisor_scalarDiagram
    (V : (space (𝓞 K) C.dimension).Opens) :
    (structureMap (𝓞 K) C.dimension).constToPresheaf.app (op V) ≫
      (E.ι ≫ C.embedding).app V =
    (E.ι ≫ C.f).constToPresheaf.app (op ((E.ι ≫ C.embedding) ⁻¹ᵁ V)) := by
  have hn := (E.ι ≫ C.f).constToPresheaf.naturality
    (homOfLE (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op
  have hn' : (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (E.ι ≫ C.f).appTop ≫
      E.D.presheaf.map (homOfLE
        (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op =
      (E.ι ≫ C.f).constToPresheaf.app (op ((E.ι ≫ C.embedding) ⁻¹ᵁ V)) := by
    simpa [Scheme.Hom.constToPresheaf, Scheme.Hom.appLE] using hn.symm
  exact (actualHorizontalAmbientScalarMap_restriction C E V).trans hn'

private def algHomFromScalarSquare {R S T : Type}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →+* T) (hf : ∀ r, f (algebraMap R S r) = algebraMap R T r) : S →ₐ[R] T :=
  { __ := f, commutes' := hf }

/-- Literal actual section map with its proved native structural scalars. -/
def actualAmbientToDivisorSections (V : (space (𝓞 K) C.dimension).Opens) :=
  letI := ResidueJacobianCoordinates.ambientAlgebra C V
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ V)
  algHomFromScalarSquare (R := 𝓞 K) ((E.ι ≫ C.embedding).app V).hom
    (fun r => ConcreteCategory.congr_hom (actualAmbientToDivisor_scalarDiagram C E V) r)

/-- A genuine polynomial presentation of the ORIGINAL horizontal quotient
on a produced principal PN chart. Original equations and SAME Cartier lift
are composed with the actual inverse relation; no polynomial-kernel data is
supplied. Its square count and signed-Jacobian matching are subsequent proofs. -/
def actualHorizontalPrincipalLCIPresentation (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension k.2.1))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen f ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen f ≤ C.regularImmersion.U k.1) :
    letI := (E.ι ≫ C.f).sectionsAlgebra
      ((E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen f)
    Algebra.Presentation (𝓞 K)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen f)
      (PEmpty ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      (Fin C.dimension ⊕ (Unit ⊕ PEmpty)) := by
  let V : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen f,
      (standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f⟩
  letI := ResidueJacobianCoordinates.ambientAlgebra C V.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
  letI := ((E.ι ≫ C.embedding).app V.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,V.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ V.1) :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      (actualAmbientToDivisorSections C E V.1).commutes r |>.symm)
  exact (actualHorizontalLCIQuotientPresentation C E k V hV hj).comp
    (actualAmbientPrincipalPresentation C k.2.1 f)

/-- Deterministic matching of original relations to original coordinate
variables, with the inverse relation matched to the inverse variable. -/
def actualHorizontalPrincipalLCIIndexEquiv (k : actualResidueFrameIndex C) :
    (Fin C.dimension ⊕ (Unit ⊕ PEmpty)) ≃
      (PEmpty ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1})) :=
  (Equiv.sumCongr (Equiv.refl (Fin C.dimension)) (Equiv.sumEmpty Unit PEmpty)).trans
    ((Equiv.sumComm (Fin C.dimension) Unit).trans
      ((Equiv.sumCongr (Equiv.refl Unit) (finSuccAboveEquiv k.2.1)).trans
        (Equiv.emptySum PEmpty _).symm))

end ArithCoh.Faltings.RiemannRochConstruction
