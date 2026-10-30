import FaltingsRRActualResidueJacobianSigns
import FaltingsRRActualResidueLocalPrimitivity

/-! SAME original Jacobian under actual arithmetic-prime base change and
native principal-order localization. Immediate consumer: actual localized
original trace-dual/coefficient-J lattice and finite determinant norm. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]


/-- SAME original section scalar under actual basic-open congruence,
arithmetic A_p tensor and native principal-order localization. -/
def actualHorizontalNativeResidueScalarMap (P : Ideal (𝓞 K)) [P.IsPrime]
    (V : (space (𝓞 K) C.dimension).Opens) (s : Γ(E.D,⊤))
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ V = E.D.basicOpen s) :=
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ V)
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  let e := actualHorizontalChartBasicSectionsEquiv C E V s hpre
  let e' := actualHorizontalBasicLocalEquiv C E P s
  e'.toRingHom.comp ((Algebra.TensorProduct.includeRight
    (R := 𝓞 K) (A := Localization.AtPrime P) :
      Γ(E.D,E.D.basicOpen s) →ₐ[𝓞 K]
        Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,E.D.basicOpen s)).toRingHom.comp e.toRingHom)

/-- SAME native localized Tate Jacobian versus SAME original geometric
residueJ: exact signs,produced unit and EXACT principal ideal identity.
No polynomial/kernel,hJ,trace-dual or frame-scalar interface is supplied. -/
def actualHorizontalNativeLocalJacobian_residue
    (P : Ideal (𝓞 K)) [P.IsPrime] (k : actualResidueFrameIndex C)
    (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤
      actualResidueFrameOpen C E k)
    (hj : (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (s : Γ(E.D,⊤))
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g = E.D.basicOpen s) := by
  let V := (space (𝓞 K) C.dimension).basicOpen g
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ V)
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  let χ := actualHorizontalNativeResidueScalarMap C E P V s hpre
  let Q := actualHorizontalDoublePrincipalPrePresentation C E k f g hV hj
  let Q' := actualHorizontalNativeLocalPrePresentation C E P k f g hV hj s hpre
  have hb : Q'.jacobian = χ Q.jacobian :=
    actualHorizontalNativeLocalPrePresentation_jacobian_baseChange C E P k f g hV hj s hpre
  have heval := actualHorizontalDoublePrincipalPrePresentation_jacobian_eval C E k f g hV hj
  have heval' := actualHorizontalNativeLocalPrePresentation_jacobian_eval C E P k f g hV hj s hpre
  have H := actualHorizontalPolynomialJacobian_residue_sign C E k f g hV hj
  have hs := H.1
  have hevalRaw := heval
  dsimp only [actualHorizontalDoublePrincipalPrePresentation,
    actualHorizontalDoublePrincipalLCIPresentation] at hevalRaw
  rw [hevalRaw] at hs
  have hn := congrArg χ hs
  simp only [map_mul,map_pow,map_neg,map_one] at hn
  dsimp only [Q,Q',actualHorizontalDoublePrincipalPrePresentation,
    actualHorizontalDoublePrincipalLCIPresentation] at hb
  rw [←hb,←heval'] at hn
  have hu := H.2.map χ
  have hscalar := (congrArg χ hevalRaw).trans (hb.symm.trans heval'.symm)
  have hi := congrArg (Ideal.map χ)
    (actualHorizontalPolynomialJacobian_residue_ideal C E k f g hV hj)
  simp only [Ideal.map_span,Set.image_singleton] at hi
  rw [hscalar] at hi
  exact And.intro (And.intro hn hu) hi


/-- EXACT original GLOBAL coefficient normalization of the native scalar
map: original section restriction maps to the SAME native tensor generator.
This is consumed by identification with the original generic-field map. -/
def actualHorizontalNativeResidueScalarMap_global (P : Ideal (𝓞 K)) [P.IsPrime]
    (V : (space (𝓞 K) C.dimension).Opens) (s b : Γ(E.D,⊤))
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ V = E.D.basicOpen s) := by
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ V)
  letI := (E.ι ≫ C.f).sectionsAlgebra (E.D.basicOpen s)
  have he := actualHorizontalChartBasicSectionsEquiv_global C E V s b hpre
  have ht := actualHorizontalBasicLocalEquiv_global C E P s b
  have h : actualHorizontalNativeResidueScalarMap C E P V s hpre
      (E.D.presheaf.map (homOfLE
        (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op b) =
      algebraMap (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤))
        (Localization.Away (Algebra.TensorProduct.includeRight
          (R := 𝓞 K) (A := Localization.AtPrime P) s))
          ((1 : Localization.AtPrime P) ⊗ₜ[𝓞 K] b) := by
    change actualHorizontalBasicLocalEquiv C E P s
      ((1 : Localization.AtPrime P) ⊗ₜ[𝓞 K]
        (actualHorizontalChartBasicSectionsEquiv C E V s hpre
          (E.D.presheaf.map (homOfLE
            (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op b))) = _
    dsimp only [actualHorizontalChartBasicSectionsEquiv]
    rw [he]
    exact ht
  exact h

end ArithCoh.Faltings.RiemannRochConstruction
