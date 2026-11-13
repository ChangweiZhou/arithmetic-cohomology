import FaltingsRRActualResidueBasicSections

/-! SAME original equation rows in the produced polynomial presentation.
Immediate consumer: compare the polynomial Jacobian with the original signed
ambient residue determinant, eliminating the two genuine inverse relations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem originalPolynomial_differential {R U ι : Type}
    [CommRing R] [CommRing U] [Algebra R U] [Fintype ι] [DecidableEq ι]
    (v : ι → U) (p : MvPolynomial ι R) :
    KaehlerDifferential.D R U (MvPolynomial.aeval v p) =
      ∑ i, MvPolynomial.aeval v (MvPolynomial.pderiv i p) •
        KaehlerDifferential.D R U (v i) := by
  let φ := MvPolynomial.aeval (R := R) v
  letI : Algebra (MvPolynomial ι R) U := φ.toRingHom.toAlgebra
  letI : IsScalarTower R (MvPolynomial ι R) U :=
    IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  let F := KaehlerDifferential.map R R (MvPolynomial ι R) U
  have h := congrArg F ((KaehlerDifferential.mvPolynomialBasis R ι).sum_repr
    (KaehlerDifferential.D R (MvPolynomial ι R) p))
  simp only [F,map_sum,map_smul,KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,KaehlerDifferential.map_D,
    RingHom.algebraMap_toAlgebra] at h
  have hx (i : ι) : φ.toRingHom (MvPolynomial.X i) = v i :=
    MvPolynomial.aeval_X v i
  simp only [hx] at h
  change (∑ i, MvPolynomial.pderiv i p •
    KaehlerDifferential.D R U (v i)) = KaehlerDifferential.D R U (φ p) at h
  exact h.symm.trans (Finset.sum_congr rfl (fun i _ =>
    (algebraMap_smul U (MvPolynomial.pderiv i p)
      (KaehlerDifferential.D R U (v i))).symm))

private theorem emptyComp_aeval_relation {R U T ι σ τ : Type}
    [CommRing R] [CommRing U] [CommRing T]
    [Algebra R U] [Algebra R T] [Algebra U T] [IsScalarTower R U T]
    (Q : Algebra.Presentation U T PEmpty σ) (P : Algebra.Presentation R U ι τ)
    (i : σ) :
    MvPolynomial.aeval (Sum.elim PEmpty.elim P.val) ((Q.comp P).relation (Sum.inl i)) =
      (MvPolynomial.isEmptyAlgEquiv U PEmpty) (Q.relation i) := by
  let e := (MvPolynomial.isEmptyAlgEquiv U PEmpty).restrictScalars R
  have he : e.toAlgHom.comp (MvPolynomial.aeval
      (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ P.val))) =
      MvPolynomial.aeval (Sum.elim PEmpty.elim P.val) := by
    ext j
    cases j with
    | inl j => exact j.elim
    | inr j => simp [e]
  have h := congrArg e (Q.comp_aeval_relation_inl P i)
  change (e.toAlgHom.comp (MvPolynomial.aeval
    (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ P.val)))) _ = _ at h
  rw [he] at h
  exact h

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Native quotient relations are exactly the original restricted normal
list followed by the SAME produced ambient Cartier lift. -/
theorem actualHorizontalLCIQuotient_relation (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1) (i : Fin C.dimension) :
    letI := ((E.ι ≫ C.embedding).app V.1).hom.toAlgebra
    let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
    let g := (C.regularImmersion.equations k.1).map ρ ++
      [actualResidueAmbientEquation C E k V hV]
    (actualHorizontalLCIQuotientPresentation C E k V hV hj).relation i =
      MvPolynomial.C (g.get (finCongr
        (actualHorizontalResidueJacobian_LCIEquations C E k V hV hj).2.2.symm i)) := by
  letI := ((E.ι ≫ C.embedding).app V.1).hom.toAlgebra
  change MvPolynomial.rename (Equiv.refl PEmpty).symm
    (MvPolynomial.C _) = MvPolynomial.C _
  rw [MvPolynomial.rename_C]


variable [IsIntegral E.D]

/-- Every original normal/Cartier polynomial row in the actual twice-refined
presentation evaluates in the ORIGINAL ambient ring to its SAME equation.
The inverse rows remain genuine localization relations, not assumptions. -/
def actualHorizontalDoublePrincipal_relation_eval (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (i : Fin C.dimension) := by
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  letI := ResidueJacobianCoordinates.ambientAlgebra C Z.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
  letI := ((E.ι ≫ C.embedding).app Z.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      (actualAmbientToDivisorSections C E Z.1).commutes r |>.symm)
  let Q := actualHorizontalLCIQuotientPresentation C E k Z hV hj
  let P := actualAmbientDoublePrincipalPresentation C k.2.1 f g
  have h := emptyComp_aeval_relation Q P i
  rw [show Q.relation i = _ from actualHorizontalLCIQuotient_relation C E k Z hV hj i] at h
  simp only [MvPolynomial.isEmptyAlgEquiv_apply] at h
  exact h


/-- Differentiating the SAME produced polynomial row in the actual ambient
ring gives the universal differential of its SAME original normal/Cartier
section. These exact rows feed the inverse-block Jacobian comparison. -/
def actualHorizontalDoublePrincipal_relation_differential (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (i : Fin C.dimension) := by
  classical
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  letI := ResidueJacobianCoordinates.ambientAlgebra C Z.1
  have h := actualHorizontalDoublePrincipal_relation_eval C E k f g hV hj i
  have hd := congrArg (KaehlerDifferential.D (𝓞 K)
    Γ(space (𝓞 K) C.dimension,Z.1)) h
  rw [originalPolynomial_differential] at hd
  exact hd


/-- The original coordinate columns in the twice-refined presentation are
EXACT restrictions of the original PN coordinates. -/
theorem actualAmbientDoublePrincipal_val_coordinate (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (j : {j : Fin (C.dimension + 1) // j ≠ a}) :
    letI := ResidueJacobianCoordinates.ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
    (actualAmbientDoublePrincipalPresentation C a f g).val (Sum.inr (Sum.inr j)) =
      (space (𝓞 K) C.dimension).presheaf.map
        (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le g)).op
          ((space (𝓞 K) C.dimension).presheaf.map
            (homOfLE ((space (𝓞 K) C.dimension).basicOpen_le f)).op
              (coordinateSection (𝓞 K) C.dimension a j.val)) := by
  letI := ResidueJacobianCoordinates.ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  simp only [actualAmbientDoublePrincipalPresentation,actualAmbientPrincipalPresentation,
    Algebra.Presentation.toGenerators_comp,Algebra.Generators.comp_val,
    Sum.elim_inr,Function.comp_apply,actualAmbientStandardPresentation_val]
  rfl


/-- Universal differential chain rule for EVERY row of the SAME actual
horizontal presentation,including both genuine inverse relations. -/
def actualHorizontalDoublePrincipal_fullRelation_differential (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (r : Fin C.dimension ⊕ (Unit ⊕ (Unit ⊕ PEmpty))) := by
  classical
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  letI := ResidueJacobianCoordinates.ambientAlgebra C Z.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
  letI := ((E.ι ≫ C.embedding).app Z.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      (actualAmbientToDivisorSections C E Z.1).commutes x |>.symm)
  let Q := actualHorizontalLCIQuotientPresentation C E k Z hV hj
  let P := actualAmbientDoublePrincipalPresentation C k.2.1 f g
  exact originalPolynomial_differential (Sum.elim PEmpty.elim P.val) ((Q.comp P).relation r)

/-- Every genuine inverse relation has ZERO actual ambient differential,
with coefficients in precisely its SAME polynomial partial derivatives. -/
def actualAmbientDoublePrincipal_inverseDifferential
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (r : Unit ⊕ (Unit ⊕ PEmpty)) := by
  classical
  letI := ResidueJacobianCoordinates.ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  let P := actualAmbientDoublePrincipalPresentation C a f g
  have h := congrArg (KaehlerDifferential.D (𝓞 K)
    Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen g))
      (P.aeval_val_relation r)
  rw [originalPolynomial_differential,map_zero] at h
  exact h

end ArithCoh.Faltings.RiemannRochConstruction
