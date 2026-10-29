import FaltingsRRActualResidueInverseJacobian
import FaltingsRRResidueDualityDelta
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Actual original differential-coordinate blocks. Immediate consumer:
unit-triangular elimination of the two genuine inverse relations in the
SAME polynomial Jacobian,then SAME original residue trace-dual determinant. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates
/-- Private row-coordinate determinant elimination,used below only for the
original arithmetic chart. The coordinate change is unit triangular. -/
private theorem determinant_of_coordinateBlocks {R m n x : Type}
    [CommRing R] [Fintype m] [Fintype n] [Fintype x]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m x R) (G : Matrix n x R) (V : Matrix x m R)
    (N : Matrix m m R) (U : Matrix n m R) (e : m ⊕ n ≃ x)
    (hV : V.submatrix e id = Matrix.fromRows 1 U)
    (hH : H * V = N) (hG : G * V = 0) :
    ((Matrix.fromRows H G).submatrix id e).det = N.det *
      (((Matrix.fromRows H G).submatrix id e).toBlocks₂₂).det := by
  let M := (Matrix.fromRows H G).submatrix id e
  have hm : M * Matrix.fromRows (1 : Matrix m m R) U = Matrix.fromRows N 0 := by
    rw [←hV]
    change (Matrix.fromRows H G).submatrix id e * V.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,Matrix.fromRows_mul,hH,hG]
    rfl
  have hb := hm
  rw [←Matrix.fromBlocks_toBlocks M,Matrix.fromBlocks_mul_fromRows] at hb
  simp only [Matrix.mul_one] at hb
  have hN := congrArg Matrix.toRows₁ hb
  have hz := congrArg Matrix.toRows₂ hb
  simp only [Matrix.toRows₁_fromRows] at hN
  simp only [Matrix.toRows₂_fromRows] at hz
  have hd := congrArg Matrix.det
    (Matrix.fromBlocks_multiply M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
      (1 : Matrix m m R) 0 U (1 : Matrix n n R))
  simp only [Matrix.mul_one,Matrix.mul_zero,zero_add,hz] at hd
  rw [Matrix.fromBlocks_toBlocks,Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,Matrix.det_one,one_mul,mul_one,Matrix.det_fromBlocks_zero₂₁,hN] at hd
  exact hd

private theorem zeroGeneratorComp_gradient {R U T ι σ τ : Type}
    [CommRing R] [CommRing U] [CommRing T]
    [Algebra R U] [Algebra U T] [Algebra R T] [IsScalarTower R U T]
    (P : Algebra.Presentation R U ι τ) (Q : Algebra.Presentation U T PEmpty σ)
    (e : σ ⊕ τ → PEmpty ⊕ ι) (e' : σ ⊕ τ → ι)
    (he : ∀ j, e j = Sum.inr (e' j)) :
    (fun r j => MvPolynomial.aeval (R := R) (Sum.elim PEmpty.elim P.val)
      (MvPolynomial.pderiv (e j) ((Q.comp P).relation r))) =
    (Matrix.fromRows
      (fun r j => MvPolynomial.aeval (R := R) (Sum.elim PEmpty.elim P.val)
        (MvPolynomial.pderiv (Sum.inr j) ((Q.comp P).relation (Sum.inl r))))
      (fun r j => MvPolynomial.aeval (R := R) P.val
        (MvPolynomial.pderiv j (P.relation r)))).submatrix id e' := by
  ext r j
  cases r with
  | inl r => rw [he j]; rfl
  | inr r =>
    change MvPolynomial.aeval (R := R) (Sum.elim PEmpty.elim P.val)
      (MvPolynomial.pderiv (e j) ((Q.comp P).relation (Sum.inr r))) = _
    rw [Algebra.Presentation.comp_relation_inr,he j,
      MvPolynomial.pderiv_rename Sum.inr_injective,MvPolynomial.aeval_rename]
    rfl

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The surviving polynomial coordinate differential block is EXACTLY the
identity in the actual original arithmetic ambient differential basis. -/
def actualAmbientDoublePrincipal_coordinateDifferential
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (i : Fin C.dimension) := by
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension a :=
    ((space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((space (𝓞 K) C.dimension).basicOpen_le f)
  letI := ambientAlgebra C Z.1
  let P := actualAmbientDoublePrincipalPresentation.{0} C a f g
  let b := ambientDifferentialBasis C Z.2 a ha
  have hv : P.val (Sum.inr (Sum.inr (finSuccAboveEquiv a i))) =
      resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i)) := by
    have h := actualAmbientDoublePrincipal_val_coordinate.{0} C a f g (finSuccAboveEquiv a i)
    change P.val (Sum.inr (Sum.inr (finSuccAboveEquiv a i))) =
      resO ((space (𝓞 K) C.dimension).basicOpen_le g)
        (resO ((space (𝓞 K) C.dimension).basicOpen_le f)
          (coordinateSection (𝓞 K) C.dimension a (a.succAbove i))) at h
    simpa only [resO_resO] using h
  have hb : KaehlerDifferential.D (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      (P.val (Sum.inr (Sum.inr (finSuccAboveEquiv a i)))) = b i := by
    rw [hv]
    exact (ambientDifferentialBasis_apply C Z.2 a ha i).symm
  have h := congrArg b.repr hb
  rw [Module.Basis.repr_self] at h
  exact h


/-- The two actual inverse-gradient rows annihilate the SAME ambient
coordinate differential matrix. This exact zero block permits triangular
elimination over the original ambient section ring. -/
def actualAmbientDoublePrincipal_inverseGradient_zero
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) := by
  classical
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension a).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension a :=
    ((space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((space (𝓞 K) C.dimension).basicOpen_le f)
  letI := ambientAlgebra C Z.1
  let P := actualAmbientDoublePrincipalPresentation.{0} C a f g
  let b := ambientDifferentialBasis C Z.2 a ha
  let G : Matrix (Unit ⊕ (Unit ⊕ PEmpty))
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}))
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r j => MvPolynomial.aeval P.val (MvPolynomial.pderiv j (P.relation r))
  let V : Matrix (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ a}))
      (Fin C.dimension) Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun j i => b.repr (KaehlerDifferential.D (𝓞 K) _ (P.val j)) i
  have H : G * V = 0 := by
    ext r i
    have h := actualAmbientDoublePrincipal_inverseDifferential C a f g r
    have hr := congrArg (fun ω => b.repr ω i) h
    simp only [map_sum,map_smul,Finsupp.coe_finset_sum,Finset.sum_apply,
      Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,map_zero,Finsupp.coe_zero,Pi.zero_apply] at hr
    exact hr
  exact H


private theorem evaluatedInverseGradient_det {R U ι σ : Type}
    [CommRing R] [CommRing U] [Algebra R U]
    [Fintype σ] [DecidableEq σ] (P : Algebra.PreSubmersivePresentation R U ι σ) :
    Matrix.det (fun (r j : σ) => MvPolynomial.aeval (R := R) P.val
      (MvPolynomial.pderiv (P.map j) (P.relation r))) = P.jacobian := by
  let M : Matrix σ σ U := fun r j =>
    MvPolynomial.aeval (R := R) P.val (MvPolynomial.pderiv (P.map j) (P.relation r))
  have hm : M = ((P.jacobiMatrix.map (MvPolynomial.aeval (R := R) P.val))).transpose := by
    ext r j
    exact congrArg (MvPolynomial.aeval (R := R) P.val)
      (Algebra.PreSubmersivePresentation.jacobiMatrix_apply P j r).symm
  change M.det = _
  rw [hm,Matrix.det_transpose]
  have hmap : (P.jacobiMatrix.map (MvPolynomial.aeval (R := R) P.val)).det =
      MvPolynomial.aeval (R := R) P.val P.jacobiMatrix.det :=
    (RingHom.map_det (MvPolynomial.aeval (R := R) P.val).toRingHom P.jacobiMatrix).symm
  rw [hmap,Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  rw [Algebra.Generators.algebraMap_apply]

/-- The actual inverse-gradient square determinant is EXACTLY the already
normalized original inverse Jacobian,including its native choice of lifts. -/
def actualAmbientDoublePrincipal_inverseGradientDeterminant
    (a : Fin (C.dimension + 1))
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension a))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f)) :=
  letI := ambientAlgebra C ((space (𝓞 K) C.dimension).basicOpen g)
  evaluatedInverseGradient_det (actualAmbientDoublePrincipalPrePresentation.{0} C a f g)

open ArithCoh.DRR.Divisor
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Original normal/Cartier gradient rows times SAME ambient differential
coordinates give EXACT original equation differentials,in the native basis. -/
def actualHorizontalDoublePrincipal_normalGradient_coordinates
    (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1) := by
  classical
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1 :=
    ((space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((space (𝓞 K) C.dimension).basicOpen_le f)
  letI := ambientAlgebra C Z.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
  letI := ((E.ι ≫ C.embedding).app Z.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      (actualAmbientToDivisorSections C E Z.1).commutes x |>.symm)
  let P := actualAmbientDoublePrincipalPresentation.{0} C k.2.1 f g
  let Q := actualHorizontalLCIQuotientPresentation.{0} C E k Z hV hj
  let b := ambientDifferentialBasis C Z.2 k.2.1 ha
  let v := Sum.elim PEmpty.elim P.val
  let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
  let gs := (C.regularImmersion.equations k.1).map ρ ++
    [actualResidueAmbientEquation C E k Z hV]
  let G : Matrix (Fin C.dimension)
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r j => MvPolynomial.aeval v
      (MvPolynomial.pderiv (Sum.inr j) ((Q.comp P).relation (Sum.inl r)))
  let V : Matrix (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      (Fin C.dimension) Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun j i => b.repr (KaehlerDifferential.D (𝓞 K) _ (P.val j)) i
  let N : Matrix (Fin C.dimension) (Fin C.dimension)
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r i => b.repr (KaehlerDifferential.D (𝓞 K) _
      (gs.get (finCongr
        (actualHorizontalResidueJacobian_LCIEquations C E k Z hV hj).2.2.symm r))) i
  have H : G * V = N := by
    ext r i
    have h := actualHorizontalDoublePrincipal_relation_differential C E k f g hV hj r
    have hr := congrArg (fun ω => b.repr ω i) h
    simp only [map_sum,map_smul,Finsupp.coe_finset_sum,Finset.sum_apply,
      Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,MvPolynomial.eval_C] at hr
    simpa only [Matrix.mul_apply,G,V,N,Fintype.sum_sum_type,Fintype.sum_empty,
      zero_add,Sum.elim_inr] using hr
  exact H


/-- Actual unit-triangular elimination in the ORIGINAL ambient ring.
The SAME original equation differential determinant is multiplied only by
the original inverse block determinant; no block identity is supplied. -/
def actualHorizontalDoublePrincipal_gradientDeterminant
    (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1) := by
  classical
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen g,
      ((standardOpen_isAffine (𝓞 K) C.dimension k.2.1).basicOpen f).basicOpen g⟩
  let ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1 :=
    ((space (𝓞 K) C.dimension).basicOpen_le g).trans
      ((space (𝓞 K) C.dimension).basicOpen_le f)
  letI := ambientAlgebra C Z.1
  letI := (E.ι ≫ C.f).sectionsAlgebra ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1)
  letI := ((E.ι ≫ C.embedding).app Z.1).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) Γ(space (𝓞 K) C.dimension,Z.1)
      Γ(E.D,(E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      (actualAmbientToDivisorSections C E Z.1).commutes x |>.symm)
  let P := actualAmbientDoublePrincipalPresentation.{0} C k.2.1 f g
  let Q := actualHorizontalLCIQuotientPresentation.{0} C E k Z hV hj
  let b := ambientDifferentialBasis C Z.2 k.2.1 ha
  let v := Sum.elim PEmpty.elim P.val
  let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
  let gs := (C.regularImmersion.equations k.1).map ρ ++
    [actualResidueAmbientEquation C E k Z hV]
  let G : Matrix (Fin C.dimension)
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r j => MvPolynomial.aeval v
      (MvPolynomial.pderiv (Sum.inr j) ((Q.comp P).relation (Sum.inl r)))
  let V : Matrix (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      (Fin C.dimension) Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun j i => b.repr (KaehlerDifferential.D (𝓞 K) _ (P.val j)) i
  let N : Matrix (Fin C.dimension) (Fin C.dimension)
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r i => b.repr (KaehlerDifferential.D (𝓞 K) _
      (gs.get (finCongr
        (actualHorizontalResidueJacobian_LCIEquations C E k Z hV hj).2.2.symm r))) i
  let I : Matrix (Unit ⊕ (Unit ⊕ PEmpty))
      (Unit ⊕ (Unit ⊕ {j : Fin (C.dimension + 1) // j ≠ k.2.1}))
      Γ(space (𝓞 K) C.dimension,Z.1) :=
    fun r j => MvPolynomial.aeval P.val (MvPolynomial.pderiv j (P.relation r))
  let e := (actualHorizontalDoublePrincipalLCIIndexEquiv.{0,0} C k).trans
    (Equiv.emptySum PEmpty _)
  let U := V.submatrix (fun r => e (Sum.inr r)) id
  have he (i : Fin C.dimension) : e (Sum.inl i) =
      Sum.inr (Sum.inr (finSuccAboveEquiv k.2.1 i)) := rfl
  have hVcoord : V.submatrix e id = Matrix.fromRows 1 U := by
    ext r i
    cases r with
    | inl r =>
      have h := congrArg (fun c => c i)
        (actualAmbientDoublePrincipal_coordinateDifferential C k.2.1 f g r)
      simpa only [Matrix.submatrix_apply,he,Matrix.fromRows_apply_inl,
        Matrix.one_apply,Finsupp.single_apply] using h
    | inr r => rfl
  have hN : G * V = N :=
    actualHorizontalDoublePrincipal_normalGradient_coordinates C E k f g hV hj
  have hI : I * V = 0 := actualAmbientDoublePrincipal_inverseGradient_zero C k.2.1 f g
  let S := actualAmbientDoublePrincipalPrePresentation.{0} C k.2.1 f g
  have heI (r : Unit ⊕ (Unit ⊕ PEmpty)) : e (Sum.inr r) = S.map r := by
    rcases r with r | (r | r)
    · cases r; rfl
    · cases r; rfl
    · exact r.elim
  have hD : (((Matrix.fromRows G I).submatrix id e).toBlocks₂₂).det = S.jacobian := by
    have hm : ((Matrix.fromRows G I).submatrix id e).toBlocks₂₂ =
        (fun r j => MvPolynomial.aeval S.val (MvPolynomial.pderiv (S.map j) (S.relation r))) := by
      ext r j
      change MvPolynomial.aeval P.val (MvPolynomial.pderiv (e (Sum.inr j)) (P.relation r)) = _
      rw [heI]
      rfl
    rw [hm]
    exact actualAmbientDoublePrincipal_inverseGradientDeterminant C k.2.1 f g
  have h := determinant_of_coordinateBlocks G I V N U e hVcoord hN hI
  rw [hD] at h
  let efull := actualHorizontalDoublePrincipalLCIIndexEquiv.{0,0} C k
  have hefull (j) : efull j = Sum.inr (e j) :=
    ((Equiv.emptySum PEmpty _).symm_apply_apply (efull j)).symm
  let J := ArithCoh.Faltings.ResidueDuality.jacobianMatrix (Q.comp P).relation efull
  have hmat : J.map (MvPolynomial.aeval (R := 𝓞 K) v) =
      (Matrix.fromRows G I).submatrix id e :=
    zeroGeneratorComp_gradient P Q efull e hefull
  have hmapped : MvPolynomial.aeval (R := 𝓞 K) v J.det =
      (J.map (MvPolynomial.aeval (R := 𝓞 K) v)).det :=
    RingHom.map_det (MvPolynomial.aeval (R := 𝓞 K) v).toRingHom J
  exact hmapped.trans ((congrArg Matrix.det hmat).trans h)

end ArithCoh.Faltings.RiemannRochConstruction
