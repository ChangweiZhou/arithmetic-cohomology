import FaltingsRRActualResidueJacobianBlocks
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin

/-! Original normal-first versus quotient-first residue rows and PN sign.
Immediate consumer: identify the SAME produced polynomial Jacobian ideal
with the original geometric residue Jacobian ideal on arithmetic surfaces. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField MvPolynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
open ResidueJacobianCoordinates

private theorem indexed_ofFn {α : Type} (l : List α) {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.get (finCongr h.symm i)) = l := by
  have H := List.ofFn_congr h l.get
  rw [List.ofFn_get] at H
  exact H.symm

private theorem cast_indexed_get {α : Type} (l : List α) {n : ℕ}
    (h : l.length = n) (i : Fin n) :
    (h ▸ l.get) i = l.get (finCongr h.symm i) := by
  subst n
  rfl

private theorem indexed_map_append {α β : Type} (l : List α) {n : ℕ}
    (hn : l.length = n) (ρ : α → β) (h : β) :
    (fun i : Fin (n + 1) => (l.map ρ ++ [h]).get
      (finCongr (by simp [hn] : (l.map ρ ++ [h]).length = n + 1).symm i)) =
    Fin.snoc (fun i : Fin n => ρ (l.get (finCongr hn.symm i))) h := by
  apply List.ofFn_injective
  rw [indexed_ofFn (l.map ρ ++ [h]) (by simp [hn])]
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]
  rw [List.ofFn_comp',indexed_ofFn l hn]

private theorem alternating_snoc_sign {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (D : AlternatingMap R M R (Fin (n + 1))) (v : Fin n → M) (h : M) :
    D (Fin.snoc v h) = (-1 : R) ^ n * D (Fin.cons h v) := by
  rw [Fin.snoc_eq_cons_rotate]
  change D ((Fin.cons h v) ∘ finRotate (n + 1)) = _
  rw [AlternatingMap.map_perm,sign_finRotate,Units.smul_def]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,Int.cast_pow,Int.cast_neg,
    Int.cast_one,zsmul_eq_mul]

private theorem coordinateRows_det {R M ι : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (v : ι → M) :
    Matrix.det (fun i j => b.repr (v i) j) = b.det v := by
  have hm : (fun i j => b.repr (v i) j : Matrix ι ι R) = (b.toMatrix v).transpose := rfl
  rw [hm,Matrix.det_transpose,Module.Basis.det_apply]

private theorem signedFrameScalar {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (a c N Q : R) (J : S)
    (hN : N = c * Q) (hJ : J = φ (a * Q)) : φ (a * N) = φ c * J := by
  rw [hN,hJ,←map_mul]
  congr 1
  ring

private theorem frameJacobianScalar {S : Type} [CommRing S]
    (a c N U P J : S) (hP : P = N * U) (hN : a * N = c * J) :
    a * P = c * J * U := by
  rw [hP,←mul_assoc,hN]

private theorem zeroComp_aeval {R U T ι σ τ : Type}
    [CommRing R] [CommRing U] [CommRing T]
    [Algebra R U] [Algebra U T] [Algebra R T] [IsScalarTower R U T]
    (P : Algebra.Presentation R U ι τ) (Q : Algebra.Presentation U T PEmpty σ) :
    MvPolynomial.aeval (R := R) (Q.comp P).val =
      (IsScalarTower.toAlgHom R U T).comp
        (MvPolynomial.aeval (R := R) (Sum.elim PEmpty.elim P.val)) := by
  ext j
  cases j with
  | inl j => exact j.elim
  | inr j =>
    simp only [MvPolynomial.aeval_X,Algebra.Presentation.toGenerators_comp,
      Algebra.Generators.comp_val,Sum.elim_inr,Function.comp_apply,
      AlgHom.comp_apply]
    rfl

private theorem signs_frameJacobian_ideal {S : Type} [CommRing S]
    (a c : ℕ) {p j u : S}
    (h : (-1 : S) ^ a * p = (-1 : S) ^ c * j * u) (hu : IsUnit u) :
    Ideal.span ({p} : Set S) = Ideal.span {j} := by
  have ha : IsUnit ((-1 : S) ^ a) := (isUnit_neg_one).pow a
  have hc : IsUnit ((-1 : S) ^ c) := (isUnit_neg_one).pow c
  calc
    Ideal.span ({p} : Set S) = Ideal.span {(-1 : S) ^ a * p} :=
      (Ideal.span_singleton_mul_left_unit ha p).symm
    _ = Ideal.span {(-1 : S) ^ c * j * u} := by rw [h]
    _ = Ideal.span {j} := by
      rw [Ideal.span_singleton_mul_right_unit hu,
        Ideal.span_singleton_mul_left_unit hc]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Actual original normal-first equation differential rows. -/
def actualHorizontalNormalDifferentialRows (k : actualResidueFrameIndex C)
    (Z : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1) :=
  letI := ambientAlgebra C Z.1
  let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
  let gs := (C.regularImmersion.equations k.1).map ρ ++
    [actualResidueAmbientEquation C E k Z hV]
  fun r : Fin C.dimension => KaehlerDifferential.D (𝓞 K) ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))
    (gs.get (finCongr
      (actualHorizontalResidueJacobian_LCIEquations C E k Z hV hj).2.2.symm r))


/-- SAME original normal-first rows are the snoc of original normal
relations with the SAME Cartier differential; all length transports retained. -/
theorem actualHorizontalNormalDifferentialRows_snoc (k : actualResidueFrameIndex C)
    (Z : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1) :
    letI := ambientAlgebra C Z.1
    (fun i : Fin (C.codimension + 1) =>
      actualHorizontalNormalDifferentialRows C E k Z hV hj
        (finCongr C.codimension_add_one i)) =
      Fin.snoc (fun r => KaehlerDifferential.D (𝓞 K) ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))
        (residueAtlasEquationFamilyOn C k.1 hj r))
          (KaehlerDifferential.D (𝓞 K) ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))
            (actualResidueAmbientEquation C E k Z hV)) := by
  letI := ambientAlgebra C Z.1
  let ρ := ((space (𝓞 K) C.dimension).presheaf.map (homOfLE hj).op).hom
  let l := C.regularImmersion.equations k.1
  let h := actualResidueAmbientEquation C E k Z hV
  have hn : l.length = C.codimension := C.regularImmersion.length k.1
  have hl : (l.map ρ ++ [h]).length = C.codimension + 1 := by simp [hn]
  change (KaehlerDifferential.D (𝓞 K) ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))) ∘
    (fun i => (l.map ρ ++ [h]).get (finCongr hl.symm i)) = _
  rw [indexed_map_append l hn ρ h,Fin.comp_snoc]
  congr 1
  funext r
  apply congrArg (KaehlerDifferential.D (𝓞 K)
    ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1)))
  change ρ (l.get (finCongr hn.symm r)) = ρ ((hn ▸ l.get) r)
  rw [cast_indexed_get]


/-- The actual original normal-first determinant differs from the actual
quotient-first residue-row determinant by EXACTLY(-1)^codimension. -/
def actualHorizontalNormalDifferentialRows_det_sign (k : actualResidueFrameIndex C)
    (Z : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1)
    (ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1) := by
  letI := ambientAlgebra C Z.1
  let b := ambientDifferentialBasis C Z.2 k.2.1 ha
  let D := AlternatingMap.domDomCongr (finCongr C.codimension_add_one.symm) b.det
  let v := fun r => KaehlerDifferential.D (𝓞 K)
    ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))
      (residueAtlasEquationFamilyOn C k.1 hj r)
  let h := KaehlerDifferential.D (𝓞 K)
    ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1))
      (actualResidueAmbientEquation C E k Z hV)
  have H := alternating_snoc_sign D v h
  have hrows := actualHorizontalNormalDifferentialRows_snoc C E k Z hV hj
  have hleft : D (Fin.snoc v h) = b.det (actualHorizontalNormalDifferentialRows C E k Z hV hj) := by
    change b.det ((Fin.snoc v h) ∘ finCongr C.codimension_add_one.symm) = _
    congr 1
    funext i
    have hr := congrFun hrows (finCongr C.codimension_add_one.symm i)
    have hc : finCongr C.codimension_add_one (finCongr C.codimension_add_one.symm i) = i := by
      apply Fin.ext
      rfl
    rw [hc] at hr
    exact hr.symm
  have hright : D (Fin.cons h v) =
      b.det (actualHorizontalResidueDifferentialRows C E k Z hV hj) := rfl
  rw [hleft,hright] at H
  exact (coordinateRows_det b (actualHorizontalNormalDifferentialRows C E k Z hV hj)).trans H


/-- The PN frame sign and normal/quotient row sign connect the SAME actual
normal-coordinate determinant to the SAME original geometric residue J. -/
def actualHorizontalNormalJacobian_residue_sign (k : actualResidueFrameIndex C)
    (Z : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ Z.1 ≤ actualResidueFrameOpen C E k)
    (hj : Z.1 ≤ C.regularImmersion.U k.1)
    (ha : Z.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1) := by
  letI := ambientAlgebra C Z.1
  let b := ambientDifferentialBasis C Z.2 k.2.1 ha
  let v := actualHorizontalNormalDifferentialRows C E k Z hV hj
  let N : Matrix (Fin C.dimension) (Fin C.dimension)
      ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1)) := fun r i => b.repr (v r) i
  let Q := b.det (actualHorizontalResidueDifferentialRows C E k Z hV hj)
  let φ := ((E.ι ≫ C.embedding).app Z.1).hom
  have hN : N.det = (-1) ^ C.codimension * Q :=
    actualHorizontalNormalDifferentialRows_det_sign C E k Z hV hj ha
  have hJ : actualHorizontalResidueJacobian C E k Z hV hj ha =
      φ ((-1) ^ k.2.1.val * Q) :=
    actualHorizontalResidueJacobian_eq_signed_det C E k Z hV hj ha
  have h := signedFrameScalar φ ((-1) ^ k.2.1.val) ((-1) ^ C.codimension)
    N.det Q (actualHorizontalResidueJacobian C E k Z hV hj ha) hN hJ
  simp only [map_mul,map_pow,map_neg,map_one] at h
  exact h


variable [IsIntegral E.D]

/-- SAME original polynomial Jacobian versus SAME geometric residue J,
with BOTH exact signs and a PRODUCED genuine inverse-block unit. No
Jacobian/nondegeneracy/frame-scalar/duality interface is supplied. -/
def actualHorizontalPolynomialJacobian_residue_sign
    (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1) := by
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
  let v := Sum.elim PEmpty.elim P.val
  let efull := actualHorizontalDoublePrincipalLCIIndexEquiv.{0,0} C k
  let J := ArithCoh.Faltings.ResidueDuality.jacobianMatrix (Q.comp P).relation efull
  let b := ambientDifferentialBasis C Z.2 k.2.1 ha
  let N : Matrix (Fin C.dimension) (Fin C.dimension)
      ↑((space (𝓞 K) C.dimension).presheaf.obj (op Z.1)) :=
    fun r i => b.repr (actualHorizontalNormalDifferentialRows C E k Z hV hj r) i
  let S := actualAmbientDoublePrincipalPrePresentation.{0} C k.2.1 f g
  let φ := ((E.ι ≫ C.embedding).app Z.1).hom
  have hP : φ (MvPolynomial.aeval (R := 𝓞 K) v J.det) = φ N.det * φ S.jacobian := by
    have h := congrArg φ (actualHorizontalDoublePrincipal_gradientDeterminant C E k f g hV hj)
    simpa only [map_mul] using h
  have hN : (-1) ^ k.2.1.val * φ N.det = (-1) ^ C.codimension *
      actualHorizontalResidueJacobian C E k Z hV hj ha :=
    actualHorizontalNormalJacobian_residue_sign C E k Z hV hj ha
  have h := frameJacobianScalar ((-1) ^ k.2.1.val) ((-1) ^ C.codimension)
    (φ N.det) (φ S.jacobian) (φ (MvPolynomial.aeval (R := 𝓞 K) v J.det))
    (actualHorizontalResidueJacobian C E k Z hV hj ha) hP hN
  have hm := DFunLike.congr_fun (zeroComp_aeval P Q) J.det
  change MvPolynomial.aeval (R := 𝓞 K) (Q.comp P).val J.det =
    φ (MvPolynomial.aeval (R := 𝓞 K) v J.det) at hm
  rw [←hm] at h
  have hu : IsUnit (φ S.jacobian) :=
    (actualAmbientDoublePrincipalPrePresentation_jacobian_isUnit C k.2.1 f g).map φ
  exact And.intro h hu


/-- The produced polynomial Jacobian and SAME original residue Jacobian
generate EXACTLY the same native original horizontal section ideal. -/
def actualHorizontalPolynomialJacobian_residue_ideal
    (k : actualResidueFrameIndex C)
    (f : Γ(space (𝓞 K) C.dimension,standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(space (𝓞 K) C.dimension,(space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (space (𝓞 K) C.dimension).basicOpen g ≤ actualResidueFrameOpen C E k)
    (hj : (space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1) :=
  signs_frameJacobian_ideal k.2.1.val C.codimension
    (actualHorizontalPolynomialJacobian_residue_sign C E k f g hV hj).1
    (actualHorizontalPolynomialJacobian_residue_sign C E k f g hV hj).2

end ArithCoh.Faltings.RiemannRochConstruction
