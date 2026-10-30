import FaltingsRRActualResidueAmbientMap
import FaltingsRRActualLocalJacobianResidue
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! The actual arithmetic-surface cotangent calculation for the nonzero
original residue Jacobian. Only the original ambient ring, finite horizontal
divisor and its genuine generic field occur. Immediate final consumer is the
minimal finite residue norm in actualRRHorizontalConstant_canonical_restriction. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TensorProduct
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
local notation "P" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "R" => Γ(P,V.1)
local notation "U" => (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
local notation "S" => Γ(E.D,U)
local notation "L" => primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
local notation "φ" => ((E.ι ≫ C.embedding).app V.1).hom
local notation "I" => RingHom.ker φ
local instance residueCotangentClosed : IsClosedImmersion C.embedding := C.closed
local instance residueCotangentArithmetic : Algebra (𝓞 K) R :=
  (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra V.1
local instance residueCotangentCoordinate : Algebra (𝓞 K) Γ(E.D,⊤) :=
  coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance residueCotangentField : Field L := primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance residueCotangentQuotient : Algebra R S := (φ).toAlgebra
local instance residueCotangentQuotientArithmetic : Algebra (𝓞 K) S :=
  ((φ).comp (algebraMap (𝓞 K) R)).toAlgebra
local instance residueCotangentArithmeticTower : IsScalarTower (𝓞 K) R S :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance residueCotangentGeneric : Algebra S L := (actualHorizontalOpenToGeneric C E U).toAlgebra
local instance residueCotangentAmbientGeneric : Algebra R L :=
  (actualHorizontalAmbientToGeneric C E V.1).toAlgebra
local instance residueCotangentAmbientTower : IsScalarTower R S L :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance residueCotangentGenericArithmeticTower : IsScalarTower (𝓞 K) S L := by
  apply IsScalarTower.of_algebraMap_eq'
  ext a
  exact (actualHorizontalAmbientToGeneric C E V.1).commutes a |>.symm

private def actualCotangentSourceEquiv : (R ⧸ I) ≃+* S :=
  RingHom.quotientKerEquivOfSurjective ((E.ι ≫ C.embedding).app_surjective V.1 V.2)

local instance residueCotangentSourceModule : Module S (I).Cotangent :=
  Module.compHom (I).Cotangent (actualCotangentSourceEquiv C E V).symm.toRingHom

private theorem actualCotangentSourceEquiv_symm_app (r : R) :
    (actualCotangentSourceEquiv C E V).symm (φ r) = Ideal.Quotient.mk I r := by
  apply (actualCotangentSourceEquiv C E V).symm_apply_eq.mpr
  exact (RingHom.quotientKerEquivOfSurjective_apply_mk _ _).symm

local instance residueCotangentSourceTower : IsScalarTower R S (I).Cotangent := by
  constructor
  intro r s x
  change (actualCotangentSourceEquiv C E V).symm (φ r * s) • x =
    r • ((actualCotangentSourceEquiv C E V).symm s • x)
  rw [map_mul]
  rw [actualCotangentSourceEquiv_symm_app C E V r, ← algebraMap_smul (R ⧸ I) r]
  exact mul_smul (Ideal.Quotient.mk I r) ((actualCotangentSourceEquiv C E V).symm s) x

private def actualCotangentRelation : (I).Cotangent →ₗ[S]
    S ⊗[R] KaehlerDifferential (𝓞 K) R where
  toFun := KaehlerDifferential.kerCotangentToTensor (𝓞 K) R S
  map_add' := map_add _
  map_smul' s x := by
    obtain ⟨r,rfl⟩ := (E.ι ≫ C.embedding).app_surjective V.1 V.2 s
    change (KaehlerDifferential.kerCotangentToTensor (𝓞 K) R S)
      ((algebraMap R S r) • x) = (algebraMap R S r) • _
    rw [algebraMap_smul, algebraMap_smul]
    exact (KaehlerDifferential.kerCotangentToTensor (𝓞 K) R S).map_smul r x

private theorem actualCotangentRelation_exact :
    Function.Exact (actualCotangentRelation C E V)
      (KaehlerDifferential.mapBaseChange (𝓞 K) R S) :=
  KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange (𝓞 K) R S
    ((E.ι ≫ C.embedding).app_surjective V.1 V.2)

local instance residueCotangentFractions : IsFractionRing S L :=
  actualHorizontalOpenToGeneric_isFractionRing C E U (V.2.preimage (E.ι ≫ C.embedding))
local instance residueCotangentEtale : Algebra.FormallyEtale S L :=
  Algebra.FormallyEtale.of_isLocalization (S⁰)
local instance residueCotangentDifferentialsZero : Subsingleton (KaehlerDifferential (𝓞 K) L) :=
  actualHorizontalGenericDifferentials_subsingleton C E

private def actualGenericCotangentRelation : L ⊗[S] (I).Cotangent →ₗ[L]
    L ⊗[R] KaehlerDifferential (𝓞 K) R :=
  (AlgebraTensorModule.cancelBaseChange R S L L (KaehlerDifferential (𝓞 K) R)).toLinearMap.comp
    ((actualCotangentRelation C E V).baseChange L)

private theorem actualGenericCotangentRelation_surjective :
    Function.Surjective (actualGenericCotangentRelation C E V) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale (𝓞 K) S L
  letI : Subsingleton (L ⊗[S] KaehlerDifferential (𝓞 K) S) := e.injective.subsingleton
  have hex := lTensor_exact L (actualCotangentRelation_exact C E V)
    (KaehlerDifferential.mapBaseChange_surjective (𝓞 K) R S
      ((E.ι ≫ C.embedding).app_surjective V.1 V.2))
  have hs : Function.Surjective ((actualCotangentRelation C E V).baseChange L) := by
    intro y
    exact (hex y).mp (Subsingleton.elim _ _)
  exact (AlgebraTensorModule.cancelBaseChange R S L L
    (KaehlerDifferential (𝓞 K) R)).surjective.comp hs

variable (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)

private def actualCompleteEquations : Fin C.dimension → R :=
  Matrix.vecCons (actualResidueAmbientEquation C E k V hV)
    (ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C k.1 hj) ∘
      finCongr C.codimension_add_one.symm

private theorem actualCompleteEquations_kernel :
    Ideal.span (Set.range (actualCompleteEquations C E V k hV hj)) = I := by
  have hc := ResidueJacobianCoordinates.residueAtlasEquationFamilyOn_ideal C k.1 V.2 hj
  have hg := actualResidue_refinedAmbientEquations C k.1 V hj
  have hall := (actualHorizontalResidueJacobian_LCIEquations C E k V hV hj).2.1
  rw [Ideal.ofList_append, Ideal.ofList_singleton, hg.2] at hall
  unfold actualCompleteEquations
  rw [EquivLike.range_comp, Matrix.range_cons, Ideal.span_union, hc]
  exact (sup_comm _ _).trans hall

private def actualCompleteEquationInKernel (i : Fin C.dimension) : I :=
  ⟨actualCompleteEquations C E V k hV hj i, by
    rw [← actualCompleteEquations_kernel C E V k hV hj]
    exact Ideal.subset_span (Set.mem_range_self i)⟩

private theorem actualCompleteEquationInKernel_span :
    Submodule.span R (Set.range (actualCompleteEquationInKernel C E V k hV hj)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (I).subtype) Subtype.val_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  exact actualCompleteEquations_kernel C E V k hV hj

private def actualGenericCotangentCoefficient : (I).Cotangent →ₗ[R]
    L ⊗[R] KaehlerDifferential (𝓞 K) R :=
  (actualGenericCotangentRelation C E V).restrictScalars R ∘ₗ
    (TensorProduct.mk S L (I).Cotangent (1 : L)).restrictScalars R

private theorem actualGenericCotangentCoefficient_equation (i : Fin C.dimension) :
    actualGenericCotangentCoefficient C E V
      ((I).toCotangent (actualCompleteEquationInKernel C E V k hV hj i)) =
      (1 : L) ⊗ₜ[R] KaehlerDifferential.D (𝓞 K) R
        (actualCompleteEquations C E V k hV hj i) := by
  change AlgebraTensorModule.cancelBaseChange R S L L _
    ((1 : L) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] KaehlerDifferential.D (𝓞 K) R
      (actualCompleteEquations C E V k hV hj i))) = _
  rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

private theorem actualCompleteDifferentials_span :
    Submodule.span L (Set.range (fun i : Fin C.dimension =>
      (1 : L) ⊗ₜ[R] KaehlerDifferential.D (𝓞 K) R
        (actualCompleteEquations C E V k hV hj i))) = ⊤ := by
  let W := Submodule.span L (Set.range (fun i : Fin C.dimension =>
    (1 : L) ⊗ₜ[R] KaehlerDifferential.D (𝓞 K) R
      (actualCompleteEquations C E V k hV hj i)))
  let G := (actualGenericCotangentCoefficient C E V).comp (I).toCotangent
  have hle : Submodule.span R (Set.range (actualCompleteEquationInKernel C E V k hV hj)) ≤
      (W.restrictScalars R).comap G := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    change actualGenericCotangentCoefficient C E V
      ((I).toCotangent (actualCompleteEquationInKernel C E V k hV hj i)) ∈ W
    rw [actualGenericCotangentCoefficient_equation]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [actualCompleteEquationInKernel_span] at hle
  have hcoeff : ∀ x : (I).Cotangent, actualGenericCotangentCoefficient C E V x ∈ W := by
    intro x
    obtain ⟨t,rfl⟩ := Ideal.toCotangent_surjective I x
    exact hle (Submodule.mem_top : t ∈ (⊤ : Submodule R I))
  apply top_unique
  intro w hw
  clear hw
  obtain ⟨z,rfl⟩ := actualGenericCotangentRelation_surjective C E V w
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using W.zero_mem
  | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
  | tmul a x =>
    have ht : a ⊗ₜ[S] x = a • ((1 : L) ⊗ₜ[S] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul]
    exact W.smul_mem a (hcoeff x)

/-- Nonvanishing of the SAME actual horizontal residue Jacobian, derived
from the actual arithmetic-surface LCI kernel and the separable original
horizontal generic field. No Jacobian, trace-dual or residue interface is input. -/
theorem actualHorizontalRationalResidueJacobian_ne_zero
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1) :
    actualHorizontalRationalResidueJacobian C E k V hV hj ha ≠ 0 := by
  classical
  let b := ResidueJacobianCoordinates.ambientDifferentialBasis C V.2 k.2.1 ha
  let bL := b.baseChange L
  let v := fun i : Fin C.dimension => (1 : L) ⊗ₜ[R]
    KaehlerDifferential.D (𝓞 K) R (actualCompleteEquations C E V k hV hj i)
  letI := Module.Finite.of_basis bL
  have hspan : Submodule.span L (Set.range v) = ⊤ :=
    actualCompleteDifferentials_span C E V k hV hj
  have hcard : Fintype.card (Fin C.dimension) =
      Module.finrank L (L ⊗[R] KaehlerDifferential (𝓞 K) R) :=
    (Module.finrank_eq_card_basis bL).symm
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  have hdet : bL.det v ≠ 0 := ((bL.is_basis_iff_det).mp ⟨hli,hspan⟩).ne_zero
  have hv : (fun i : Fin C.dimension => KaehlerDifferential.D (𝓞 K) R
      (actualCompleteEquations C E V k hV hj i)) =
      actualHorizontalResidueDifferentialRows C E k V hV hj := by
    funext i
    unfold actualCompleteEquations actualHorizontalResidueDifferentialRows
    simp only [Function.comp_apply]
    generalize finCongr C.codimension_add_one.symm i = r
    exact Fin.cases rfl (fun _ => rfl) r
  have htransfer : bL.det v = algebraMap R L
      (b.det (actualHorizontalResidueDifferentialRows C E k V hV hj)) := by
    rw [← hv]
    change (b.baseChange L).det _ = _
    rw [Module.Basis.det_apply,Module.Basis.det_apply,RingHom.map_det]
    congr 1
    ext i j
    change (b.baseChange L).repr ((1 : L) ⊗ₜ[R]
      KaehlerDifferential.D (𝓞 K) R (actualCompleteEquations C E V k hV hj j)) i =
      algebraMap R L (b.repr (KaehlerDifferential.D (𝓞 K) R
        (actualCompleteEquations C E V k hV hj j)) i)
    rw [Module.Basis.baseChange_repr_tmul]
    simp only [Algebra.smul_def,mul_one]
  have hvalue : actualHorizontalRationalResidueJacobian C E k V hV hj ha =
      (-1 : L) ^ k.2.1.val * algebraMap R L
        (b.det (actualHorizontalResidueDifferentialRows C E k V hV hj)) := by
    unfold actualHorizontalRationalResidueJacobian
    rw [actualHorizontalResidueJacobian_eq_signed_det]
    change algebraMap R L ((-1 : R) ^ k.2.1.val *
      b.det (actualHorizontalResidueDifferentialRows C E k V hV hj)) = _
    rw [map_mul,map_pow,map_neg,map_one]
  rw [hvalue,←htransfer]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet

/-- The actual local residue coefficient identity, with nonvanishing now
produced from the original arithmetic surface rather than supplied. -/
theorem actualHorizontalLocalJacobianResidue_mul_actual
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (s : Γ(actualHorizontalResidueRestriction C E, U)) :
    actualHorizontalRationalResidueJacobian C E k V hV hj ha *
      actualHorizontalLocalJacobianResidue C E k V hV hj ha s =
      actualHorizontalResidueGenericCoefficientOn C E k U
        (by intro z hz; exact hV hz) s :=
  actualHorizontalLocalJacobianResidue_mul C E k V hV hj ha
    (actualHorizontalRationalResidueJacobian_ne_zero C E V k hV hj ha) s

/-- The actual local Jacobian residue formula is faithful on the SAME
original restricted line sections. No residue-duality identification is input. -/
theorem actualHorizontalLocalJacobianResidue_injective
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1) :
    Function.Injective (actualHorizontalLocalJacobianResidue C E k V hV hj ha) := by
  intro s t h
  have hc := congrArg (fun x => actualHorizontalRationalResidueJacobian C E k V hV hj ha * x) h
  dsimp only at hc
  rw [actualHorizontalLocalJacobianResidue_mul_actual C E V k hV hj ha s,
    actualHorizontalLocalJacobianResidue_mul_actual C E V k hV hj ha t] at hc
  unfold actualHorizontalResidueGenericCoefficientOn at hc
  apply ((actualHorizontalResidueRestrictionCoordinates C E k).e U
    (by intro z hz; exact hV hz)).injective
  exact actualHorizontalOpenToGeneric_injective C E U hc

end ArithCoh.Faltings.RiemannRochConstruction
