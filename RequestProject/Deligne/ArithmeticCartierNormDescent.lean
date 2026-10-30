import RequestProject.Deligne.ArithmeticCartierNormBaseChange
import RequestProject.Mumford.LocalDeterminantCoordinates
import Mathlib.RingTheory.LocalProperties.Submodule
import RequestProject.Deligne.IntegralExteriorDeterminant
import RequestProject.Deligne.ArithmeticCartierNormUnit
import Mathlib.RingTheory.PicardGroup

/-! Deligne6.1/7.4 immediate actual receiver: global original native determinant
lattice descent of the SAME Cartier norm map. No metric or final RR inference. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open ArithCoh.Mumford ArithCoh.Mumford.OriginalS6Divisor ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct
namespace ArithCoh.Deligne

section NativeExteriorNormReceiver
variable {R F P Q : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] {n : ℕ}
omit [Module.Projective R P] in
private theorem nativeBasisIdeal_isUnit
    (b : Module.Basis (Fin n) F (F ⊗[R] P)) :
    IsUnit (detIdeal b (canLattice R F P)) :=
  isUnit_detIdeal _ _ (canLattice_fg R F P) (canLattice_span_eq_top R F P)
private def idealTensorMul (I J : Submodule R F) (hI : IsUnit I) (hJ : IsUnit J) :
    I ⊗[R] J ≃ₗ[R] I * J :=
  (TensorProduct.congr
    (LinearEquiv.ofEq I (hI.unit : Submodule R F) hI.unit_spec.symm)
    (LinearEquiv.ofEq J (hJ.unit : Submodule R F) hJ.unit_spec.symm)).trans
    ((Submodule.tensorEquivMul hI.unit hJ.unit).trans
      (LinearEquiv.ofEq _ _ (by
        change (hI.unit : Submodule R F) * (hJ.unit : Submodule R F) = I * J
        rw [hI.unit_spec,hJ.unit_spec])))
omit [IsDomain R] [IsDedekindDomain R] in
private theorem idealTensorMul_coe_tmul (I J : Submodule R F)
    (hI : IsUnit I) (hJ : IsUnit J) (x : I) (y : J) :
    (idealTensorMul I J hI hJ (x ⊗ₜ[R] y) : F) = (x : F) * (y : F) := rfl
private def nativeExteriorTensorToProduct
    (bP : Module.Basis (Fin n) F (F ⊗[R] P))
    (bQ : Module.Basis (Fin n) F (F ⊗[R] Q)) :=
  (TensorProduct.congr (integralExteriorDeterminantEquiv bP)
    (integralExteriorDeterminantEquiv bQ)).trans
    (idealTensorMul _ _ (nativeBasisIdeal_isUnit bP) (nativeBasisIdeal_isUnit bQ))
private theorem nativeExteriorTensorToProduct_tmul
    (bP : Module.Basis (Fin n) F (F ⊗[R] P))
    (bQ : Module.Basis (Fin n) F (F ⊗[R] Q))
    (x : ⋀[R]^n P) (y : ⋀[R]^n Q) :
    (nativeExteriorTensorToProduct bP bQ (x ⊗ₜ[R] y) : F) =
      integralExteriorCoordinate bP x * integralExteriorCoordinate bQ y := by
  simp only [nativeExteriorTensorToProduct,LinearEquiv.trans_apply,
    TensorProduct.congr_tmul,idealTensorMul_coe_tmul,
    integralExteriorDeterminantEquiv_coe]
end NativeExteriorNormReceiver

section ExteriorReceiverData
variable {R U V A B : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
private structure NativeExteriorNormData (f : A ≃ₗ[R] B) where
  sourceEquiv : U ≃ₗ[R] A
  targetEquiv : V ≃ₗ[R] B
  equiv : U ≃ₗ[R] V
  square : ∀ x, targetEquiv (equiv x) = f (sourceEquiv x)
private def nativeExteriorReceiverMake (f : A ≃ₗ[R] B)
    (eS : U ≃ₗ[R] A) (eT : V ≃ₗ[R] B) : NativeExteriorNormData (U := U) (V := V) f where
  sourceEquiv := eS
  targetEquiv := eT
  equiv := eS.trans (f.trans eT.symm)
  square x := eT.apply_symm_apply (f (eS x))
private def nativeExteriorDataPrecompose {W : Type*} [AddCommGroup W] [Module R W]
    {f : A ≃ₗ[R] B} (d : NativeExteriorNormData (U := U) (V := V) f)
    (e : W ≃ₗ[R] U) : NativeExteriorNormData (U := W) (V := V) f where
  sourceEquiv := e.trans d.sourceEquiv
  targetEquiv := d.targetEquiv
  equiv := e.trans d.equiv
  square x := d.square (e x)
end ExteriorReceiverData



section ActualMapFixedReference
variable {R S F M N : Type*} [CommRing R] [CommRing S] [Field F]
  [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
private theorem actualMapFixedReference
    (e : S ⊗[R] M ≃ₗ[S] N) (g : F ⊗[S] N ≃ₗ[F] F ⊗[R] M)
    (hg : ∀ m, g ((1 : F) ⊗ₜ[S] e ((1 : S) ⊗ₜ[R] m)) = (1 : F) ⊗ₜ[R] m)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F (F ⊗[R] M)) :
    detIdeal (b.map g.symm) (canLattice S F N) =
      Submodule.span S (detIdeal b (canLattice R F M) : Set F) := by
  have hb : (b.map g.symm).map g = b := by
    ext i
    simp only [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  have hL := actualGenericMap_maps_localCanonicalLattice e (g.restrictScalars S) hg
  have h := ArithCoh.SerreLambda.detIdeal_map_basis (b.map g.symm) g (canLattice S F N)
  rw [hb] at h
  calc
    detIdeal (b.map g.symm) (canLattice S F N) =
        detIdeal b ((canLattice S F N).map (g.toLinearMap.restrictScalars S)) := h.symm
    _ = detIdeal b (Submodule.span S (canLattice R F M : Set (F ⊗[R] M))) :=
      congrArg (detIdeal b) hL
    _ = Submodule.span S (detIdeal b (canLattice R F M) : Set F) :=
      detIdeal_scalarSpan b _
end ActualMapFixedReference

-- Keep the produced image basis named in determinant coefficients.
-- Its equality with the actual scalar-extension/map basis is proved internally.
section NativeLocalGenerator
variable {R S F H N P : Type*} [CommRing R] [CommRing S] [Field F]
  [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
  [AddCommGroup H] [Module R H] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module F P] {n : ℕ}
omit [Algebra R S] [IsScalarTower R S F] in
private theorem nativeLocalGeneratorAlong
    (g : F ⊗[S] N ≃ₗ[F] F ⊗[R] H) (u : F ⊗[S] N ≃ₗ[F] P)
    (h : F ⊗[R] H ≃ₗ[F] P) (hu : u = g.trans h)
    (b : Module.Basis (Fin n) F P) (c : Module.Basis (Fin n) S N)
    (d : Module.Basis (Fin n) F P) (hd : d = (c.baseChange F).map u)
    (hdet : detIdeal ((b.map h.symm).map g.symm) (canLattice S F N) =
      Submodule.span S (detIdeal (b.map h.symm) (canLattice R F H) : Set F)) :
    Submodule.span S (detIdeal (b.map h.symm) (canLattice R F H) : Set F) =
      Submodule.span S {b.det d} := by
  rw [hd]
  rw [hu,← hdet,detIdeal_canLattice_integralBasis c]
  congr 1

end NativeLocalGenerator


section NativeScalarParents
variable {R B P Q T HP HQ HT : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [AddCommGroup HP] [Module R HP] [AddCommGroup HQ] [Module R HQ]
  [AddCommGroup HT] [Module R HT] {n : ℕ}
private def frameBasisNative (_h : HP ≃ₗ[R] P)
    (b : Module.Basis (Fin n) R B) (e : P ≃ₗ[B] B) := frameBasis b e
private def tensorBasisNative (_hP : HP ≃ₗ[R] P) (_hQ : HQ ≃ₗ[R] Q)
    (_hT : HT ≃ₗ[R] T) (b : Module.Basis (Fin n) R B)
    (μ : P ⊗[B] Q ≃ₗ[B] T) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :=
  (frameBasis b (tensorFrame e f)).map (μ.restrictScalars R)
end NativeScalarParents

section AlongMultiplicationCoordinates
variable {R B P Q T : Type*} [Field R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] [Module.Invertible B Q] {n : ℕ}
omit [IsLocalRing R] [Module.Finite R B] [Module R Q] [IsScalarTower R B Q]
  [Module.Invertible B P] [Module.Invertible B Q] in
private theorem productFrameBasis (b : Module.Basis (Fin n) R B)
    (μ : P ⊗[B] Q ≃ₗ[B] T) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    frameBasis b (μ.symm.trans (tensorFrame e f)) =
      (frameBasis b (tensorFrame e f)).map (μ.restrictScalars R) := by
  ext i
  rfl

private theorem alongMultiplication_coordinate (b : Module.Basis (Fin n) R B)
    (μ : P ⊗[B] Q ≃ₗ[B] T) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (z : (⋀[R]^n T) ⊗[R] (⋀[R]^n B)) :
    tensorDetCoordinate (frameBasis b e) (frameBasis b f)
      (localNormSquareAlongMultiplication b μ z) =
    tensorDetCoordinate ((frameBasis b (tensorFrame e f)).map (μ.restrictScalars R)) b z := by
  change tensorDetCoordinate (frameBasis b e) (frameBasis b f)
    (localFiniteNormSquare b ((TensorProduct.congr
      (exteriorMapEquiv n (μ.symm.restrictScalars R))
      (LinearEquiv.refl R (⋀[R]^n B))) z)) = _
  rw [localFiniteNormSquare_eq b e f,finiteNormSquare_coordinate,← productFrameBasis]
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearEquiv.map_add,hx,hy]
  | tmul x y =>
    simp only [TensorProduct.congr_tmul,LinearEquiv.refl_apply,
      tensorDetCoordinate_tmul,frameCoordinate_transport]

private theorem normBasisCoordinate_symm (b : Module.Basis (Fin n) R B)
    (μ : P ⊗[B] Q ≃ₗ[B] T) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) (x : R) :
    tensorDetCoordinate (frameBasis b e) (frameBasis b f)
      (localNormSquareAlongMultiplication b μ
        ((tensorDetCoordinate ((frameBasis b (tensorFrame e f)).map
          (μ.restrictScalars R)) b).symm x)) = x :=
  (alongMultiplication_coordinate b μ e f _).trans
    ((tensorDetCoordinate ((frameBasis b (tensorFrame e f)).map
      (μ.restrictScalars R)) b).apply_symm_apply x)

-- Build the WHOLE exterior-coordinate triangle with module parents
-- anchored by its actual norm map before geometric specialization.
private theorem normBasisCoordinate_symm_named
    (ν : ((⋀[R]^n T) ⊗[R] (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] (⋀[R]^n Q)))
    (b : Module.Basis (Fin n) R B) (μ : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (rP : Module.Basis (Fin n) R P) (rQ : Module.Basis (Fin n) R Q)
    (rT : Module.Basis (Fin n) R T)
    (hrP : rP = frameBasis b e) (hrQ : rQ = frameBasis b f)
    (hrT : rT = (frameBasis b (tensorFrame e f)).map (μ.restrictScalars R))
    (hν : ν = localNormSquareAlongMultiplication b μ) (x : R) :
    tensorDetCoordinate rP rQ (ν ((tensorDetCoordinate rT b).symm x)) = x := by
  rw [hrP,hrQ,hrT,hν]
  exact normBasisCoordinate_symm b μ e f x

private theorem normBasisDetRelation (b b' : Module.Basis (Fin n) R B)
    (μ : P ⊗[B] Q ≃ₗ[B] T) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (e' : P ≃ₗ[B] B) (f' : Q ≃ₗ[B] B) :
    ((frameBasis b (tensorFrame e f)).map (μ.restrictScalars R)).det
        ((frameBasis b' (tensorFrame e' f')).map (μ.restrictScalars R)) * b.det b' =
      (frameBasis b e).det (frameBasis b' e') * (frameBasis b f).det (frameBasis b' f') := by
  have h := alongMultiplication_coordinate b μ e f
    (detVector ((frameBasis b' (tensorFrame e' f')).map (μ.restrictScalars R)) ⊗ₜ[R] detVector b')
  rw [localNormSquareAlongMultiplication_basis_independent b' b μ,
    localNormSquareAlongMultiplication_generator b' μ e' f'] at h
  simp only [tensorDetCoordinate_tmul,detVector,detCoordinate_wedge] at h
  exact h.symm

variable {HP HQ HT : Type*} [AddCommGroup HP] [Module R HP]
  [AddCommGroup HQ] [Module R HQ] [AddCommGroup HT] [Module R HT]
private theorem normBasisDetRelation_native (hP : HP ≃ₗ[R] P)
    (hQ : HQ ≃ₗ[R] Q) (hT : HT ≃ₗ[R] T)
    (b b' : Module.Basis (Fin n) R B) (μ : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) (e' : P ≃ₗ[B] B) (f' : Q ≃ₗ[B] B) :
    (tensorBasisNative hP hQ hT b μ e f).det
      (tensorBasisNative hP hQ hT b' μ e' f') * b.det b' =
    (frameBasisNative hP b e).det (frameBasisNative hP b' e') *
      (frameBasisNative hQ b f).det (frameBasisNative hQ b' f') :=
  normBasisDetRelation b b' μ e f e' f'

private theorem normBasisDetRelation_transport (hP : HP ≃ₗ[R] P)
    (hQ : HQ ≃ₗ[R] Q) (hT : HT ≃ₗ[R] T)
    (b b' : Module.Basis (Fin n) R B) (μ : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) (e' : P ≃ₗ[B] B) (f' : Q ≃ₗ[B] B)
    (rP : Module.Basis (Fin n) R P) (rQ : Module.Basis (Fin n) R Q)
    (rT : Module.Basis (Fin n) R T)
    (cP : Module.Basis (Fin n) R P) (cQ : Module.Basis (Fin n) R Q)
    (cT : Module.Basis (Fin n) R T)
    (hrP : rP = frameBasisNative hP b e) (hrQ : rQ = frameBasisNative hQ b f)
    (hrT : rT = tensorBasisNative hP hQ hT b μ e f)
    (hcP : cP = frameBasis b' e') (hcQ : cQ = frameBasis b' f')
    (hcT : cT = (frameBasis b' (tensorFrame e' f')).map (μ.restrictScalars R)) :
    rT.det cT * b.det b' = rP.det cP * rQ.det cQ := by
  rw [hrP,hrQ,hrT,hcP,hcQ,hcT]
  exact normBasisDetRelation_native hP hQ hT b b' μ e f e' f'

private theorem normNativeProduct_transport {S : Type*} [CommRing S] [Algebra S R]
    (hP : HP ≃ₗ[R] P)
    (hQ : HQ ≃ₗ[R] Q) (hT : HT ≃ₗ[R] T)
    (b b' : Module.Basis (Fin n) R B) (μ : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) (e' : P ≃ₗ[B] B) (f' : Q ≃ₗ[B] B)
    (rP : Module.Basis (Fin n) R P) (rQ : Module.Basis (Fin n) R Q)
    (rT : Module.Basis (Fin n) R T)
    (cP : Module.Basis (Fin n) R P) (cQ : Module.Basis (Fin n) R Q)
    (cT : Module.Basis (Fin n) R T)
    (hrP : rP = frameBasisNative hP b e) (hrQ : rQ = frameBasisNative hQ b f)
    (hrT : rT = tensorBasisNative hP hQ hT b μ e f)
    (hcP : cP = frameBasis b' e') (hcQ : cQ = frameBasis b' f')
    (hcT : cT = (frameBasis b' (tensorFrame e' f')).map (μ.restrictScalars R))
    {IT IB IL IM : Submodule S R}
    (hIT : IT = Submodule.span S {rT.det cT})
    (hIB : IB = Submodule.span S {b.det b'})
    (hIL : IL = Submodule.span S {rP.det cP})
    (hIM : IM = Submodule.span S {rQ.det cQ}) : IT * IB = IL * IM := by
  rw [hIT,hIB,hIL,hIM]
  simp only [Submodule.span_mul_span,Set.singleton_mul_singleton]
  exact congrArg (fun z : R => Submodule.span S {z})
    (normBasisDetRelation_transport hP hQ hT b b' μ e f e' f'
      rP rQ rT cP cQ cT hrP hrQ hrT hcP hcQ hcT)

end AlongMultiplicationCoordinates
section NativeSpanProduct
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
  [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F]
private theorem spanProduct_tower (I J : Submodule R F) :
    Submodule.span S (I * J : Set F) =
      Submodule.span S (I : Set F) * Submodule.span S (J : Set F) := by
  rw [Submodule.mul_def,Submodule.span_span_of_tower,Submodule.span_mul_span]

end NativeSpanProduct

private theorem scalarProduct_of_equalities {R : Type*} [Mul R]
    {a a' b c c' d d' : R} (ha : a = a') (hc : c = c') (hd : d = d')
    (h : a' * b = c' * d') : a * b = c * d :=
  (congrArg (fun z => z * b) ha).trans
    (h.trans (congrArg₂ (fun x y => x * y) hc hd).symm)

private theorem normProductOfLocalGenerators {R F : Type*}
    [CommRing R] [Field F] [Algebra R F]
    {IT IB IL IM : Submodule R F} {cT cB cL cM : F}
    (hT : IT = Submodule.span R {cT}) (hB : IB = Submodule.span R {cB})
    (hL : IL = Submodule.span R {cL}) (hM : IM = Submodule.span R {cM})
    (hc : cT * cB = cL * cM) : IT * IB = IL * IM := by
  rw [hT,hB,hL,hM]
  simp only [Submodule.span_mul_span,Set.singleton_mul_singleton]
  exact congrArg (fun z : F => Submodule.span R {z}) hc

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
private local instance : v.asIdeal.IsPrime := v.isPrime

private local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E

-- Activate the EXACT accepted constructor/type carried by native generic maps.
-- A tiny generic K/v fixture checks inferInstance = this constructor by rfl.
-- No duplicate wrapper, changed action or compatibility premise.
attribute [local instance] ArithCoh.Deligne.instAlgebraArithmeticCartierLocalBase_1

private local instance : IsScalarTower (𝓞 K) (arithmeticCartierLocalBase v) K :=
  originalHeightOneNumberFieldAlgebra_tower v

attribute [local instance] RestrictScalars.moduleOrig Algebra.TensorProduct.rightAlgebra

-- EXACT canonical scalar-parent constructors from accepted local/generic
-- producers. No transported action: the same tensor Ring/SelfModule/SMul
-- choices are selected before comparing the actual geometric arrows.
private local instance bcLocalAlgebraRing (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommRing (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.instCommRing

private local instance bcLocalAlgebraCommSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommSemiring (arithmeticCartierLocalAlgebra C E v) := (bcLocalAlgebraRing C E v).toCommSemiring

private local instance bcLocalAlgebraSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Semiring (arithmeticCartierLocalAlgebra C E v) := (bcLocalAlgebraRing C E v).toSemiring

private local instance bcLocalAlgebraSelfModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) := Semiring.toModule

private local instance bcLocalAlgebraSelfDistrib (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    DistribMulAction (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (bcLocalAlgebraSelfModule C E v).toDistribMulAction

private local instance bcLocalAlgebraSelfSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    SMul (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (bcLocalAlgebraSelfDistrib C E v).toMulAction.toSMul

private local instance bcLocalAlgebraRight (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra Γ(E.D, ⊤) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.rightAlgebra

private local instance bcLocalAlgebraLeft (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.leftAlgebra


private local instance bcLocalAlgebraSelfTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsScalarTower (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalAlgebra C E v) where
  smul_assoc s b c := Algebra.smul_mul_assoc s b c


private local instance bcLocalSectionsModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))


private local instance bcLocalSectionsBaseModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))


private local instance bcLocalSectionsSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance bcLocalSectionsBaseSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))


private local instance bcLocalSectionsTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : IsScalarTower (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.isScalarTower_left (R := Γ(E.D, ⊤))
    (R'₂ := arithmeticCartierLocalBase v) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))


private local instance bcGenericAlgebraRing : CommRing (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.instCommRing

private local instance bcGenericAlgebraSemiring : Semiring (arithmeticCartierGenericAlgebra C E) :=
  (bcGenericAlgebraRing C E).toSemiring

private local instance bcGenericAlgebraCommSemiring : CommSemiring (arithmeticCartierGenericAlgebra C E) :=
  (bcGenericAlgebraRing C E).toCommSemiring

private local instance bcGenericAlgebraRight : Algebra Γ(E.D, ⊤) (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.rightAlgebra

private local instance bcGenericAlgebraLeft : Algebra K (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.leftAlgebra

private local instance bcGenericAlgebraSelf : Module (arithmeticCartierGenericAlgebra C E)
    (arithmeticCartierGenericAlgebra C E) := Semiring.toModule

private local instance bcGenericAlgebraSelfTower : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericAlgebra C E) where
  smul_assoc r a b := Algebra.smul_mul_assoc r a b

private local instance bcGenericSectionsModule (N : C.X.Modules) :
    Module (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.leftModule

private local instance bcGenericSectionsBaseModule (N : C.X.Modules) :
    Module K (arithmeticCartierGenericSections C E N) := TensorProduct.leftModule

private local instance bcGenericSectionsTower (N : C.X.Modules) : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.isScalarTower_left



/-- Literal native supported H0 basis produced from actual original line geometry.
The reference prime fixes coordinates only;no frame or rank is supplied. -/
def arithmeticCartierNativeGenericBasis (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (frameBasis (arithmeticCartierGenericBasis C E)
    (arithmeticCartierGenericFrameFromLocal C E v N hN)).map
      (arithmeticCartierH0ToGenericSections C E N).symm


/-- Literal native tensor-sheaf H0 basis from SAME actual multiplication.
Its normalization is inherited from that actual map,not a chosen scalar. -/
def arithmeticCartierNativeTensorGenericBasis (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  ((frameBasis (arithmeticCartierGenericBasis C E)
    (tensorFrame (arithmeticCartierGenericFrameFromLocal C E v L hL)
      (arithmeticCartierGenericFrameFromLocal C E v M hM))).map
    ((arithmeticCartierGenericTensor C E L M hL hM).restrictScalars K)).map
      (arithmeticCartierH0ToGenericSections C E (sheafTensor L M)).symm


/-- Fixed original coefficient-algebra determinant ideal after localization.
This retains its actual unchanged reference basis and introduces no scalar. -/
def arithmeticCartierGenericAlgebraCancellation_fixedReference_detIdeal
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (arithmeticCartierGenericAlgebra C E)) :=
  actualMapFixedReference
    (LinearEquiv.refl (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (arithmeticCartierGenericAlgebraCancellation C E v).toLinearEquiv
    (by
      intro z
      simpa only [LinearEquiv.refl_apply,map_one,mul_one] using
        arithmeticCartierGenericAlgebraCancellation_tmul C E v 1 1 z) b





/-- Original local basis reindexed by the PRODUCED rank equality,retaining
its original order. No field/local rank equality is an input. -/
def arithmeticCartierLocalBasisAtGenericRank :=
  (arithmeticCartierLocalBasis C E v).reindex
    (finCongr (arithmeticCartierGenericRank_eq_local C E v).symm)


/-- Genuine local coefficient basis at the SAME global generic rank. -/
def arithmeticCartierLocalCoefficientBasisAtGenericRank (N : C.X.Modules)
    (hN : LocallyRankOne N) :=
  frameBasis (arithmeticCartierLocalBasisAtGenericRank C E v)
    (arithmeticCartierLocalFrame C E v N hN)


/-- Actual generic image of every original local integral coefficient basis. -/
def arithmeticCartierLocalFieldBasis (N : C.X.Modules) (hN : LocallyRankOne N) :=
  ((arithmeticCartierLocalCoefficientBasisAtGenericRank C E v N hN).baseChange K).map
    (arithmeticCartierGenericSectionCancellation C E v N)


/-- SAME literal native supported H0 determinant ideal has the actual local
frame determinant as generator in EVERY unchanged generic reference basis. -/
def arithmeticCartierNativeDetIdeal_localGenerator
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (b : Module.Basis (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E)))
      K (arithmeticCartierGenericSections C E N)) :=
  nativeLocalGeneratorAlong (arithmeticCartierGenericKToH0 C E v N)
    (arithmeticCartierGenericSectionCancellation C E v N)
    (arithmeticCartierH0ToGenericSections C E N)
    (arithmeticCartierGenericSectionCancellation_nativeH0_square C E v N) b
    (arithmeticCartierLocalCoefficientBasisAtGenericRank C E v N hN)
    (arithmeticCartierLocalFieldBasis C E v N hN) rfl
    (arithmeticCartierGenericKToH0_fixedReference_detIdeal C E v N
      (b.map (arithmeticCartierH0ToGenericSections C E N).symm))


/-- Actual local algebra basis in the fixed generic rank. -/
def arithmeticCartierLocalAlgebraFieldBasis :=
  ((arithmeticCartierLocalBasisAtGenericRank C E v).baseChange K).map
    (arithmeticCartierGenericAlgebraCancellation C E v).toLinearEquiv


/-- Actual local tensor-sheaf integral basis through SAME geometric multiplication. -/
def arithmeticCartierLocalTensorBasisAtGenericRank (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (frameBasis (arithmeticCartierLocalBasisAtGenericRank C E v)
    (tensorFrame (arithmeticCartierLocalFrame C E v L hL)
      (arithmeticCartierLocalFrame C E v M hM))).map
    ((arithmeticCartierLocalizedTensor C E v L M hL hM).restrictScalars
      (arithmeticCartierLocalBase v))


/-- Generic image of the ACTUAL local multiplication target basis. -/
def arithmeticCartierLocalTensorFieldBasis (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  ((arithmeticCartierLocalTensorBasisAtGenericRank C E v L M hL hM).baseChange K).map
    (arithmeticCartierGenericSectionCancellation C E v (sheafTensor L M))


/-- Native tensor-sheaf H0 has its genuine original local determinant generator. -/
def arithmeticCartierNativeTensorDetIdeal_localGenerator
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E)))
      K (arithmeticCartierGenericSections C E (sheafTensor L M))) :=
  nativeLocalGeneratorAlong (arithmeticCartierGenericKToH0 C E v (sheafTensor L M))
    (arithmeticCartierGenericSectionCancellation C E v (sheafTensor L M))
    (arithmeticCartierH0ToGenericSections C E (sheafTensor L M))
    (arithmeticCartierGenericSectionCancellation_nativeH0_square C E v (sheafTensor L M)) b
    (arithmeticCartierLocalTensorBasisAtGenericRank C E v L M hL hM)
    (arithmeticCartierLocalTensorFieldBasis C E v L M hL hM) rfl
    (arithmeticCartierGenericKToH0_fixedReference_detIdeal C E v (sheafTensor L M)
      (b.map (arithmeticCartierH0ToGenericSections C E (sheafTensor L M)).symm))


/-- SAME actual coefficient-algebra determinant ideal's local generator. -/
theorem arithmeticCartierNativeAlgebraDetIdeal_localGenerator
    (b : Module.Basis (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E)))
      K (arithmeticCartierGenericAlgebra C E)) :
    Submodule.span (arithmeticCartierLocalBase v)
      (detIdeal b (canLattice (𝓞 K) K Γ(E.D, ⊤)) : Set K) =
    Submodule.span (arithmeticCartierLocalBase v)
      {b.det (arithmeticCartierLocalAlgebraFieldBasis C E v)} := by
  rw [← arithmeticCartierGenericAlgebraCancellation_fixedReference_detIdeal,
    detIdeal_canLattice_integralBasis]
  congr 1


/-- Reindexing by the produced rank equality preserves the actual coefficient square. -/
theorem arithmeticCartierLocalFieldBasis_eq_frame
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticCartierLocalFieldBasis C E v N hN =
      frameBasis (arithmeticCartierLocalAlgebraFieldBasis C E v)
        (arithmeticCartierGenericFrameFromLocal C E v N hN) := by
  let η := finCongr (arithmeticCartierGenericRank_eq_local C E v).symm
  apply DFunLike.ext
  intro i
  have h := congrArg (fun b => b (η.symm i))
    (arithmeticCartierGenericFrameBasisFromLocal C E v N
      (arithmeticCartierLocalFrame C E v N hN))
  simpa only [arithmeticCartierGenericBasisFromLocal,frameBasis,
    Module.Basis.map_apply,Module.Basis.reindex_apply,Module.Basis.baseChange_apply,
    arithmeticCartierLocalFieldBasis,arithmeticCartierLocalCoefficientBasisAtGenericRank,
    arithmeticCartierLocalBasisAtGenericRank,arithmeticCartierLocalAlgebraFieldBasis,
    arithmeticCartierGenericFrameFromLocal,η] using h


/-- The SAME original multiplication basis square at the actual global rank. -/
theorem arithmeticCartierLocalTensorFieldBasis_eq_product
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    arithmeticCartierLocalTensorFieldBasis C E v L M hL hM =
      (frameBasis (arithmeticCartierLocalAlgebraFieldBasis C E v)
        (tensorFrame (arithmeticCartierGenericFrameFromLocal C E v L hL)
          (arithmeticCartierGenericFrameFromLocal C E v M hM))).map
      ((arithmeticCartierGenericTensor C E L M hL hM).restrictScalars K) := by
  let η := finCongr (arithmeticCartierGenericRank_eq_local C E v).symm
  apply DFunLike.ext
  intro i
  have h := congrArg (fun b => b (η.symm i))
    (arithmeticCartierGenericMultiplicationBasisFromLocal C E v L M hL hM
      (arithmeticCartierLocalFrame C E v L hL) (arithmeticCartierLocalFrame C E v M hM))
  simpa only [arithmeticCartierGenericBasisFromLocal,frameBasis,
    Module.Basis.map_apply,Module.Basis.reindex_apply,Module.Basis.baseChange_apply,
    arithmeticCartierLocalTensorFieldBasis,arithmeticCartierLocalTensorBasisAtGenericRank,
    arithmeticCartierLocalBasisAtGenericRank,arithmeticCartierLocalAlgebraFieldBasis,
    arithmeticCartierGenericFrameFromLocal,η] using h


private def normMaximalPrime (P : Ideal (𝓞 K)) [P.IsMaximal] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨P,inferInstance,(P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'⟩


/-- Coordinate anchor is PRODUCED from the original arithmetic base. -/
private def normReferencePrime : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  let hex := @Ideal.exists_maximal (𝓞 K) _ _
  let P := Classical.choose hex
  letI : P.IsMaximal := Classical.choose_spec hex
  normMaximalPrime (K := K) P


private def normLineFieldBasis (N : C.X.Modules) (hN : LocallyRankOne N) :=
  frameBasisNative (arithmeticCartierH0ToGenericSections C E N)
    (arithmeticCartierGenericBasis C E)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) N hN)

private def normTensorFieldBasis (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  tensorBasisNative (arithmeticCartierH0ToGenericSections C E L)
    (arithmeticCartierH0ToGenericSections C E M)
    (arithmeticCartierH0ToGenericSections C E (sheafTensor L M))
    (arithmeticCartierGenericBasis C E) (arithmeticCartierGenericTensor C E L M hL hM)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) L hL)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) M hM)


/-- Determinant ideal of LITERAL native supported H0,with its basis produced. -/
def arithmeticCartierNormLineNativeLattice (N : C.X.Modules) (hN : LocallyRankOne N) :=
  detIdeal ((normLineFieldBasis C E N hN).map (arithmeticCartierH0ToGenericSections C E N).symm)
    (canLattice (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0))


/-- Determinant ideal of LITERAL original tensor-sheaf supported H0. -/
def arithmeticCartierNormTensorNativeLattice (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  detIdeal ((normTensorFieldBasis C E L M hL hM).map
    (arithmeticCartierH0ToGenericSections C E (sheafTensor L M)).symm)
    (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0))


/-- SAME original finite Cartier coefficient ring determinant ideal.
The unit-H0 canonical comparison is a separate supplied checked donor. -/
def arithmeticCartierNormAlgebraNativeLattice :=
  detIdeal (arithmeticCartierGenericBasis C E) (canLattice (𝓞 K) K Γ(E.D, ⊤))


/-- Every height-one localization of the SAME original native determinant
product identity is discharged by actual geometric frames and multiplication. -/
def arithmeticCartierNormNativeLattices_local
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierGenericSections_invertible C E L hL
  haveI := arithmeticCartierGenericSections_invertible C E M hM
  have hT := arithmeticCartierLocalTensorFieldBasis_eq_product C E v L M hL hM
  have hLeft := arithmeticCartierLocalFieldBasis_eq_frame C E v L hL
  have hRight := arithmeticCartierLocalFieldBasis_eq_frame C E v M hM
  have hGenT := arithmeticCartierNativeTensorDetIdeal_localGenerator C E v L M hL hM
    (normTensorFieldBasis C E L M hL hM)
  have hGenB := arithmeticCartierNativeAlgebraDetIdeal_localGenerator C E v
    (arithmeticCartierGenericBasis C E)
  have hGenL := arithmeticCartierNativeDetIdeal_localGenerator C E v L hL
    (normLineFieldBasis C E L hL)
  have hGenM := arithmeticCartierNativeDetIdeal_localGenerator C E v M hM
    (normLineFieldBasis C E M hM)
  have hcombine := normNativeProduct_transport
    (S := arithmeticCartierLocalBase v)
    (IT := Submodule.span (arithmeticCartierLocalBase v)
      (arithmeticCartierNormTensorNativeLattice C E L M hL hM : Set K))
    (IB := Submodule.span (arithmeticCartierLocalBase v)
      (arithmeticCartierNormAlgebraNativeLattice C E : Set K))
    (IL := Submodule.span (arithmeticCartierLocalBase v)
      (arithmeticCartierNormLineNativeLattice C E L hL : Set K))
    (IM := Submodule.span (arithmeticCartierLocalBase v)
      (arithmeticCartierNormLineNativeLattice C E M hM : Set K))
    (arithmeticCartierH0ToGenericSections C E L)
    (arithmeticCartierH0ToGenericSections C E M)
    (arithmeticCartierH0ToGenericSections C E (sheafTensor L M))
    (arithmeticCartierGenericBasis C E)
    (arithmeticCartierLocalAlgebraFieldBasis C E v)
    (arithmeticCartierGenericTensor C E L M hL hM)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) L hL)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) M hM)
    (arithmeticCartierGenericFrameFromLocal C E v L hL)
    (arithmeticCartierGenericFrameFromLocal C E v M hM)
    (normLineFieldBasis C E L hL) (normLineFieldBasis C E M hM)
    (normTensorFieldBasis C E L M hL hM)
    (arithmeticCartierLocalFieldBasis C E v L hL)
    (arithmeticCartierLocalFieldBasis C E v M hM)
    (arithmeticCartierLocalTensorFieldBasis C E v L M hL hM)
    rfl rfl rfl hLeft hRight hT
  -- Definitional scalar-parent normalization only; never unfold a
  -- geometric map, determinant or reference basis.
  dsimp only [ArithCoh.Deligne.instAlgebraArithmeticCartierLocalBase_1,
    arithmeticCartierLocalBase, Localization.AtPrime, Localization,
    Ring.toSemiring, OreLocalization.instRing,
    CommRing.toCommSemiring, CommSemiring.toSemiring,
    OreLocalization.instCommRing, OreLocalization.instCommSemiring,
    OreLocalization.instSemiring, arithmeticCartierNormTensorNativeLattice,
    arithmeticCartierNormAlgebraNativeLattice, arithmeticCartierNormLineNativeLattice]
    at hGenT hGenB hGenL hGenM hcombine
  exact hcombine hGenT hGenB hGenL hGenM


private local instance normMaximalFieldAlgebra (P : Ideal (𝓞 K)) [P.IsMaximal] :
    Algebra (Localization.AtPrime P) K :=
  originalHeightOneNumberFieldAlgebra (normMaximalPrime (K := K) P)

private local instance normMaximalFieldTower (P : Ideal (𝓞 K)) [P.IsMaximal] :
    IsScalarTower (𝓞 K) (Localization.AtPrime P) K :=
  originalHeightOneNumberFieldAlgebra_tower (normMaximalPrime (K := K) P)


/-- GLOBAL identity on literal original supported H0 determinant lattices.
All localizations are produced and discharged;no descent or norm premise. -/
theorem arithmeticCartierNormNativeLattices_global
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    arithmeticCartierNormTensorNativeLattice C E L M hL hM *
        arithmeticCartierNormAlgebraNativeLattice C E =
      arithmeticCartierNormLineNativeLattice C E L hL *
        arithmeticCartierNormLineNativeLattice C E M hM := by
  let f : ∀ (P : Ideal (𝓞 K)) [P.IsMaximal],K →ₗ[𝓞 K] K := fun _ _ => LinearMap.id
  refine @Submodule.eq_of_localization_maximal (𝓞 K) K _ _ _
    (fun P _ => Localization.AtPrime P) _ _ _ (fun _ _ => K) _ _
    (fun P hP => by letI : P.IsMaximal := hP; infer_instance)
    (fun P hP => by letI : P.IsMaximal := hP; infer_instance)
    f (fun P _ => isLocalizedModule_id P.primeCompl K (Localization.AtPrime P)) _ _ ?_
  intro P hP
  simp only [Submodule.localized'_eq_span,f,LinearMap.id_coe,Set.image_id]
  rw [spanProduct_tower,spanProduct_tower]
  exact arithmeticCartierNormNativeLattices_local C E (normMaximalPrime (K := K) P) L M hL hM


/-- The integral norm map in SAME original native determinant-product coordinates.
Its generic normalization is the canonical field norm,not an arbitrary map. -/
def arithmeticCartierNormNativeEquiv (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  LinearEquiv.ofEq _ _ (arithmeticCartierNormNativeLattices_global C E L M hL hM)


/-- The integral norm's coordinate is exactly the canonical coefficient one. -/
theorem arithmeticCartierNormNativeEquiv_coe (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x : arithmeticCartierNormTensorNativeLattice C E L M hL hM *
      arithmeticCartierNormAlgebraNativeLattice C E) :
    (arithmeticCartierNormNativeEquiv C E L M hL hM x : K) = (x : K) := by
  unfold arithmeticCartierNormNativeEquiv
  exact LinearEquiv.coe_ofEq_apply
    (arithmeticCartierNormNativeLattices_global C E L M hL hM) x


/-- WHOLE generic coordinate triangle for the actual integral norm map.
The reference bases are produced from original geometry and SAME multiplication;
this ties the integral map to the canonical generic norm,not just its ideal class. -/
def arithmeticCartierNormNativeEquiv_generic (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x : arithmeticCartierNormTensorNativeLattice C E L M hL hM *
      arithmeticCartierNormAlgebraNativeLattice C E) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierGenericSections_invertible C E L hL
  haveI := arithmeticCartierGenericSections_invertible C E M hM
  have htriangle := normBasisCoordinate_symm_named
    (arithmeticCartierGenericNormSquare C E L M hL hM)
    (arithmeticCartierGenericBasis C E)
    (arithmeticCartierGenericTensor C E L M hL hM)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) L hL)
    (arithmeticCartierGenericFrameFromLocal C E (normReferencePrime (K := K)) M hM)
    (normLineFieldBasis C E L hL) (normLineFieldBasis C E M hM)
    (normTensorFieldBasis C E L M hL hM) rfl rfl rfl rfl (x : K)
  exact (arithmeticCartierNormNativeEquiv_coe C E L M hL hM x).trans htriangle.symm


/-- Deligne6.1/7.4 actual integral determinant norm arrow on the literal
finite-Cartier native H0 exterior lines. Every finite/projective hypothesis
is produced; the source coefficient-algebra slot is attached to native unit
H0 separately through the canonical pullback-unit comparison. -/
private def arithmeticCartierNormNativeExteriorData
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) := by
  let hT := sheafTensor_locallyRankOne L M hL hM
  let hPL := pullback_locallyRankOne E.ι L hL
  let hPM := pullback_locallyRankOne E.ι M hM
  let hPT := pullback_locallyRankOne E.ι (sheafTensor L M) hT
  letI := cartierLineH0_finite E ((Scheme.Modules.pullback E.ι).obj L) hPL
  letI := cartierLineH0_projective E ((Scheme.Modules.pullback E.ι).obj L) hPL
  letI := cartierLineH0_finite E ((Scheme.Modules.pullback E.ι).obj M) hPM
  letI := cartierLineH0_projective E ((Scheme.Modules.pullback E.ι).obj M) hPM
  letI := cartierLineH0_finite E ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) hPT
  letI := cartierLineH0_projective E ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) hPT
  letI := originalCartierAlgebra_finite C E
  letI := originalCartierAlgebra_projective C E
  exact nativeExteriorReceiverMake (arithmeticCartierNormNativeEquiv C E L M hL hM)
    (nativeExteriorTensorToProduct
    ((normTensorFieldBasis C E L M hL hM).map
      (arithmeticCartierH0ToGenericSections C E (sheafTensor L M)).symm)
    (arithmeticCartierGenericBasis C E))
    (nativeExteriorTensorToProduct
        ((normLineFieldBasis C E L hL).map (arithmeticCartierH0ToGenericSections C E L).symm)
        ((normLineFieldBasis C E M hM).map (arithmeticCartierH0ToGenericSections C E M).symm))


/-- Actual native exterior tensor arrow required by Deligne §7.4. -/
def arithmeticCartierNormNativeExteriorEquiv
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticCartierNormNativeExteriorData C E L M hL hM).equiv
/-- Literal exterior source coordinate map, normalized by universal wedges. -/
def arithmeticCartierNormNativeExteriorSource
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticCartierNormNativeExteriorData C E L M hL hM).sourceEquiv
/-- Literal exterior target coordinate map, normalized by universal wedges. -/
def arithmeticCartierNormNativeExteriorTarget
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticCartierNormNativeExteriorData C E L M hL hM).targetEquiv
/-- WHOLE exterior receiver square with the SAME actual integral norm. -/
theorem arithmeticCartierNormNativeExterior_square
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x : (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E))
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0)) ⊗[𝓞 K]
      (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E)) Γ(E.D,⊤))) :
    arithmeticCartierNormNativeExteriorTarget C E L M hL hM
      (arithmeticCartierNormNativeExteriorEquiv C E L M hL hM x) =
    arithmeticCartierNormNativeEquiv C E L M hL hM
      (arithmeticCartierNormNativeExteriorSource C E L M hL hM x) :=
  (arithmeticCartierNormNativeExteriorData C E L M hL hM).square x

/-- Canonical supported-unit substitution on the actual exterior source:
no identification of pullback(unitC) with unitE carriers or native bases. -/
def arithmeticCartierNormSupportedExteriorSource
    (L M : C.X.Modules) := by
  let n := Module.finrank K (arithmeticCartierGenericAlgebra C E)
  exact TensorProduct.congr
    (LinearEquiv.refl (𝓞 K) (⋀[𝓞 K]^n
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0)))
    (exteriorMapEquiv n (arithmeticCartierNormUnitH0ToAlgebra C E))

private def arithmeticCartierNormSupportedExteriorData
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  nativeExteriorDataPrecompose
    (arithmeticCartierNormNativeExteriorData C E L M hL hM)
    (arithmeticCartierNormSupportedExteriorSource C E L M)

/-- Deligne §7.4 actual native supported exterior tensor comparison,
with its literal supported-unit H0 input and produced canonical norm. -/
def arithmeticCartierNormSupportedExteriorEquiv
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticCartierNormSupportedExteriorData C E L M hL hM).equiv

/-- WHOLE native exterior coordinate square with the SAME canonical generic
norm. No coordinate or comparison compatibility premise is supplied. -/
def arithmeticCartierNormNativeExterior_generic
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x : (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E))
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0)) ⊗[𝓞 K]
      (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E)) Γ(E.D,⊤))) := by
  have hs := arithmeticCartierNormNativeExterior_square C E L M hL hM x
  have hg := arithmeticCartierNormNativeEquiv_generic C E L M hL hM
    (arithmeticCartierNormNativeExteriorSource C E L M hL hM x)
  exact (congrArg (fun z : arithmeticCartierNormLineNativeLattice C E L hL *
    arithmeticCartierNormLineNativeLattice C E M hM => (z : K)) hs).trans hg

/-- WHOLE supported-unit square, retaining the canonical pullback-unit map. -/
def arithmeticCartierNormSupportedExterior_square
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticCartierNormSupportedExteriorData C E L M hL hM).square

/-- WHOLE original supported-unit exterior triangle to the SAME canonical
geometric generic norm, with every compatibility produced internally. -/
def arithmeticCartierNormSupportedExterior_generic
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x : (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E))
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M)) 0)) ⊗[𝓞 K]
      (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E))
        (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0))) :=
  arithmeticCartierNormNativeExterior_generic C E L M hL hM
    (arithmeticCartierNormSupportedExteriorSource C E L M x)

end ArithCoh.Deligne
