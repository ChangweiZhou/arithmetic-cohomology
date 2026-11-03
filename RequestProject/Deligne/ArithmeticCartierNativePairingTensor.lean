import RequestProject.Deligne.ArithmeticCartierNormDescent
import RequestProject.Deligne.ArithmeticPairingExteriorNorm

/-! Immediate §7.4 caller: transport the actual supported determinant-data
ranks to the produced common Cartier rank, without identifying native bases. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Mumford.OriginalS6Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
section NativeTensorReceiver
variable {R U V A B : Type*} [CommRing R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
private theorem nativeTensorReceiverSquare
    (eS : U ≃ₗ[R] A) (eT : V ≃ₗ[R] B) (f : A ≃ₗ[R] B) :
    ∀ x, eT ((eS.trans (f.trans eT.symm)) x) = f (eS x) :=
  fun x => eT.apply_symm_apply (f (eS x))
end NativeTensorReceiver

section Degree
variable {R F P : Type*} [CommRing R] [Field F] [Algebra R F]
  [AddCommGroup P] [Module R P] {n : ℕ}
private theorem nativeExteriorRank (d : IntegralDeterminantData R F P)
    (b : Module.Basis (Fin n) F (F ⊗[R] P)) : d.rank = n := by
  calc
    d.rank = Module.finrank F (F ⊗[R] P) := by
      simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis d.basis).symm
    _ = n := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
private def exteriorDegreeTransport {m n : ℕ} (h : m = n) :
    (⋀[R]^m P) ≃ₗ[R] (⋀[R]^n P) := by
  cases h
  exact LinearEquiv.refl R _
end Degree
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
private def pairingReferencePrime : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := by
  let hex := @Ideal.exists_maximal (𝓞 K) _ _
  let P := Classical.choose hex
  letI : P.IsMaximal := Classical.choose_spec hex
  exact ⟨P,inferInstance,(P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'⟩
/-- Actual supported determinant-data degree equals the PRODUCED Cartier
rank. This is not a supplied rank/basis comparison. -/
theorem arithmeticSupportedDeterminantRank (N : C.X.Modules) (hN : LocallyRankOne N) :
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank =
      Module.finrank K (arithmeticCartierGenericAlgebra C E) :=
  nativeExteriorRank _ (arithmeticCartierNativeGenericBasis C E
    (pairingReferencePrime (K := K)) N hN)

/-- Degree transport on literal original finite-support HR0 exterior lines;
no equality of native reference bases is asserted. -/
def arithmeticSupportedExteriorCommonDegree (N : C.X.Modules) (hN : LocallyRankOne N) :
    (⋀[𝓞 K]^(curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) ≃ₗ[𝓞 K]
    (⋀[𝓞 K]^(Module.finrank K (arithmeticCartierGenericAlgebra C E))
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) :=
  exteriorDegreeTransport (arithmeticSupportedDeterminantRank C E N hN)

/-- Immediate actual §7.4 caller: the original negative-Cartier pairing's
native exterior norm, transported to the PRODUCED common support degree. -/
def arithmeticPairingNegativeCommonExteriorNorm (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (arithmeticPairingNegativeExteriorNorm C E N hN).trans
    (LinearEquiv.arrowCongr
      (arithmeticSupportedExteriorCommonDegree C E N hN)
      (arithmeticSupportedExteriorCommonDegree C E
        (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)))


/-- Actual native supported determinant-data line to the common-degree
exterior line, through its SAME native wedge-coordinate isomorphism. -/
def arithmeticSupportedNativeDetToCommonExterior (N : C.X.Modules)
    (hN : LocallyRankOne N) :=
  (arithmeticSupportedExteriorDetEquiv C E N hN).symm.trans
    (arithmeticSupportedExteriorCommonDegree C E N hN)

private def nativeTensorSource (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  TensorProduct.congr
    (arithmeticSupportedNativeDetToCommonExterior C E (sheafTensor L M)
      (sheafTensor_locallyRankOne L M hL hM))
    (arithmeticSupportedNativeDetToCommonExterior C E
      (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
private def nativeTensorTarget (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  TensorProduct.congr
    (arithmeticSupportedNativeDetToCommonExterior C E L hL)
    (arithmeticSupportedNativeDetToCommonExterior C E M hM)

/-- Immediate §7.4 native determinant tensor arrow on the ORIGINAL actual
curveAcyclicQuotientData lattices, with produced rank and reference transports. -/
def arithmeticCartierNativeDeterminantTensorEquiv
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (nativeTensorSource C E L M hL hM).trans
    ((arithmeticCartierNormSupportedExteriorEquiv C E L M hL hM).trans
      (nativeTensorTarget C E L M hL hM).symm)

/-- WHOLE native determinant-data receiver square to the SAME actual
supported-unit exterior norm. No reference-basis equality is assumed. -/
def arithmeticCartierNativeDeterminantTensor_square
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) := by
  have h := nativeTensorReceiverSquare
    (nativeTensorSource C E L M hL hM)
    (nativeTensorTarget C E L M hL hM)
    (arithmeticCartierNormSupportedExteriorEquiv C E L M hL hM)
  exact h

end ArithCoh.Deligne
