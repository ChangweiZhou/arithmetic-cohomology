module

public import RequestProject.SerreLambda.S3BSerreFiniteModel
public import RequestProject.SerreLambda.TwoTermCochainExtraction
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! The actual finite-model Serre map in the original two-term interface.
The coordinates retain the original negative transpose and full cokernel. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.PNSerre
open scoped ZeroObject

namespace ArithCoh.SerreLambda

section TwoCoordinates
variable {R : Type} [CommRing R]
  (K L : CochainComplex (ModuleCat.{0} R) ℤ) (s : ℤ)
  (e0 : K.X (s - 1) ≅ L.X (s - 1)) (e1 : K.X s ≅ L.X s)
  (hK : ∀ k, k ≠ s - 1 → k ≠ s → IsZero (K.X k))
  (hL : ∀ k, k ≠ s - 1 → k ≠ s → IsZero (L.X k))

def twoTermCoordinateIso (k : ℤ) : K.X k ≅ L.X k :=
  if hk0 : k = s - 1 then by subst k; exact e0
  else if hk1 : k = s then by subst k; exact e1
  else (hK k hk0 hk1).iso (hL k hk0 hk1)

def twoTermComplexIsoOfCoordinates
    (hd : e0.hom ≫ L.d (s - 1) s = K.d (s - 1) s ≫ e1.hom) : K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents (twoTermCoordinateIso K L s e0 e1 hK hL)
    (fun i j hij => by
      have hij' : i + 1 = j := hij
      by_cases hi0 : i = s - 1
      · subst i
        have hj : j = s := by omega
        clear hij hij'
        subst j
        simpa only [twoTermCoordinateIso, dif_pos,
          dif_neg (show s ≠ s - 1 by omega)] using hd
      · by_cases hi1 : i = s
        · exact (hL j (by omega) (by omega)).eq_of_tgt _ _
        · exact (hK i hi0 hi1).eq_of_src _ _)

end TwoCoordinates

section ShiftedDual
variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ) (s : ℤ)

def finiteModelOrdinaryReversedComplex : CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain (DRR.dualD M.d)).extend (ComplexShape.embeddingUpIntGE (s - 1))

def finiteModelOrdinaryReversedSourceIso :
    (finiteModelOrdinaryReversedComplex M s).X (s - 1) ≅
      ModuleCat.of R (Module.Dual R M.P1) :=
  (twoTermCochain (DRR.dualD M.d)).extendXIso
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (by simp)

def finiteModelOrdinaryReversedTargetIso :
    (finiteModelOrdinaryReversedComplex M s).X s ≅
      ModuleCat.of R (Module.Dual R M.P0) :=
  (twoTermCochain (DRR.dualD M.d)).extendXIso
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 1)
    (by change s - 1 + (1 : ℤ) = s; omega)

theorem finiteModelOrdinaryReversed_d_coordinates :
    (finiteModelOrdinaryReversedSourceIso M s).inv ≫
      (finiteModelOrdinaryReversedComplex M s).d (s - 1) s ≫
        (finiteModelOrdinaryReversedTargetIso M s).hom =
      ModuleCat.ofHom (DRR.dualD M.d) := by
  change ((twoTermCochain (DRR.dualD M.d)).extendXIso
      (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (by simp)).inv ≫
    ((twoTermCochain (DRR.dualD M.d)).extend (ComplexShape.embeddingUpIntGE (s - 1))).d
      (s - 1) s ≫
      ((twoTermCochain (DRR.dualD M.d)).extendXIso
        (ComplexShape.embeddingUpIntGE (s - 1)) (i := 1)
        (by change s - 1 + (1 : ℤ) = s; omega)).hom = _
  rw [HomologicalComplex.extend_d_eq (twoTermCochain (DRR.dualD M.d))
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (j := 1)
    (by simp) (by change s - 1 + (1 : ℤ) = s; omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, twoTermCochain_d_zero]

theorem finiteModelOrdinaryDual_isZero (k : ℤ)
    (hk0 : k ≠ s - 1) (hk1 : k ≠ s) :
    IsZero ((dualCx (finiteProjectiveModelComplex M) s).X k) := by
  have hzero : IsZero ((finiteProjectiveModelComplex M).X (s - k)) := by
    by_cases hk : 0 ≤ s - k
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = s - k :=
        ⟨(s - k).toNat, by omega⟩
      apply ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat hq).isZero_iff.mpr
      rcases q with _ | _ | q
      · omega
      · omega
      · exact isZero_zero (ModuleCat R)
    · exact (twoTermCochain M.d).isZero_extend_X ComplexShape.embeddingUpNat
        (s - k) (fun q => by change (q : ℤ) ≠ s - k; omega)
  letI : Subsingleton ((finiteProjectiveModelComplex M).X (s - k)) :=
    ModuleCat.subsingleton_of_isZero hzero
  change IsZero (ModuleCat.of R (Module.Dual R ((finiteProjectiveModelComplex M).X (s - k))))
  exact ModuleCat.isZero_of_subsingleton _

theorem finiteModelOrdinaryReversed_isZero (k : ℤ)
    (hk0 : k ≠ s - 1) (hk1 : k ≠ s) :
    IsZero ((finiteModelOrdinaryReversedComplex M s).X k) := by
  by_cases hk : s - 1 ≤ k
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, s - 1 + q = k :=
      ⟨(k - (s - 1)).toNat, by omega⟩
    apply ((twoTermCochain (DRR.dualD M.d)).extendXIso
      (ComplexShape.embeddingUpIntGE (s - 1)) hq).isZero_iff.mpr
    rcases q with _ | _ | q
    · omega
    · omega
    · exact isZero_zero (ModuleCat R)
  · exact (twoTermCochain (DRR.dualD M.d)).isZero_extend_X
      (ComplexShape.embeddingUpIntGE (s - 1)) k
      (fun q => by change s - 1 + (q : ℤ) ≠ k; omega)

/-- The full original shifted dual in its literal two-term coordinates. -/
def finiteModelShiftedDualTwoTermIso :
    dualCx (finiteProjectiveModelComplex M) s ≅ finiteModelOrdinaryReversedComplex M s := by
  apply twoTermComplexIsoOfCoordinates _ _ s
    (finiteModelShiftedDualSourceIso M s ≪≫ (finiteModelOrdinaryReversedSourceIso M s).symm)
    (finiteModelShiftedDualTargetIso M s ≪≫ (finiteModelOrdinaryReversedTargetIso M s).symm)
    (finiteModelOrdinaryDual_isZero M s) (finiteModelOrdinaryReversed_isZero M s)
  apply (cancel_epi (finiteModelShiftedDualSourceIso M s).inv).1
  apply (cancel_mono (finiteModelOrdinaryReversedTargetIso M s).hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [finiteModelOrdinaryReversed_d_coordinates, finiteModelShiftedDual_d_eq_dualD]

def finiteModelShiftedDualTwoTermIsoAt (c : ℤ) (hc : s - 1 = c) :
    dualCx (finiteProjectiveModelComplex M) s ≅
      (twoTermCochain (DRR.dualD M.d)).extend (ComplexShape.embeddingUpIntGE c) := by
  subst c
  exact finiteModelShiftedDualTwoTermIso M s

end ShiftedDual

section ExtensionExtraction
variable {R : Type} [CommRing R]
  {P0 P1 Q0 Q1 : Type} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} (c : ℤ)

def twoTermMapOfExtension
    (f : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c)) :
    twoTermCochain dP ⟶ twoTermCochain dQ :=
  ((ComplexShape.embeddingUpIntGE c).fullyFaithfulExtendFunctor (ModuleCat R)).preimage f

theorem twoTermMapOfExtension_map
    (f : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c)) :
    HomologicalComplex.extendMap (twoTermMapOfExtension c f)
      (ComplexShape.embeddingUpIntGE c) = f :=
  ((ComplexShape.embeddingUpIntGE c).fullyFaithfulExtendFunctor (ModuleCat R)).map_preimage f

theorem twoTermMapOfExtension_quasiIso
    (f : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c)) (hf : QuasiIso f) :
    QuasiIso (twoTermMapOfExtension c f) := by
  apply (HomologicalComplex.quasiIso_extendMap_iff _ _ _ (ComplexShape.embeddingUpIntGE c)).1
  simpa only [twoTermMapOfExtension_map] using hf

end ExtensionExtraction

section Arithmetic
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual Serre map in the same translation coordinates on both sides. -/
def arithmeticS3BSerreTranslatedTwoTermMap :
    serreTranslatedFiniteModel (arithmeticSerreTargetFiniteModel C L hL) (C.codimension : ℤ) ⟶
      (twoTermCochain (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)).extend
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) :=
  arithmeticS3BSerreFiniteComparison C L hL ≫
    (finiteModelShiftedDualTwoTermIsoAt (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
      C.dimension C.codimension (by have h := C.codimension_add_one; omega)).hom

theorem arithmeticS3BSerreTranslatedTwoTermMap_quasiIso :
    QuasiIso (arithmeticS3BSerreTranslatedTwoTermMap C L hL) := by
  letI := arithmeticS3BSerreFiniteComparison_quasiIso C L hL
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- The original two-component map, suitable for integral determinant transport. -/
def arithmeticS3BSerreTwoTermComparison :
    TwoTermHom (arithmeticSerreTargetFiniteModel C L hL).d
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d) :=
  twoTermHomOfCochainMap (twoTermMapOfExtension (C.codimension : ℤ)
    (arithmeticS3BSerreTranslatedTwoTermMap C L hL))

/-- Bijectivity on the actual kernel and full cokernel, including torsion. -/
theorem arithmeticS3BSerreTwoTermComparison_isQuasiIso :
    IsQuasiIso (arithmeticS3BSerreTwoTermComparison C L hL) :=
  twoTermHomOfCochainMap_isQuasiIso _
    (twoTermMapOfExtension_quasiIso (C.codimension : ℤ)
      (arithmeticS3BSerreTranslatedTwoTermMap C L hL)
      (arithmeticS3BSerreTranslatedTwoTermMap_quasiIso C L hL))

end Arithmetic
end ArithCoh.SerreLambda
