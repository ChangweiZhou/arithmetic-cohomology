import FaltingsRROriginalCartierTranslatedCone
import FaltingsRRActualSmartTruncationConnecting
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! PRIVATE SOURCE ONLY / UNCOMPILED. Apply the EXISTING original insertion
snake representative to the SAME translated dual Cartier cone. This is the
literal SI specialization of the earlier primal unit-row application, with
canonicalDualInsertionRowIso and unsigned degree c+q retained. It introduces
no connecting compatibility, sign, trace, or metric assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps CochainComplex
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "A" => twistDown E.ι SI
local notation "hA" => locallyRankOne_twistDown E.ι SI E.cartier hSI
local notation "Q" => restrictQuot E.ι SI
local notation "S" => curveInsertionSheafSequence C₀ E SI
local notation "c" => (C.codimension : ℤ)
local notation "CZ" => serreSheafCechFunctor R C.dimension ⋙
  (ComplexShape.embeddingUpIntGE c).extendFunctor (ModuleCat R)
local notation "SZ" => (S).map CZ
local notation "CP" => mappingCone (originalCartierDualTotalTruncationArrow C E.ι E.cartier hO)
local notation "CPi" => mappingCone (SZ).f
local notation "T" => curveInsertionExact C₀ E SI hSI
local notation "D" => originalCartierDualTranslatedRow C E.ι E.cartier hO

/-- The original dual Cartier row becomes the original SI insertion row
through its actual kernel factor. Middle and supported quotient are identities. -/
def originalCartierDualInsertionRowIso :
    originalCartierDualAmbientRow C E.ι E.cartier hO ≅ S :=
  (Scheme.Modules.pushforward C.embedding).mapShortComplex.mapIso
    (canonicalDualInsertionRowIso C E.ι E.cartier hO)

/-- SAME right roof, followed by the actual dual-kernel insertion row iso. -/
def originalCartierDualInsertionConeRight : CP ⟶ CPi :=
  originalCartierDualTranslatedConeRoof C E.ι E.cartier hO ≫
    mappingCone.map (D).f (SZ).f
      (((CZ).mapShortComplex.mapIso (originalCartierDualInsertionRowIso C E)).hom.τ₁)
      (((CZ).mapShortComplex.mapIso (originalCartierDualInsertionRowIso C E)).hom.τ₂)
      (((CZ).mapShortComplex.mapIso (originalCartierDualInsertionRowIso C E)).hom.comm₁₂.symm)

/-- Original supported projection; no point or trace chooses this map. -/
def originalCartierDualInsertionConeQuotientTotal : CP ⟶ (SZ).X₃ :=
  originalCartierDualInsertionConeRight C E ≫ mappingCone.descShortComplex SZ

private def cartierPNCoordinate (M : (space R C.dimension).Modules) (q : ℕ) :
    ((CZ).obj M).X (c + (q : ℤ)) ≅ ModuleCat.of R (actualModuleCochains M q) :=
  ((serreSheafCechFunctor R C.dimension).obj M).extendXIso
    (ComplexShape.embeddingUpIntGE c) (i := q) rfl

private theorem cartierPNCoordinate_d (M : (space R C.dimension).Modules) (q : ℕ) :
    (cartierPNCoordinate C M q).inv ≫ ((CZ).obj M).d (c + (q : ℤ)) (c + ((q+1 : ℕ) : ℤ)) ≫
      (cartierPNCoordinate C M (q+1)).hom =
      ModuleCat.ofHom (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) M) (pnSys R C.dimension)) (q+1)) := by
  unfold cartierPNCoordinate
  erw [HomologicalComplex.extend_d_eq _ _ (by rfl) (by push_cast; rfl)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  dsimp only [serreSheafCechFunctor, ArithCoh.PNSerre.sheafCechComplex,
    ArithCoh.PNSerre.systemCechComplex]
  rw [CochainComplex.of_d]

private theorem cartierPNCoordinate_map {M N : (space R C.dimension).Modules}
    (u : M ⟶ N) (q : ℕ) :
    (cartierPNCoordinate C M q).inv ≫ ((CZ).map u).f (c + (q : ℤ)) ≫
      (cartierPNCoordinate C N q).hom = ModuleCat.ofHom (moduleCechLinearMap u q) := by
  unfold cartierPNCoordinate
  erw [HomologicalComplex.extendMap_f _ _ (by rfl)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

private abbrev cartierDualCycles := LinearMap.ker ((CP).d c (c+1)).hom
private def cartierDualImage (x : cartierDualCycles C E) : (CPi).X c :=
  (originalCartierDualInsertionConeRight C E).f c x.val
private theorem cartierDualImage_closed (x : cartierDualCycles C E) :
    (CPi).d c (c+1) (cartierDualImage C E x) = 0 := by
  rw [cartierDualImage,← ModuleCat.comp_apply,HomologicalComplex.Hom.comm,
    ModuleCat.comp_apply,x.property,map_zero]
private def cartierDualA (x : cartierDualCycles C E) : actualModuleCochains (S).X₁ 1 :=
  (cartierPNCoordinate C (S).X₁ 1).hom
    (-((mappingCone.fst (SZ).f).1.v c (c+1) (by omega) (cartierDualImage C E x)))
private def cartierDualB (x : cartierDualCycles C E) : actualModuleCochains (S).X₂ 0 :=
  (cartierPNCoordinate C (S).X₂ 0).hom
    ((mappingCone.snd (SZ).f).v c c (by omega) (cartierDualImage C E x))

private theorem cartierDualA_closed (x : cartierDualCycles C E) :
    concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension)) 2
        (cartierDualA C E x) = 0 := by
  have h := congrArg (fun u => u (cartierDualImage C E x))
    (mappingCone.d_fst_v (SZ).f c (c+1) (c + ((1+1 : ℕ) : ℤ)) rfl (by push_cast; omega))
  simp only [ModuleCat.comp_apply,ModuleCat.hom_neg,LinearMap.neg_apply,cartierDualImage_closed,
    map_zero] at h
  have hz : (SZ).X₁.d (c + ((1 : ℕ) : ℤ)) (c + ((1+1 : ℕ) : ℤ))
      (-((mappingCone.fst (SZ).f).1.v c (c+1) (by omega) (cartierDualImage C E x))) = 0 := by
    rw [map_neg]
    exact h.symm
  show (ModuleCat.ofHom (concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension)) (1+1)))
      (cartierDualA C E x) = 0
  rw [← cartierPNCoordinate_d C (S).X₁ 1]
  unfold cartierDualA
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ← ModuleCat.comp_apply _ (cartierPNCoordinate C (S).X₁ 1).inv,
    Iso.hom_inv_id, ModuleCat.id_apply]
  erw [hz, map_zero]

private theorem cartierDual_image (x : cartierDualCycles C E) :
    moduleCechLinearMap (S).f 1 (cartierDualA C E x) =
      concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₂) (pnSys R C.dimension)) 1
          (cartierDualB C E x) := by
  have h := congrArg (fun u => u (cartierDualImage C E x))
    (mappingCone.d_snd_v (SZ).f c (c+1) rfl)
  simp only [ModuleCat.comp_apply,ModuleCat.hom_add,LinearMap.add_apply,cartierDualImage_closed,map_zero] at h
  have h' : (SZ).f.f (c + ((1 : ℕ) : ℤ))
      (-((mappingCone.fst (SZ).f).1.v c (c+1) (by omega) (cartierDualImage C E x))) =
      (SZ).X₂.d (c + ((0 : ℕ) : ℤ)) (c + ((0+1 : ℕ) : ℤ))
        ((mappingCone.snd (SZ).f).v c c (by omega) (cartierDualImage C E x)) := by
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr h.symm
  show (ModuleCat.ofHom (moduleCechLinearMap (S).f 1)) (cartierDualA C E x) =
    (ModuleCat.ofHom (concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₂) (pnSys R C.dimension)) (0+1)))
      (cartierDualB C E x)
  rw [← cartierPNCoordinate_map C (S).f 1,← cartierPNCoordinate_d C (S).X₂ 0]
  unfold cartierDualA cartierDualB
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  erw [h']
  rfl

/-- The cone's genuine minus-first-projection cycle in the ORIGINAL smart
kernel, after the canonical unit row normalization. -/
def originalCartierDualConeKernelSmart : cartierDualCycles C E →ₗ[R]
    baseCechCycles (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension) 2 where
  toFun x := ⟨cartierDualA C E x,cartierDualA_closed C E x⟩
  map_add' x y := by apply Subtype.ext; simp [cartierDualA,cartierDualImage]; abel
  map_smul' r x := by apply Subtype.ext; simp [cartierDualA,cartierDualImage]

/-- The same cone's original quotient cocycle, not a point-chosen frame. -/
def originalCartierDualConeQuotientSmart : cartierDualCycles C E →ₗ[R]
    TwoTermH0 (commonCechTruncation C₀ Q) where
  toFun x := ⟨moduleCechLinearMap (S).g 0 (cartierDualB C E x),by
    apply Subtype.ext
    change concentratedDifferential _ 1 (moduleCechLinearMap (S).g 0 (cartierDualB C E x)) = 0
    rw [← moduleCechLinearMap_d (S).g 0,← cartierDual_image,
      ← LinearMap.comp_apply,moduleCechLinearMap_comp,(S).zero,moduleCechLinearMap_zero]
    rfl⟩
  map_add' x y := by apply Subtype.ext; simp [cartierDualB,cartierDualImage]
  map_smul' r x := by apply Subtype.ext; simp [cartierDualB,cartierDualImage]

set_option maxHeartbeats 1000000 in
/-- The ONE original snake calculation. No connecting sign is supplied:
δ'_eq reads the existing lift b and its actual boundary −fst. -/
theorem originalCartierDualCone_smartConnecting (x : cartierDualCycles C E) :
    (T).connecting (originalCartierDualConeQuotientSmart C E x) =
      (Submodule.Quotient.mk (originalCartierDualConeKernelSmart C E x) :
        TwoTermH1 (commonCechTruncation C₀ A)) := by
  apply SnakeLemma.δ'_eq _ _ _ (T).row0.i (T).row0.q (T).row0.exact (T).row1.i (T).row1.q
    (T).row1.exact (T).square_i (T).square_q (LinearMap.ker _).subtype
    (LinearMap.exact_subtype_ker_map _) (LinearMap.range _).mkQ
    (LinearMap.exact_map_mkQ_range _) (T).row0.surjective (T).row1.injective
    (originalCartierDualConeQuotientSmart C E x) (cartierDualB C E x)
    (by rfl) (originalCartierDualConeKernelSmart C E x)
  apply Subtype.ext
  exact cartierDual_image C E x

/-- Arithmetic HR readback on the actual original insertion extension
class. This is the same class used by the original complex seqδ receiver. -/
theorem originalCartierDualCone_arithmeticConnecting (x : cartierDualCycles C E) :
    letI := closedImmersion_unit_epi E.ι SI hSI
    let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app SI)
    commonCechTruncationH1 C₀ A hA
      (Submodule.Quotient.mk (originalCartierDualConeKernelSmart C E x)) =
    (commonCechTruncationH0 C₀ Q (originalCartierDualConeQuotientSmart C E x)).comp
      hS.extClass (zero_add 1) := by
  rw [← originalCartierDualCone_smartConnecting]
  exact originalCurveInsertion_smartConnecting C₀ E SI hSI
    (originalCartierDualConeQuotientSmart C E x)
end ArithCoh.Faltings.RiemannRochConstruction
