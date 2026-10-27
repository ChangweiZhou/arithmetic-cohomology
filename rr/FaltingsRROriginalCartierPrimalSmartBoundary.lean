import FaltingsRROriginalCartierPrimalConeExact
import FaltingsRRActualSmartTruncationConnecting
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! SOURCE ONLY / UNCOMPILED. Apply the EXISTING snake representative
formula to the original augmented cone. The unit row is changed by the
canonical twistDownUnitIso / pullbackUnitIso pair, not by an arbitrary row
isomorphism. Its cone has connecting representative minus the first
projection. No assumed connecting square or selected trace scalar occurs. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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
local notation "A" => twistDown E.ι O
local notation "hA" => locallyRankOne_twistDown E.ι O E.cartier hO
local notation "Q" => restrictQuot E.ι O
local notation "S" => curveInsertionSheafSequence C₀ E O
local notation "CZ" => serreSheafCechFunctorZ R C.dimension
local notation "SZ" => (S).map CZ
local notation "CP" => mappingCone (originalCartierPrimalTotalArrow C E.ι E.cartier)
local notation "CPi" => mappingCone (SZ).f
local notation "T" => curveInsertionExact C₀ E O hO

/-- The existing unit normalization, on all THREE actual arithmetic row
objects. Its first square is twistDownUnitIso_comp_inclusion; its second
is unit_app_unit_comp. -/
def originalCartierPrimalUnitRowIso :
    S ≅ originalCartierPrimalAmbientRow C E.ι :=
  ShortComplex.isoMk
    ((Scheme.Modules.pushforward C.embedding).mapIso (twistDownUnitIso E.ι))
    (Iso.refl _)
    ((Scheme.Modules.pushforward C.embedding).mapIso
      ((Scheme.Modules.pushforward E.ι).mapIso (pullbackUnitIso' E.ι)))
    (by
      simpa only [Functor.mapIso_hom,Category.comp_id,← Functor.map_comp] using
        congrArg (Scheme.Modules.pushforward C.embedding).map
          (twistDownUnitIso_comp_inclusion E.ι))
    (by
      simpa only [Functor.mapIso_hom,Category.id_comp,← Functor.map_comp] using
        (congrArg (Scheme.Modules.pushforward C.embedding).map
          (unit_app_unit_comp E.ι)).symm)

/-- The actual original augmentation cone followed by that SAME unit row
normalization. It lands at the cone of the original insertion Cech map. -/
def originalCartierPrimalInsertionConeRight : CP ⟶ CPi :=
  originalCartierPrimalConeRight C E.ι E.cartier ≫
    mappingCone.map (originalCartierPrimalCechRow C E.ι).f (SZ).f
      (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.τ₁)
      (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.τ₂)
      (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.comm₁₂.symm)

/-- Exact quotient map to the ORIGINAL restrictQuot(unit) Cech complex. -/
def originalCartierPrimalInsertionConeQuotientTotal : CP ⟶ (SZ).X₃ :=
  originalCartierPrimalInsertionConeRight C E ≫ mappingCone.descShortComplex SZ

private def cartierPNCoordinate (M : (space R C.dimension).Modules) (q : ℕ) :
    ((CZ).obj M).X (q : ℤ) ≅ ModuleCat.of R (actualModuleCochains M q) :=
  ((serreSheafCechFunctor R C.dimension).obj M).extendXIso
    ComplexShape.embeddingUpNat (i := q) rfl

private theorem cartierPNCoordinate_d (M : (space R C.dimension).Modules) (q : ℕ) :
    (cartierPNCoordinate C M q).inv ≫ ((CZ).obj M).d q (q+1) ≫
      (cartierPNCoordinate C M (q+1)).hom =
      ModuleCat.ofHom (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) M) (pnSys R C.dimension)) (q+1)) := by
  unfold cartierPNCoordinate serreSheafCechFunctorZ
  dsimp only [Functor.comp_obj, ComplexShape.Embedding.extendFunctor]
  rw [HomologicalComplex.extend_d_eq _ _ (by rfl) (by push_cast; rfl)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  unfold serreSheafCechFunctor ArithCoh.PNSerre.sheafCechComplex ArithCoh.PNSerre.systemCechComplex
  dsimp only
  exact CochainComplex.of_d _ _ _ q

private theorem cartierPNCoordinate_map {M N : (space R C.dimension).Modules}
    (u : M ⟶ N) (q : ℕ) :
    (cartierPNCoordinate C M q).inv ≫ ((CZ).map u).f q ≫
      (cartierPNCoordinate C N q).hom = ModuleCat.ofHom (moduleCechLinearMap u q) := by
  unfold cartierPNCoordinate serreSheafCechFunctorZ
  dsimp only [Functor.comp_map, ComplexShape.Embedding.extendFunctor]
  rw [HomologicalComplex.extendMap_f _ _ (by rfl)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

private abbrev cartierPrimalCycles := LinearMap.ker ((CP).d 0 1).hom
private def cartierPrimalImage (x : cartierPrimalCycles C E) : (CPi).X 0 :=
  (originalCartierPrimalInsertionConeRight C E).f 0 x.val
private theorem cartierPrimalImage_closed (x : cartierPrimalCycles C E) :
    (CPi).d 0 1 (cartierPrimalImage C E x) = 0 := by
  rw [cartierPrimalImage,← ModuleCat.comp_apply,HomologicalComplex.Hom.comm,
    ModuleCat.comp_apply,x.property,map_zero]
private def cartierPrimalA (x : cartierPrimalCycles C E) : actualModuleCochains (S).X₁ 1 :=
  (cartierPNCoordinate C (S).X₁ 1).hom
    (-((mappingCone.fst (SZ).f).1.v 0 1 (by omega) (cartierPrimalImage C E x)))
private def cartierPrimalB (x : cartierPrimalCycles C E) : actualModuleCochains (S).X₂ 0 :=
  (cartierPNCoordinate C (S).X₂ 0).hom
    ((mappingCone.snd (SZ).f).v 0 0 (by omega) (cartierPrimalImage C E x))

private theorem cartierPrimalA_closed (x : cartierPrimalCycles C E) :
    concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension)) 2
        (cartierPrimalA C E x) = 0 := by
  have h := congrArg (fun u => u (cartierPrimalImage C E x))
    (mappingCone.d_fst_v (SZ).f 0 1 2 rfl rfl)
  simp only [ModuleCat.comp_apply,ModuleCat.hom_neg,LinearMap.neg_apply,cartierPrimalImage_closed,map_zero] at h
  have hz : (SZ).X₁.d 1 2
      (-((mappingCone.fst (SZ).f).1.v 0 1 (by omega) (cartierPrimalImage C E x))) = 0 := by
    rw [map_neg]
    exact h.symm
  rw [show concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension)) 2 =
      (ModuleCat.ofHom (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension))
          (1+1))).hom from rfl, ← cartierPNCoordinate_d C (S).X₁ 1]
  simp only [cartierPrimalA, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  erw [hz, map_zero]

private theorem cartierPrimal_image (x : cartierPrimalCycles C E) :
    moduleCechLinearMap (S).f 1 (cartierPrimalA C E x) =
      concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₂) (pnSys R C.dimension)) 1
          (cartierPrimalB C E x) := by
  have h := congrArg (fun u => u (cartierPrimalImage C E x))
    (mappingCone.d_snd_v (SZ).f 0 1 rfl)
  simp only [ModuleCat.comp_apply,ModuleCat.hom_add,LinearMap.add_apply,cartierPrimalImage_closed,map_zero] at h
  have h' : (SZ).f.f 1
      (-((mappingCone.fst (SZ).f).1.v 0 1 (by omega) (cartierPrimalImage C E x))) =
      (SZ).X₂.d 0 1 ((mappingCone.snd (SZ).f).v 0 0 (by omega) (cartierPrimalImage C E x)) := by
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr h.symm
  have hh := congrArg (cartierPNCoordinate C (S).X₂ 1).hom h'
  rw [show moduleCechLinearMap (S).f 1 = (ModuleCat.ofHom (moduleCechLinearMap (S).f 1)).hom
      from rfl, show concentratedDifferential
      (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₂) (pnSys R C.dimension)) 1 =
      (ModuleCat.ofHom (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R C.dimension) (S).X₂) (pnSys R C.dimension))
          (0+1))).hom from rfl,
    ← cartierPNCoordinate_map C (S).f 1,← cartierPNCoordinate_d C (S).X₂ 0]
  simp only [cartierPrimalA, cartierPrimalB, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  erw [h']
  rfl

/-- The cone's genuine minus-first-projection cycle in the ORIGINAL smart
kernel, after the canonical unit row normalization. -/
def originalCartierPrimalConeKernelSmart : cartierPrimalCycles C E →ₗ[R]
    baseCechCycles (baseAction (pnBase R C.dimension) (S).X₁) (pnSys R C.dimension) 2 where
  toFun x := ⟨cartierPrimalA C E x,cartierPrimalA_closed C E x⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [cartierPrimalA, cartierPrimalImage, Submodule.coe_add, map_add, neg_add]
  map_smul' r x := by apply Subtype.ext; simp [cartierPrimalA,cartierPrimalImage]

/-- The same cone's original quotient cocycle, not a point-chosen frame. -/
def originalCartierPrimalConeQuotientSmart : cartierPrimalCycles C E →ₗ[R]
    TwoTermH0 (commonCechTruncation C₀ Q) where
  toFun x := ⟨moduleCechLinearMap (S).g 0 (cartierPrimalB C E x),by
    apply Subtype.ext
    change concentratedDifferential _ 1 (moduleCechLinearMap (S).g 0 (cartierPrimalB C E x)) = 0
    rw [← moduleCechLinearMap_d (S).g 0,← cartierPrimal_image,
      ← LinearMap.comp_apply,moduleCechLinearMap_comp,(S).zero,moduleCechLinearMap_zero]
    rfl⟩
  map_add' x y := by apply Subtype.ext; simp [cartierPrimalB,cartierPrimalImage]
  map_smul' r x := by apply Subtype.ext; simp [cartierPrimalB,cartierPrimalImage]

/-- The ONE original snake calculation. No connecting sign is supplied:
δ'_eq reads the existing lift b and its actual boundary −fst. -/
theorem originalCartierPrimalCone_smartConnecting (x : cartierPrimalCycles C E) :
    (T).connecting (originalCartierPrimalConeQuotientSmart C E x) =
      (Submodule.Quotient.mk (originalCartierPrimalConeKernelSmart C E x) :
        TwoTermH1 (commonCechTruncation C₀ A)) := by
  apply SnakeLemma.δ'_eq _ _ _ (T).row0.i (T).row0.q (T).row0.exact (T).row1.i (T).row1.q
    (T).row1.exact (T).square_i (T).square_q (LinearMap.ker _).subtype
    (LinearMap.exact_subtype_ker_map _) (LinearMap.range _).mkQ
    (LinearMap.exact_map_mkQ_range _) (T).row0.surjective (T).row1.injective
    (originalCartierPrimalConeQuotientSmart C E x) (cartierPrimalB C E x)
    (by rfl) (originalCartierPrimalConeKernelSmart C E x)
  apply Subtype.ext
  exact cartierPrimal_image C E x

/-- Arithmetic HR readback on the actual original insertion extension
class. This is the same class used by the original complex seqδ receiver. -/
theorem originalCartierPrimalCone_arithmeticConnecting (x : cartierPrimalCycles C E) :
    letI := closedImmersion_unit_epi E.ι O hO
    let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app O)
    commonCechTruncationH1 C₀ A hA
      (Submodule.Quotient.mk (originalCartierPrimalConeKernelSmart C E x)) =
    (commonCechTruncationH0 C₀ Q (originalCartierPrimalConeQuotientSmart C E x)).comp
      hS.extClass (zero_add 1) := by
  rw [← originalCartierPrimalCone_smartConnecting]
  exact originalCurveInsertion_smartConnecting C₀ E O hO
    (originalCartierPrimalConeQuotientSmart C E x)
end ArithCoh.Faltings.RiemannRochConstruction
