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

/-- The snake connecting map of an exact two-term pair is computed by any
lift of the cycle and any preimage of its boundary. -/
theorem ArithCoh.DRR.InsertionMaps.ExactTwoTerm.connecting_eq_of_lift
    {Λ : Type*} [CommRing Λ] {A0 A1 B0 B1 C0 C1 : Type*}
    [AddCommGroup A0] [Module Λ A0] [AddCommGroup A1] [Module Λ A1]
    [AddCommGroup B0] [Module Λ B0] [AddCommGroup B1] [Module Λ B1]
    [AddCommGroup C0] [Module Λ C0] [AddCommGroup C1] [Module Λ C1]
    {dA : A0 →ₗ[Λ] A1} {dB : B0 →ₗ[Λ] B1} {dC : C0 →ₗ[Λ] C1}
    (E : ArithCoh.DRR.InsertionMaps.ExactTwoTerm dA dB dC)
    (c : TwoTermH0 dC) (y : B0) (hy : E.row0.q y = c) (z : A1)
    (hz : E.row1.i z = dB y) :
    E.connecting c = (Submodule.Quotient.mk z : TwoTermH1 dA) :=
  SnakeLemma.δ'_eq dA dB dC E.row0.i E.row0.q E.row0.exact E.row1.i E.row1.q
    E.row1.exact E.square_i E.square_q (LinearMap.ker dC).subtype
    (LinearMap.exact_subtype_ker_map dC) (LinearMap.range dA).mkQ
    (LinearMap.exact_map_mkQ_range dA) E.row0.surjective E.row1.injective c y hy z hz

/-- The ONE original snake calculation. No connecting sign is supplied:
δ'_eq reads the existing lift b and its actual boundary −fst. -/
theorem originalCartierPrimalCone_smartConnecting (x : cartierPrimalCycles C E) :
    (T).connecting (originalCartierPrimalConeQuotientSmart C E x) =
      (Submodule.Quotient.mk (originalCartierPrimalConeKernelSmart C E x) :
        TwoTermH1 (commonCechTruncation C₀ A)) := by
  refine ArithCoh.DRR.InsertionMaps.ExactTwoTerm.connecting_eq_of_lift (T) _
    (cartierPrimalB C E x) ?_ _ ?_
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    exact cartierPrimal_image C E x

set_option maxHeartbeats 1000000 in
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
  have h := originalCurveInsertion_smartConnecting C₀ E O hO
    (originalCartierPrimalConeQuotientSmart C E x)
  dsimp only at h ⊢
  rw [← originalCartierPrimalCone_smartConnecting]
  exact h
end ArithCoh.Faltings.RiemannRochConstruction
