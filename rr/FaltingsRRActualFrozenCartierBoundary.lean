import FaltingsRRActualFrozenConeCorrection
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! SOURCE ONLY / UNCOMPILED. The actual original affine Cartier row,
then its SAME flat-localized row and categorical Ext class. The literal
raw-chain/cochain roof is the original summand swap. Its minus-projection
component and original augmentation square give the categorical Ext
boundary, with no chosen comparison or homotopy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "boundary36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "boundaryCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (boundary36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (boundary36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (boundary36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (boundary36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (boundary36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (boundary36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((boundary36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((boundary36% originalPointChart) C E w.embedding j₀))


local notation "iA" => (boundary36% originalPointAffineIdealInclusion) C E w.embedding j₀
local notation "qA" => (boundary36% originalPointAffineCartierProjection) C E w.embedding j₀

private theorem frozenCartierAffine_w : iA ≫ qA = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change Submodule.Quotient.mk (iA x) = 0
  exact Submodule.Quotient.eq_zero_iff_mem.mpr ⟨x, rfl⟩

/-- The original ideal inclusion and its original whole Cartier quotient.
No one-point or supported quotient replaces this row. -/
def actualRRFrozenCorrectionAffineCartierRow : ShortComplex (ModuleCat T) :=
  ShortComplex.mk iA qA (frozenCartierAffine_w C hregular hdim w p hp j)

private theorem frozenCartierAffine_shortExact :
    (actualRRFrozenCorrectionAffineCartierRow C hregular hdim w p hp j).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change Submodule.Quotient.mk x = 0 at hx
    exact Submodule.Quotient.eq_zero_iff_mem.mp hx
  · exact (ModuleCat.mono_iff_injective _).2
      ((boundary36% originalPointAffineIdealInclusion_injective) C E w.embedding j₀)
  · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

private instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((boundaryCorrection% frozenCorrectionScalar_flat) C hregular hdim w p hp j)

/-- SAME actual row at the original ambient stalk. Its first two objects
are exactly the objects resolved by the already fixed Q and P. -/
def actualRRFrozenCorrectionCartierRow : ShortComplex (ModuleCat B) :=
  (actualRRFrozenCorrectionAffineCartierRow C hregular hdim w p hp j).map FS

theorem actualRRFrozenCorrectionCartierRow_shortExact :
    (actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j).ShortExact :=
  (frozenCartierAffine_shortExact C hregular hdim w p hp j).map_of_exact FS

/-- The actual categorical Cartier connecting class, with Mathlib's
original minus-first-projection convention, not a redefined sign. -/
def actualRRFrozenCorrectionCartierExtClass :=
  (actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j).extClass

local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "RC" => actualRRFrozenCorrectionConeResolution C hregular hdim w p hp j
local notation "v" => actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk
local notation "prQ" => actualRRFrozenCorrectionConeSecond C hregular hdim w p hp j
local notation "top" => actualRRFrozenCorrectionRawTop C hregular hdim w p hp j


local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j
local notation "prP" => actualRRFrozenCorrectionConeFirst C hregular hdim w p hp j
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
open CochainComplex HomComplex

/-- The unchanged original augmentation square, localized by the same functor. -/
def actualRRFrozenCorrectionRightHom : ProjectiveResolution.Hom Q P (S).f where
  hom := r
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (FS).map
      ((boundary36% originalPointAffineRightHom) C E w.embedding j₀).hom_f_zero_comp_π_f_zero
    simpa only [Functor.map_comp, actualRRFrozenCorrectionQ, actualRRFrozenCorrectionP,
      actualRRFrozenCorrectionRight, actualRRFrozenCorrectionCartierRow,
      actualRRFrozenCorrectionAffineCartierRow, Functor.mapProjectiveResolution,
      Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_X,
      ChainComplex.single₀_map_f_zero, Category.comp_id, Category.id_comp] using h

local notation "r'" => (actualRRFrozenCorrectionRightHom C hregular hdim w p hp j).hom'
local notation "MC" => mappingCone r'

/-- Literal summand swap, no phase factor. In degree -n-1 it sends
(P_(n+1), Q_n) to (Q_n, P_(n+1)); degree zero has just P_0. -/
private def frozenCartierRawConeRoofTerm : (a : ℤ) → (RC).cochainComplex.X a ⟶ (MC).X a
  | .ofNat 0 =>
      ((RC).cochainComplexXIso 0 0 rfl).hom ≫ prP 0 ≫
        ((P).cochainComplexXIso 0 0 rfl).inv ≫ (mappingCone.inr r').f 0
  | .ofNat (n+1) => 0
  | .negSucc n =>
      ((RC).cochainComplexXIso _ (n+1) (by omega)).hom ≫ prQ n ≫
        ((Q).cochainComplexXIso (-(n : ℤ)) n rfl).inv ≫
          (mappingCone.inl r').v (-(n : ℤ)) (.negSucc n) (by omega) +
      ((RC).cochainComplexXIso _ (n+1) (by omega)).hom ≫ prP (n+1) ≫
        ((P).cochainComplexXIso _ (n+1) (by omega)).inv ≫
          (mappingCone.inr r').f (.negSucc n)
local notation "e" => frozenCartierRawConeRoofTerm C hregular hdim w p hp j

private theorem frozenCartierRawConeRoofTerm_fst (n : ℕ) :
    e (-((n+1 : ℕ) : ℤ)) ≫
      (mappingCone.fst r').1.v (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
    ((RC).cochainComplexXIso _ (n+1) rfl).hom ≫ prQ n ≫
      ((Q).cochainComplexXIso (-(n : ℤ)) n rfl).inv := by
  simp only [show -((n+1 : ℕ) : ℤ) = Int.negSucc n by omega,
    frozenCartierRawConeRoofTerm, Preadditive.add_comp, Category.assoc,
    mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, Category.comp_id,
    Category.comp_zero, add_zero]

private theorem frozenCartierRawConeRoofTerm_snd (n : ℕ) :
    e (-(n : ℤ)) ≫ (mappingCone.snd r').v (-(n : ℤ)) (-(n : ℤ)) (by omega) =
    ((RC).cochainComplexXIso _ n rfl).hom ≫ prP n ≫
      ((P).cochainComplexXIso _ n rfl).inv := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, frozenCartierRawConeRoofTerm,
      Category.assoc, mappingCone.inr_f_snd_v, Category.comp_id]
  | succ n =>
    simp only [show -((n+1 : ℕ) : ℤ) = Int.negSucc n by omega,
      frozenCartierRawConeRoofTerm, Preadditive.add_comp, Category.assoc,
      mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, Category.comp_id,
      Category.comp_zero, zero_add]

private theorem frozenCartierRawConeRoofTerm_comm (n : ℕ) :
    e (-((n+1 : ℕ) : ℤ)) ≫ (MC).d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (RC).cochainComplex.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ e (-(n : ℤ)) := by
  apply mappingCone.ext_to r' (-(n : ℤ)) (-(n : ℤ)+1) rfl
  · cases n with
    | zero =>
      exact (CochainComplex.isZero_of_isStrictlyLE (Q).cochainComplex 0 1).eq_of_tgt _ _
    | succ n =>
      have hfirst := (boundaryCorrection% frozenCorrectionCone_second_d)
        C hregular hdim w p hp j n
      simp only [show -((n+1 : ℕ) : ℤ)+1=-(n : ℤ) by omega]
      rw [Category.assoc, mappingCone.d_fst_v r'
        (-((n+2 : ℕ) : ℤ)) (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) (by omega),
        Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc,
        frozenCartierRawConeRoofTerm_fst,
        Category.assoc, frozenCartierRawConeRoofTerm_fst,
        ProjectiveResolution.cochainComplex_d Q _ _ (n+1) n rfl rfl,
        ProjectiveResolution.cochainComplex_d RC _ _ (n+2) (n+1) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simpa only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc] using
        congrArg (fun u => ((RC).cochainComplexXIso _ (n+2) rfl).hom ≫ u ≫
          ((Q).cochainComplexXIso _ n rfl).inv) hfirst.symm
  · have hsecond := (boundaryCorrection% frozenCorrectionCone_first_d)
      C hregular hdim w p hp j n
    rw [Category.assoc, mappingCone.d_snd_v r'
      (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega), Preadditive.comp_add,
      ← Category.assoc, frozenCartierRawConeRoofTerm_fst,
      ← Category.assoc, frozenCartierRawConeRoofTerm_snd,
      Category.assoc, frozenCartierRawConeRoofTerm_snd]
    rw [ProjectiveResolution.Hom.hom'_f _ _ n rfl,
      ProjectiveResolution.cochainComplex_d P _ _ (n+1) n rfl rfl,
      ProjectiveResolution.cochainComplex_d RC _ _ (n+1) n rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_comm] using
      congrArg (fun u => ((RC).cochainComplexXIso _ (n+1) rfl).hom ≫ u ≫
        ((P).cochainComplexXIso _ n rfl).inv) hsecond.symm

/-- The actual raw-chain/cochain cone roof. No new projective resolution
or homotopy is selected: the components above are the original projections. -/
def actualRRFrozenCorrectionRawConeRoof : (RC).cochainComplex ⟶ MC where
  f := e
  comm' a b hab := by
    have hab' : a+1=b := hab
    by_cases ha : a < 0
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (le_of_lt ha)
      cases n with
      | zero => simp only [Nat.cast_zero, neg_zero] at hn; omega
      | succ n =>
        subst a
        have hb : b=-(n : ℤ) := by omega
        subst b
        exact frozenCartierRawConeRoofTerm_comm C hregular hdim w p hp j n
    · have hb : 0 < b := by omega
      have hz : IsZero ((MC).X b) := (mappingCone.isZero_X_iff r' b).2
        ⟨CochainComplex.isZero_of_isStrictlyLE (Q).cochainComplex 0 (b+1),
          CochainComplex.isZero_of_isStrictlyLE (P).cochainComplex 0 b⟩
      exact hz.eq_of_tgt _ _

/-- Exact retained negative projection. The formal cochain shift iso is
not dropped, so the minus is literally Mathlib's original cone boundary. -/
theorem actualRRFrozenCorrectionRawConeRoof_boundary (n : ℕ) :
    (actualRRFrozenCorrectionRawConeRoof C hregular hdim w p hp j).f
        (-((n+1 : ℕ) : ℤ)) ≫
      (mappingCone.triangle r').mor₃.f (-((n+1 : ℕ) : ℤ)) ≫
      ((Q).cochainComplex.shiftFunctorObjXIso 1 (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))
        (by omega)).hom =
    -(((RC).cochainComplexXIso _ (n+1) rfl).hom ≫ prQ n ≫
      ((Q).cochainComplexXIso _ n rfl).inv) := by
  change e _ ≫ _ ≫ _ = _
  simp only [show -((n+1 : ℕ) : ℤ) = Int.negSucc n by omega,
    frozenCartierRawConeRoofTerm, Preadditive.add_comp, Category.assoc,
    mappingCone.inl_v_triangle_mor₃_f, mappingCone.inr_f_triangle_mor₃_f,
    Preadditive.comp_neg, Iso.inv_hom_id, Category.comp_id,
    Category.comp_zero, Category.zero_comp, add_zero]


local notation "single" => CochainComplex.singleFunctor (ModuleCat B) 0
local notation "SS" => (S).map single
local notation "q" => mappingCone.descShortComplex SS
local notation "t" => (mappingCone.triangle (SS).f).mor₃
local notation "eR" => actualRRFrozenCorrectionRawConeRoof C hregular hdim w p hp j

private def frozenCartierAugmentationConeMap : MC ⟶ mappingCone (SS).f :=
  mappingCone.map r' (SS).f (Q).π' (P).π'
    (actualRRFrozenCorrectionRightHom C hregular hdim w p hp j).hom'_comp_π'
local notation "eA" => frozenCartierAugmentationConeMap C hregular hdim w p hp j

/-- The SAME original raw cone augmentation, not an arbitrary roof map. -/
private theorem frozenCartierRawConeRoof_projection : eR ≫ eA ≫ q = (RC).π' := by
  apply HomologicalComplex.to_single_hom_ext
  change e 0 ≫ (eA).f 0 ≫ (q).f 0 = (RC).π'.f 0
  simp only [frozenCartierRawConeRoofTerm, frozenCartierAugmentationConeMap,
    mappingCone.map, Category.assoc, mappingCone.inr_f_desc_f,
    HomologicalComplex.comp_f, mappingCone.inr_f_descShortComplex_f,
    ProjectiveResolution.π'_f_zero, Iso.inv_hom_id_assoc]
  simp only [actualRRFrozenCorrectionConeFirst,
    boundaryCorrection% frozenCorrectionAffineFirst, Functor.map_id,
    Category.id_comp]
  change ((RC).cochainComplexXIso 0 0 rfl).hom ≫
    (P).π.f 0 ≫ (SS).g.f 0 =
      ((RC).cochainComplexXIso 0 0 rfl).hom ≫ (RC).π.f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (S).X₃).inv
  congr 1
  simp only [actualRRFrozenCorrectionP, actualRRFrozenCorrectionConeResolution,
    Functor.mapProjectiveResolution, HomologicalComplex.comp_f,
    actualRRFrozenCorrectionCartierRow, actualRRFrozenCorrectionAffineCartierRow,
    boundary36% originalPointAffineConeResolution,
    boundary36% originalPointAffineConeAugmentation,
    boundary36% originalPointAffineConeAugmentationZero,
    Functor.map_comp, Category.assoc]
  rfl

private theorem frozenCartierRawConeRoof_boundary_chain :
    (eR ≫ eA) ≫ t =
      (eR ≫ (mappingCone.triangle r').mor₃) ≫ (Q).π'⟦(1 : ℤ)⟧' := by
  simpa only [Category.assoc] using congrArg (fun u => eR ≫ u)
    (mappingCone.triangleMap r' (SS).f (Q).π' (P).π'
      (actualRRFrozenCorrectionRightHom C hregular hdim w p hp j).hom'_comp_π').comm₃

private def frozenCartierCorrectionCocycle :
    Cocycle (Q).cochainComplex ((single).obj (ModuleCat.of B B)) (C.codimension : ℤ) :=
  Cocycle.toSingleMk (((Q).cochainComplexXIso _ C.codimension rfl).hom ≫ v)
    (by omega) (-((C.codimension+1 : ℕ) : ℤ)) (by omega) (by
      rw [ProjectiveResolution.cochainComplex_d Q _ _ (C.codimension+1) C.codimension rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        actualRRFrozenCorrectionCycle_closed, Category.comp_zero])

private def frozenCartierProjectedCocycle :
    Cocycle (RC).cochainComplex ((single).obj (ModuleCat.of B B)) ((C.codimension+1 : ℕ) : ℤ) :=
  Cocycle.toSingleMk (((RC).cochainComplexXIso _ (C.codimension+1) rfl).hom ≫
    prQ C.codimension ≫ v) (by omega) (-((C.codimension+2 : ℕ) : ℤ)) (by omega) (by
      rw [ProjectiveResolution.cochainComplex_d RC _ _ (C.codimension+2) (C.codimension+1) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        boundaryCorrection% frozenCorrectionCone_cycle_closed, Category.comp_zero])
local notation "zv" => frozenCartierCorrectionCocycle C hregular hdim w p hp j k hk
local notation "zw" => frozenCartierProjectedCocycle C hregular hdim w p hp j k hk
local notation "V" => Cocycle.equivHomShift.symm zv
local notation "W" => Cocycle.equivHomShift.symm zw
local notation "dR" => eR ≫ (mappingCone.triangle r').mor₃

/-- Evaluate the actual shifted composition on its one surviving target
component. The raw cone contributes exactly minus prQ, with no degree phase. -/
private theorem frozenCartierRawConeRoof_comp_cocycle :
    ShiftedHom.comp dR V (show (C.codimension : ℤ)+1=(C.codimension+1 : ℕ) by omega) = -W := by
  apply Cocycle.equivHomShift.injective
  apply Subtype.ext
  apply (Cochain.toSingleEquiv (p := -((C.codimension+1 : ℕ) : ℤ)) (q := 0)
    (n := ((C.codimension+1 : ℕ) : ℤ)) (by omega)).injective
  simp [Cochain.toSingleEquiv, ShiftedHom.comp,
    Cocycle.equivHomShift_apply, Cocycle.equivHomShift_symm_apply,
    Cochain.rightUnshift_v, Cochain.rightShift_v,
    shiftFunctor_map_f', shiftFunctorAdd'_inv_app_f',
    frozenCartierCorrectionCocycle, frozenCartierProjectedCocycle,
    HomologicalComplex.comp_f, Category.assoc,
    actualRRFrozenCorrectionRawConeRoof_boundary]

private theorem frozenCartierRowExtClass_hom [HasDerivedCategory (ModuleCat B)] :
    (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).hom =
      inv (DerivedCategory.Q.map q) ≫ ShiftedHom.map t DerivedCategory.Q := by
  rw [actualRRFrozenCorrectionCartierExtClass, ShortComplex.ShortExact.extClass_hom]
  dsimp [ShortComplex.ShortExact.singleδ, DerivedCategory.triangleOfSESδ]
  simp only [DerivedCategory.singleFunctorsPostcompQIso_hom_hom,
    DerivedCategory.singleFunctorsPostcompQIso_inv_hom, NatTrans.id_app,
    Category.id_comp, Category.assoc]
  simp [CochainComplex.singleFunctors, ShiftedHom.map]

private theorem frozenCartierCorrectionExtClass_hom [HasDerivedCategory (ModuleCat B)] :
    (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk).hom =
      inv (DerivedCategory.Q.map (Q).π') ≫ ShiftedHom.map V DerivedCategory.Q := by
  rw [actualRRFrozenCorrectionExtClass, ProjectiveResolution.extMk_hom]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, ShiftedHom.comp_mk₀_id, ShiftedHom.mk₀_comp]
  rfl

private theorem frozenCartierProjectedExtClass_hom [HasDerivedCategory (ModuleCat B)] :
    ((RC).extMk (prQ C.codimension ≫ v) (C.codimension+2) (by omega)
      ((boundaryCorrection% frozenCorrectionCone_cycle_closed) C hregular hdim w p hp j k hk)).hom =
      inv (DerivedCategory.Q.map (RC).π') ≫ ShiftedHom.map W DerivedCategory.Q := by
  rw [ProjectiveResolution.extMk_hom]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, ShiftedHom.comp_mk₀_id, ShiftedHom.mk₀_comp]
  rfl

/-- Exact original Cartier boundary on the corrected cycle. The only
normalization is the previously displayed minus-first-projection roof. -/
theorem actualRRFrozenCorrectionCartierBoundary_projection :
    (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).comp
      (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk)
      (Nat.add_comm 1 C.codimension) =
    -(RC).extMk (prQ C.codimension ≫ v) (C.codimension+2) (by omega)
      ((boundaryCorrection% frozenCorrectionCone_cycle_closed) C hregular hdim w p hp j k hk) := by
  letI := HasDerivedCategory.standard (ModuleCat B)
  letI : QuasiIso q := mappingCone.quasiIso_descShortComplex
    ((actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j).map_of_exact single)
  have hroof : DerivedCategory.Q.map (RC).π' ≫
      (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).hom =
      ShiftedHom.map dR DerivedCategory.Q ≫
        (DerivedCategory.Q.map (Q).π')⟦(1 : ℤ)⟧' := by
    calc
      _ = DerivedCategory.Q.map (eR ≫ eA) ≫ ShiftedHom.map t DerivedCategory.Q := by
        rw [frozenCartierRowExtClass_hom,
          ← frozenCartierRawConeRoof_projection C hregular hdim w p hp j]
        simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
      _ = DerivedCategory.Q.map dR ≫ DerivedCategory.Q.map ((Q).π'⟦(1 : ℤ)⟧') ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (SS).X₁ := by
        rw [ShiftedHom.map, ← Functor.map_comp_assoc,
          frozenCartierRawConeRoof_boundary_chain C hregular hdim w p hp j,
          Functor.map_comp, Category.assoc]
      _ = _ := by
        simp only [ShiftedHom.map, Category.assoc, NatTrans.naturality]
  apply Ext.ext
  rw [Ext.comp_hom, Ext.neg_hom, frozenCartierProjectedExtClass_hom]
  apply (cancel_epi (DerivedCategory.Q.map (RC).π')).1
  simp only [Preadditive.comp_neg, IsIso.hom_inv_id_assoc]
  have hpre : DerivedCategory.Q.map (RC).π' ≫
      ShiftedHom.comp
        (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).hom
        (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk).hom
        (show (C.codimension : ℤ)+1=(C.codimension+1 : ℕ) by omega) =
      ShiftedHom.comp
        (DerivedCategory.Q.map (RC).π' ≫
          (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).hom)
        (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk).hom
        (show (C.codimension : ℤ)+1=(C.codimension+1 : ℕ) by omega) := by
    simp only [ShiftedHom.comp, Category.assoc]
  rw [hpre]
  rw [hroof, frozenCartierCorrectionExtClass_hom]
  have hcancel :
      ShiftedHom.comp
        (ShiftedHom.map dR DerivedCategory.Q ≫ (DerivedCategory.Q.map (Q).π')⟦(1 : ℤ)⟧')
        (inv (DerivedCategory.Q.map (Q).π') ≫ ShiftedHom.map V DerivedCategory.Q)
        (show (C.codimension : ℤ)+1=(C.codimension+1 : ℕ) by omega) =
      ShiftedHom.comp (ShiftedHom.map dR DerivedCategory.Q)
        (ShiftedHom.map V DerivedCategory.Q)
        (show (C.codimension : ℤ)+1=(C.codimension+1 : ℕ) by omega) := by
    simp [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [hcancel, ← ShiftedHom.map_comp,
    frozenCartierRawConeRoof_comp_cocycle C hregular hdim w p hp j k hk]
  simp only [ShiftedHom.map, Functor.map_neg, Preadditive.neg_comp]

/-- REQUIRED original-row application, now on the actual kappa/H top class.
The correction is removed only by the already proved explicit coboundary. -/
theorem actualRRFrozenCorrectionCartierBoundary_rawTop :
    (actualRRFrozenCorrectionCartierExtClass C hregular hdim w p hp j).comp
      (actualRRFrozenCorrectionExtClass C hregular hdim w p hp j k hk)
      (Nat.add_comm 1 C.codimension) =
    -(RC).extMk top (C.codimension+2) (by omega)
      ((boundaryCorrection% frozenCorrectionRawTop_closed) C hregular hdim w p hp j k hk) := by
  rw [actualRRFrozenCorrectionRawTop_extMk C hregular hdim w p hp j k hk]
  exact actualRRFrozenCorrectionCartierBoundary_projection C hregular hdim w p hp j k hk

end ArithCoh.Faltings.RiemannRochConstruction
