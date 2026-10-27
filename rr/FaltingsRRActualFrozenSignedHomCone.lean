import FaltingsRRActualFrozenCartierBoundary
import FaltingsRROriginalCartierFiniteHR
import RequestProject.SerreLambda.AffineResolutionHomRowNaturality
import RequestProject.PNSerreDuality.S3BDualColumnSign

/-! SOURCE ONLY / UNCOMPILED. The same actual localized P, Q, right map,
original omega-frame top functional and Correction04 primitive. The signed
q=0 dual cone pair is reduced by the actual mapping-cone differential, not
by a chosen representative or a new geometric comparison. All extension
coordinates are the original extendXIso, and both adjacent column signs
are retained until the literal recurrence is applied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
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
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))

local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j
local notation "rH" => actualRRFrozenCorrectionRightHom C hregular hdim w p hp j
local notation "W" => ModuleCat.of B B
local notation "PN" => (P).complex.linearYonedaObj B W
local notation "QN" => (Q).complex.linearYonedaObj B W
local notation "c" => (C.codimension : ℤ)
local notation "u" => actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk
local notation "v" => actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk
local notation "κ" => (signedCorrection% frozenCorrectionKappa) C hregular hdim w p hp j
local notation "top" => (signedCorrection% frozenCorrectionTopAtSucc) C hregular hdim w p hp j
local notation "H" => actualRRFrozenCorrectionH C hregular hdim w p hp j
local notation "s" n => (s3bDualColumnSign C.dimension n : ℤ)

/-- The SAME actual stalk source Hom row, extended by zero in negative degrees. -/
def actualRRFrozenCorrectionDualP : CochainComplex (ModuleCat B) ℤ :=
  (PN).extend ComplexShape.embeddingUpNat

/-- The SAME actual stalk common Hom row, in the unchanged coefficient frame. -/
def actualRRFrozenCorrectionDualQ : CochainComplex (ModuleCat B) ℤ :=
  (QN).extend ComplexShape.embeddingUpNat

local notation "DP" => actualRRFrozenCorrectionDualP C hregular hdim w p hp j
local notation "DQ" => actualRRFrozenCorrectionDualQ C hregular hdim w p hp j

/-- Literal precomposition by the original localized common-right map.
This is the accepted affine Hom-row map, not an arbitrary comparison. -/
def actualRRFrozenCorrectionDualArrow : DP ⟶ DQ :=
  HomologicalComplex.extendMap (affineResolutionHomRowMap Q P rH W)
    ComplexShape.embeddingUpNat
local notation "dR" => actualRRFrozenCorrectionDualArrow C hregular hdim w p hp j

/-- The actual local dual cone used in the signed q=0 computation. -/
abbrev actualRRFrozenCorrectionDualCone := mappingCone dR
local notation "DC" => actualRRFrozenCorrectionDualCone C hregular hdim w p hp j

/-- Retained extension coordinate, with no implicit identification of degrees. -/
def actualRRFrozenCorrectionDualPInsert (n : ℕ) :
    ((P).complex.X n ⟶ W) →ₗ[B] (DP).X (n : ℤ) :=
  ((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom

def actualRRFrozenCorrectionDualQInsert (n : ℕ) :
    ((Q).complex.X n ⟶ W) →ₗ[B] (DQ).X (n : ℤ) :=
  ((QN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom
local notation "eP" => actualRRFrozenCorrectionDualPInsert C hregular hdim w p hp j
local notation "eQ" => actualRRFrozenCorrectionDualQInsert C hregular hdim w p hp j

private theorem frozenSignedDualP_d (n : ℕ) (a : (P).complex.X n ⟶ W) :
    (DP).d (n : ℤ) ((n+1 : ℕ) : ℤ) (eP n a) =
      eP (n+1) ((P).complex.d (n+1) n ≫ a) := by
  change ((PN).extend ComplexShape.embeddingUpNat).d _ _
    (((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = _
  rw [HomologicalComplex.extend_d_eq PN ComplexShape.embeddingUpNat
    (i := n) (j := n+1) rfl rfl]
  simp only [ModuleCat.comp_apply]
  have he : ((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom
      (((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = a := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [he]
  rfl

private theorem frozenSignedDualQ_d (n : ℕ) (a : (Q).complex.X n ⟶ W) :
    (DQ).d (n : ℤ) ((n+1 : ℕ) : ℤ) (eQ n a) =
      eQ (n+1) ((Q).complex.d (n+1) n ≫ a) := by
  change ((QN).extend ComplexShape.embeddingUpNat).d _ _
    (((QN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = _
  rw [HomologicalComplex.extend_d_eq QN ComplexShape.embeddingUpNat
    (i := n) (j := n+1) rfl rfl]
  simp only [ModuleCat.comp_apply]
  have he : ((QN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom
      (((QN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = a := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [he]
  rfl

/-- The actual transpose component, retaining the two extension isomorphisms. -/
theorem actualRRFrozenCorrectionDualArrow_apply (n : ℕ) (a : (P).complex.X n ⟶ W) :
    (dR).f (n : ℤ) (eP n a) = eQ n ((r).f n ≫ a) := by
  change (HomologicalComplex.extendMap (affineResolutionHomRowMap Q P rH W)
    ComplexShape.embeddingUpNat).f _
      (((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = _
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) rfl]
  simp only [ModuleCat.comp_apply]
  have he : ((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom
      (((PN).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv a) = a := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [he, affineResolutionHomRowMap_f]
  rfl

/-- The adjacent signs are opposite precisely because c+1=N. -/
theorem actualRRFrozenCorrectionDualColumnSign_succ : s (C.codimension+1) = -s C.codimension := by
  have hNC : (C.dimension : ℤ) - C.codimension = 1 := by
    have h := C.codimension_add_one
    omega
  rw [s3bDualColumnSign_succ, hNC]
  simp

private theorem frozenSignedPrimitive_d :
    (DP).d c ((C.codimension+1 : ℕ) : ℤ) (eP C.codimension u) =
      eP (C.codimension+1) ((κ).hom.f (C.codimension+1) ≫ top) := by
  rw [frozenSignedDualP_d]
  apply congrArg (eP (C.codimension+1))
  simpa only [(signedCorrection% frozenCorrectionTopAtSucc), C.codimension_add_one,
    eqToHom_refl, Category.id_comp] using
    actualRRFrozenCorrectionPrimitive_differential C hregular hdim w p hp j k hk

/-- The original signed two-summand q=0 top pair, BEFORE correction. -/
def actualRRFrozenCorrectionSignedConeTop : (DC).X c :=
  (mappingCone.inl dR).v ((C.codimension+1 : ℕ) : ℤ) c (by omega)
      (s (C.codimension+1) •
        eP (C.codimension+1) ((κ).hom.f (C.codimension+1) ≫ top)) +
    (mappingCone.inr dR).f c
      (s C.codimension • eQ C.codimension (H C.codimension ≫ top))

/-- SAME Correction04 primitive, placed only in the first cone summand. -/
def actualRRFrozenCorrectionSignedConePrimitive : (DC).X (c-1) :=
  (mappingCone.inl dR).v c (c-1) (by omega)
    (s C.codimension • eP C.codimension u)

/-- The signed actual closed common Hom-row cycle, including the forced rᵗu. -/
def actualRRFrozenCorrectionSignedCommonCycle : (DQ).X c :=
  s C.codimension • eQ C.codimension v

local notation "z" => actualRRFrozenCorrectionSignedConeTop C hregular hdim w p hp j
local notation "b" => actualRRFrozenCorrectionSignedConePrimitive C hregular hdim w p hp j k hk
local notation "vS" => actualRRFrozenCorrectionSignedCommonCycle C hregular hdim w p hp j k hk

/-- Exact signed local cone cancellation. The plus ordinary Hom differential
and the minus first cone differential are BOTH retained. No equation or
primitive is assumed: the original Correction04 primitive supplies it. -/
theorem actualRRFrozenCorrectionSignedConeTop_sub_boundary :
    z - (DC).d (c-1) c b = (mappingCone.inr dR).f c vS := by
  have hd : (DC).d (c-1) c
      ((mappingCone.inl dR).v c (c-1) (by omega) (eP C.codimension u)) =
      (mappingCone.inr dR).f c (eQ C.codimension ((r).f C.codimension ≫ u)) -
        (mappingCone.inl dR).v ((C.codimension+1 : ℕ) : ℤ) c (by omega)
          (eP (C.codimension+1) ((κ).hom.f (C.codimension+1) ≫ top)) := by
    have h := congrArg (fun f => (f).hom (eP C.codimension u))
      (mappingCone.inl_v_d dR c (c-1) ((C.codimension+1 : ℕ) : ℤ)
        (by omega) (by omega))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
      LinearMap.sub_apply, actualRRFrozenCorrectionDualArrow_apply,
      frozenSignedPrimitive_d] using h
  change z - (DC).d (c-1) c
    ((mappingCone.inl dR).v c (c-1) (by omega)
      (s C.codimension • eP C.codimension u)) = _
  rw [map_zsmul, map_zsmul, hd]
  simp only [actualRRFrozenCorrectionSignedConeTop,
    actualRRFrozenCorrectionSignedCommonCycle,
    actualRRFrozenCorrectionCycle, map_sub, smul_sub,
    actualRRFrozenCorrectionDualColumnSign_succ, neg_smul, map_neg, map_zsmul]
  abel

/-- The common cycle is closed in the SAME extended Hom row. -/
theorem actualRRFrozenCorrectionSignedCommonCycle_closed :
    (DQ).d c (c+1) vS = 0 := by
  have hv : (DQ).d c (c+1) (eQ C.codimension v) = 0 := by
    have h := frozenSignedDualQ_d C hregular hdim w p hp j C.codimension v
    rw [actualRRFrozenCorrectionCycle_closed, map_zero] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [actualRRFrozenCorrectionSignedCommonCycle, map_zsmul, hv, smul_zero]

private theorem frozenSignedInr_closed :
    (DC).d c (c+1) ((mappingCone.inr dR).f c vS) = 0 := by
  rw [← ModuleCat.comp_apply, (mappingCone.inr dR).comm, ModuleCat.comp_apply,
    actualRRFrozenCorrectionSignedCommonCycle_closed, map_zero]

/-- Closedness is transported through the literal computed boundary, not
postulated for a replacement class. -/
theorem actualRRFrozenCorrectionSignedConeTop_closed : (DC).d c (c+1) z = 0 := by
  have he := actualRRFrozenCorrectionSignedConeTop_sub_boundary C hregular hdim w p hp j k hk
  have hz : z = (mappingCone.inr dR).f c vS + (DC).d (c-1) c b := by
    exact sub_eq_iff_eq_add.mp he
  rw [hz, map_add, frozenSignedInr_closed, ← ModuleCat.comp_apply, (DC).d_comp_d]
  simp

/-- The actual signed top pair and the signed corrected inr cycle have
identical canonical homology-pi classes, with the same degree c. -/
theorem actualRRFrozenCorrectionSignedConeTop_homology :
    originalCartierTotalCycleClass DC c z
      (actualRRFrozenCorrectionSignedConeTop_closed C hregular hdim w p hp j k hk) =
    originalCartierTotalCycleClass DC c ((mappingCone.inr dR).f c vS)
      (frozenSignedInr_closed C hregular hdim w p hp j k hk) := by
  have he := actualRRFrozenCorrectionSignedConeTop_sub_boundary C hregular hdim w p hp j k hk
  have hz : z = (mappingCone.inr dR).f c vS + (DC).d (c-1) c b :=
    sub_eq_iff_eq_add.mp he
  rw [hz]
  exact (signedClass% cartierTotalCycleClass_add_boundary) DC c
    ((mappingCone.inr dR).f c vS)
    (frozenSignedInr_closed C hregular hdim w p hp j k hk) b

/-- The same equality with the original homologyMap(inr) exposed for the
actual quotient receiver. No point evaluation or global qDual claim occurs. -/
theorem actualRRFrozenCorrectionSignedConeTop_homology_inr :
    originalCartierTotalCycleClass DC c z
      (actualRRFrozenCorrectionSignedConeTop_closed C hregular hdim w p hp j k hk) =
    homologyMap (mappingCone.inr dR) c
      (originalCartierTotalCycleClass DQ c vS
        (actualRRFrozenCorrectionSignedCommonCycle_closed C hregular hdim w p hp j k hk)) := by
  rw [originalCartierTotalCycleClass_map]
  exact actualRRFrozenCorrectionSignedConeTop_homology C hregular hdim w p hp j k hk

end ArithCoh.Faltings.RiemannRochConstruction
