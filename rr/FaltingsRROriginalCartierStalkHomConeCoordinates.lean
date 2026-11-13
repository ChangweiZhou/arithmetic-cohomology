import FaltingsRROriginalCartierStalkHomCoordinates

/-! SOURCE ONLY / UNCOMPILED. The unit companion of the unchanged common
stalk Hom coordinates. Both term maps use the canonical finite-free dual
base change twice and the SAME original omegaPN-i₀ frame. Their strict
right square is literal original affine precomposition. Extension by zero
and the usual mappingCone.map retain every original degree coordinate. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra

local notation "PA" => s3bAffineSectionResolution (𝓞 K) C.dimension GO
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "DU" => s3bDualSheafComplex (𝓞 K) C.dimension GO
local notation "EP" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DU)
local notation "HP" => (P).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "rH" => actualRRFrozenCorrectionRightHom C hregular hdim w p hp j
local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j
local notation "rA" => commonTwistSectionRight (𝓞 K) C.dimension GI GO ιI V₀
local notation "RH" => affineResolutionHomRowMap Q P rH (ModuleCat.of B B)

private def cartierUnitOriginalDualFrame (n : ℕ) :
    Γ(s3bAffineDualTerm (𝓞 K) C.dimension GO n,V₀) ≃ₗ[R₀]
      Module.Dual R₀ ((PA).complex.X n) :=
  (s3bAffineHomRowTermEquiv (𝓞 K) C.dimension GO V₀ i₀ le_rfl n).trans
    (ModuleCat.homLinearEquiv.trans
      (LinearEquiv.arrowCongr (LinearEquiv.refl R₀ ((PA).complex.X n))
        (ωFrame).toLinearEquiv))

private instance (n : ℕ) : Module.Free R₀ ((PA).complex.X n) :=
  Module.Free.of_basis ((correction36% originalPointAffineSourceBasis)
    C E w.embedding j₀ n)
private instance (n : ℕ) : Module.Finite R₀ ((PA).complex.X n) :=
  Module.Finite.of_basis ((correction36% originalPointAffineSourceBasis)
    C E w.embedding j₀ n)
private instance (n : ℕ) : Module.Free T ((Pₐ).complex.X n) :=
  Module.Free.of_basis ((correction36% originalPointAffineBaseChangedBasis)
    C E w.embedding j₀ n)
private instance (n : ℕ) : Module.Finite T ((Pₐ).complex.X n) :=
  Module.Finite.of_basis ((correction36% originalPointAffineBaseChangedBasis)
    C E w.embedding j₀ n)

/-- The actual original complementary-twist section is sent to the linear
functional on the SAME nested scalar extension of P. Only the original
omegaPN-i₀ frame is removed. -/
def originalCartierUnitStalkHomTerm (n : ℕ) : (EP).X n ≃ₗ[B] (HP).X n :=
  let e₀ := cartierUnitOriginalDualFrame C hregular hdim w p hp j n
  let eT := (e₀.baseChange R₀ T _ _).trans
    ((TensorProduct.isBaseChange R₀ ((PA).complex.X n) T).toDualBaseChange)
  ((eT.baseChange T B _ _).trans
    ((TensorProduct.isBaseChange T ((Pₐ).complex.X n) B).toDualBaseChange)).trans
      ModuleCat.homLinearEquiv.symm

/-- Literal coefficient formula on the two original tensor factors. This
fixes the germ map, target omega frame, and original section evaluation. -/
theorem originalCartierUnitStalkHomTerm_tmul (n : ℕ)
    (b : B) (t : T)
    (z : Γ(s3bAffineDualTerm (𝓞 K) C.dimension GO n,V₀))
    (v : (PA).complex.X n) :
    originalCartierUnitStalkHomTerm C hregular hdim w p hp j n
      (b ⊗ₜ[T] (t ⊗ₜ[R₀] z))
        ((1 : B) ⊗ₜ[T] ((1 : T) ⊗ₜ[R₀] v)) =
      b * θ (t * ι₀ ((ωFrame).hom
        (s3bAffineHomRowTermEquiv (𝓞 K) C.dimension GO
          V₀ i₀ le_rfl n z v))) := by
  simp only [originalCartierUnitStalkHomTerm, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul]
  rw [IsBaseChange.toDualBaseChange_tmul, IsBaseChange.toDualBaseChange_tmul]
  rfl

/-- The same evaluation with arbitrary original scalar tensor factors. -/
theorem originalCartierUnitStalkHomTerm_tmul_tmul (n : ℕ)
    (b b' : B) (t t' : T)
    (z : Γ(s3bAffineDualTerm (𝓞 K) C.dimension GO n,V₀))
    (v : (PA).complex.X n) :
    originalCartierUnitStalkHomTerm C hregular hdim w p hp j n
      (b ⊗ₜ[T] (t ⊗ₜ[R₀] z)) (b' ⊗ₜ[T] (t' ⊗ₜ[R₀] v)) =
      b * b' * θ (t * t' * ι₀ ((ωFrame).hom
        (s3bAffineHomRowTermEquiv (𝓞 K) C.dimension GO
          V₀ i₀ le_rfl n z v))) := by
  have hx : b' ⊗ₜ[T] (t' ⊗ₜ[R₀] v) =
      (b' * θ t') • ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] v)) := by
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,
      Algebra.smul_def,mul_one,one_mul]
  rw [hx,map_smul,originalCartierUnitStalkHomTerm_tmul]
  simp only [smul_eq_mul,map_mul]
  ring

/-- The termwise genuine dual base-change map preserves the actual Hom
precomposition differential. Both source and target are expanded only to
their literal tensor evaluations; no cohomology basis is used. -/
private theorem cartierUnitStalkHomTerm_d (n : ℕ) :
    (originalCartierUnitStalkHomTerm C hregular hdim w p hp j n).toModuleIso.hom ≫
      (HP).d n (n+1) =
    (EP).d n (n+1) ≫
      (originalCartierUnitStalkHomTerm C hregular hdim w p hp j (n+1)).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro b z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add]; rw [hz,hz']
  | tmul t z =>
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      intro b' v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add]; rw [hv,hv']
      | tmul t' v =>
          change
            originalCartierUnitStalkHomTerm C hregular hdim w p hp j n
              (b ⊗ₜ[T] (t ⊗ₜ[R₀] z))
              (b' ⊗ₜ[T] (t' ⊗ₜ[R₀] ((PA).complex.d (n+1) n v))) =
            originalCartierUnitStalkHomTerm C hregular hdim w p hp j (n+1)
              (b ⊗ₜ[T] (t ⊗ₜ[R₀] (((DU).d n (n+1)).app V₀ z)))
              (b' ⊗ₜ[T] (t' ⊗ₜ[R₀] v))
          rw [originalCartierUnitStalkHomTerm_tmul_tmul,
            originalCartierUnitStalkHomTerm_tmul_tmul]
          have h := s3bAffineHomRowTermEquiv_d (𝓞 K) C.dimension GO
            V₀ i₀ le_rfl n z
          have he := congrArg (fun g => (ωFrame).hom (g v)) h
          simp only [s3bAffineHomRow_d_apply,ModuleCat.comp_apply] at he
          rw [s3bDualSheafComplex_d_app (𝓞 K) C.dimension GO V₀ i₀ le_rfl]
          exact congrArg (fun a => b * b' * θ (t * t' * ι₀ a)) he

/-- The original unit section complex and the SAME Correction04 Hom row.
This is the concrete local receiver for the original S6 projection. -/
def originalCartierUnitStalkHomIso : EP ≅ HP :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (originalCartierUnitStalkHomTerm C hregular hdim w p hp j n).toModuleIso)
    (by
      intro n m hnm
      change n+1=m at hnm
      subst m
      exact cartierUnitStalkHomTerm_d C hregular hdim w p hp j n)


/-- Twice scalar extension of the actual evaluated common-right dual map. -/
def originalCartierStalkDualRight : EP ⟶ EB :=
  ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (commonTwistDualSheafRight (𝓞 K) C.dimension GI GO ιI))

/-- The two canonical Hom coordinates commute with the actual right map.
The equality is checked on the original two tensor factors, using the
accepted actual section-transpose formula, not a supplied square. -/
theorem originalCartierStalkHomIso_right :
    originalCartierStalkDualRight C hregular hdim w p hp j ≫
      (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom =
    (originalCartierUnitStalkHomIso C hregular hdim w p hp j).hom ≫ RH := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro b z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add]; rw [hz,hz']
  | tmul t z =>
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      intro b' v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add]; rw [hv,hv']
      | tmul t' v =>
          change
            originalCartierCommonStalkHomTerm C hregular hdim w p hp j n
              (b ⊗ₜ[T] (t ⊗ₜ[R₀]
                ((commonTwistDualSheafRightTermMap (𝓞 K) C.dimension GI GO ιI n).app V₀ z)))
              (b' ⊗ₜ[T] (t' ⊗ₜ[R₀] v)) =
            originalCartierUnitStalkHomTerm C hregular hdim w p hp j n
              (b ⊗ₜ[T] (t ⊗ₜ[R₀] z))
              (b' ⊗ₜ[T] (t' ⊗ₜ[R₀] ((rA).f n v)))
          rw [originalCartierCommonStalkHomTerm_tmul_tmul,
            originalCartierUnitStalkHomTerm_tmul_tmul]
          have h := commonTwistDualSheafRightTermMap_hom (𝓞 K) C.dimension GI GO ιI
            V₀ i₀ le_rfl n z
          have he := congrArg (fun g => (ωFrame).hom (g v)) h
          simp only [ModuleCat.comp_apply] at he
          exact congrArg (fun a => b * b' * θ (t * t' * ι₀ a)) he

local notation "Z" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B)
local notation "EPZ" => (EP).extend ComplexShape.embeddingUpNat
local notation "EQZ" => (EB).extend ComplexShape.embeddingUpNat
local notation "DP" => actualRRFrozenCorrectionDualP C hregular hdim w p hp j
local notation "DQZ" => actualRRFrozenCorrectionDualQ C hregular hdim w p hp j
local notation "dR" => actualRRFrozenCorrectionDualArrow C hregular hdim w p hp j

/-- Extension of the actual unit coordinate isomorphism, with the original
extension-by-zero functor, not a separate reindexed complex. -/
def originalCartierUnitStalkHomIsoZ : EPZ ≅ DP :=
  (Z).mapIso (originalCartierUnitStalkHomIso C hregular hdim w p hp j)

/-- Extension of the already constructed common coordinate isomorphism. -/
def originalCartierCommonStalkHomIsoZ : EQZ ≅ DQZ :=
  (Z).mapIso (originalCartierCommonStalkHomIso C hregular hdim w p hp j)

/-- Every nonnegative unit component keeps its actual extendXIso on both sides. -/
theorem originalCartierUnitStalkHomIsoZ_hom_f (n : ℕ) :
    (originalCartierUnitStalkHomIsoZ C hregular hdim w p hp j).hom.f (n : ℤ) =
      ((EP).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom ≫
        (originalCartierUnitStalkHomIso C hregular hdim w p hp j).hom.f n ≫
          ((HP).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv :=
  HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) rfl

/-- The unchanged common extension coordinate, exposed for the inr receiver. -/
theorem originalCartierCommonStalkHomIsoZ_hom_f (n : ℕ) :
    (originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j).hom.f (n : ℤ) =
      ((EB).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom ≫
        (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom.f n ≫
          ((HQ).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv :=
  HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) rfl

/-- The original evaluated right map, extended by zero. -/
def originalCartierStalkDualRightZ : EPZ ⟶ EQZ :=
  HomologicalComplex.extendMap (originalCartierStalkDualRight C hregular hdim w p hp j)
    ComplexShape.embeddingUpNat
local notation "rZ" => originalCartierStalkDualRightZ C hregular hdim w p hp j
local notation "eP" => originalCartierUnitStalkHomIsoZ C hregular hdim w p hp j
local notation "eQ" => originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j

/-- Strict same-map square after extension. In particular dR is the actual
Correction04 dual arrow, not an inferred or definitionally assumed sheaf arrow. -/
theorem originalCartierStalkHomIsoZ_right : rZ ≫ (eQ).hom = (eP).hom ≫ dR := by
  change (Z).map (originalCartierStalkDualRight C hregular hdim w p hp j) ≫
      (Z).map (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom =
    (Z).map (originalCartierUnitStalkHomIso C hregular hdim w p hp j).hom ≫ (Z).map RH
  rw [← Functor.map_comp, ← Functor.map_comp, originalCartierStalkHomIso_right]

/-- Literal mapping-cone map of the original two stalk Hom coordinates.
Its target is exactly the signed-cancellation owner's actual local dual cone. -/
def originalCartierStalkHomConeCoordinates :
    mappingCone rZ ⟶ actualRRFrozenCorrectionDualCone C hregular hdim w p hp j :=
  mappingCone.map rZ dR (eP).hom (eQ).hom
    (originalCartierStalkHomIsoZ_right C hregular hdim w p hp j)

/-- The actual common coordinate is the second summand, without a new sign. -/
@[reassoc] theorem originalCartierStalkHomConeCoordinates_inr :
    mappingCone.inr rZ ≫ originalCartierStalkHomConeCoordinates C hregular hdim w p hp j =
      (eQ).hom ≫ mappingCone.inr dR :=
  (mappingCone.triangleMap rZ dR (eP).hom (eQ).hom
    (originalCartierStalkHomIsoZ_right C hregular hdim w p hp j)).comm₂

/-- The original minus-first cone boundary and its shift are unchanged. -/
@[reassoc] theorem originalCartierStalkHomConeCoordinates_boundary :
    originalCartierStalkHomConeCoordinates C hregular hdim w p hp j ≫
      (mappingCone.triangle dR).mor₃ =
    (mappingCone.triangle rZ).mor₃ ≫ (eP).hom⟦(1 : ℤ)⟧' :=
  (mappingCone.triangleMap rZ dR (eP).hom (eQ).hom
    (originalCartierStalkHomIsoZ_right C hregular hdim w p hp j)).comm₃

end ArithCoh.Faltings.RiemannRochConstruction
