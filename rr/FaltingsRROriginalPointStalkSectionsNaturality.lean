import FaltingsRRPointOriginalData36

/-! SOURCE ONLY, UNCOMPILED. Naturality of the SAME Data36 affine pullback
section comparison for an arbitrary original arithmetic ambient module map.
The target remains genuine sections on Spec of the original ambient stalk.
This only applies the original affine unit and restriction naturality; it
asserts no new point-frame, Ext comparison, or trace identity. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.PNSerre ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Archimedean.H1BaseChange
open scoped Classical TensorProduct ChangeOfRings
local macro "stalk36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- The fixed arithmetic chart comparison commutes with the original map. Its underlying maps are only the original presheaf restrictions. -/
private theorem originalPointStalkChartSections_natural (k : J)
    {N N' : (space (𝓞 K) C.dimension).Modules} (g : N ⟶ N') :
    (moduleSpecΓFunctor (R := Γ(space (𝓞 K) C.dimension,
      (stalk36% originalPointArithmeticChart) C E σ k))).map
        ((Scheme.Modules.restrictFunctor
          ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec).map g) ≫
      (affineOpenSectionsIso N' ((stalk36% originalPointArithmeticChart) C E σ k)
        ((stalk36% originalPointArithmeticChartAffine) C E σ k)).hom =
    (affineOpenSectionsIso N ((stalk36% originalPointArithmeticChart) C E σ k)
      ((stalk36% originalPointArithmeticChartAffine) C E σ k)).hom ≫
        s3bAffineSectionMap ((stalk36% originalPointArithmeticChart) C E σ k) g := by
  apply ModuleCat.hom_ext
  ext s
  dsimp only [affineOpenSectionsIso,originalAffineSectionsLinearIso,
    Iso.trans_hom,Functor.mapIso_hom,ModuleCat.comp_apply]
  simp only [Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictAppIso,Scheme.Modules.restrict_map,
    Iso.trans_hom,ModuleCat.comp_apply]
  simp only [← CategoryTheory.NatTrans.naturality_apply]

/-- The genuine affine pullback-section unit is natural in the original
map; no caller-supplied pairing or normalization occurs. -/
private theorem originalPointStalkPullbackUnit_natural (k : J)
    {N N' : (space (𝓞 K) C.dimension).Modules} (g : N ⟶ N') :
    affinePullbackSectionsUnit
      (CommRingCat.ofHom ((stalk36% originalPointCombinedStalkScalar) C E σ k))
      (N.restrict ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec) ≫
      (ModuleCat.restrictScalars ((stalk36% originalPointCombinedStalkScalar) C E σ k)).map
        ((stalk36% originalPointStalkGeometricSectionMap) C E σ k g) =
    (moduleSpecΓFunctor (R := Γ(space (𝓞 K) C.dimension,
      (stalk36% originalPointArithmeticChart) C E σ k))).map
      ((Scheme.Modules.restrictFunctor
        ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec).map g) ≫
      affinePullbackSectionsUnit
        (CommRingCat.ofHom ((stalk36% originalPointCombinedStalkScalar) C E σ k))
        (N'.restrict ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec) := by
  dsimp only [affinePullbackSectionsUnit,(stalk36% originalPointStalkGeometricSectionMap)]
  have hn := (ArithCoh.RelativeCanonical.affinePushforwardSectionsNatIso
    (CommRingCat.ofHom ((stalk36% originalPointCombinedStalkScalar) C E σ k))).hom.naturality
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        ((stalk36% originalPointCombinedStalkScalar) C E σ k)))).map
        ((Scheme.Modules.restrictFunctor
          ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec).map g))
  simp only [Functor.comp_map] at hn
  rw [Category.assoc,← hn]
  rw [← Functor.map_comp_assoc]
  rw [← (Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map (CommRingCat.ofHom
      ((stalk36% originalPointCombinedStalkScalar) C E σ k)))).unit.naturality]
  simp only [Functor.map_comp,Functor.id_map,Category.assoc]

/-- SAME original localized module map, between genuine geometric sections. Both nested scalar units and every coefficient are retained. -/
theorem originalPointStalkGeometricSectionsIso_natural (k : J)
    {N N' : (space (𝓞 K) C.dimension).Modules}
    [(N.restrict ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec).IsQuasicoherent]
    [(N'.restrict ((stalk36% originalPointArithmeticChartAffine) C E σ k).fromSpec).IsQuasicoherent]
    (g : N ⟶ N') :
    (ModuleCat.extendScalars ((stalk36% originalPointStalkScalar) C E σ k)).map
      ((ModuleCat.extendScalars ((stalk36% originalPointAffineScalar) C E σ k)).map
        (s3bAffineSectionMap ((stalk36% originalPointArithmeticChart) C E σ k) g)) ≫
        ((stalk36% originalPointStalkGeometricSectionsIso) C E σ k N').hom =
    ((stalk36% originalPointStalkGeometricSectionsIso) C E σ k N).hom ≫
      (stalk36% originalPointStalkGeometricSectionMap) C E σ k g := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a s =>
    have hs := congrArg (fun g => g
      ((affineOpenSectionsIso N ((stalk36% originalPointArithmeticChart) C E σ k)
        ((stalk36% originalPointArithmeticChartAffine) C E σ k)).inv s))
      (originalPointStalkPullbackUnit_natural C E σ k g)
    have hc := congrArg (fun g => g
      ((affineOpenSectionsIso N ((stalk36% originalPointArithmeticChart) C E σ k)
        ((stalk36% originalPointArithmeticChartAffine) C E σ k)).inv s))
      (originalPointStalkChartSections_natural C E σ k g)
    have hc' := congrArg
      (affineOpenSectionsIso N' ((stalk36% originalPointArithmeticChart) C E σ k)
        ((stalk36% originalPointArithmeticChartAffine) C E σ k)).inv hc
    simp only [ModuleCat.comp_apply,Iso.inv_hom_id_apply,Iso.hom_inv_id_apply] at hc'
    rw [hc'] at hs
    simpa only [ModuleCat.ExtendScalars.map_tmul,TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul',map_smul,ModuleCat.comp_apply,
      (stalk36% originalPointStalkGeometricSectionsIso_one_tmul)] using
      congrArg (fun v => (stalk36% originalPointStalkScalar) C E σ k a • v) hs.symm


end ArithCoh.Faltings.RRPointOriginalApplication
