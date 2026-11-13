import FaltingsRRM5ceGreenCoordinates
import FaltingsRRHorizontalTraceFramePointTensor
import FaltingsRRM5ceGreenChartAnalytic
import RequestProject.Faltings.Calculus.ImmersionIdealAffineModule

/-! # M5ce-close, Green dictionary, step 2a (generic): coordinates of point values of sections

For `f : Y ⟶ X`, a complex point `p` of `Y` and a section `s` of an `𝒪_X`-module `M` on `U`
(`p` over `U`), `pv(s)` is the point value at `p` of the pull-back section `f^* s`
(`geometricComplexPointSection` of the adjunction unit).

* `m5ce_unitEval_pointSection`: the unit coordinate of the point value of a regular function
  `c` on `Y` is its evaluation `actualPointEvaluation p V c`.
* `m5ce_unitCoord_pointSection`: the unit coordinate (the two unit pull-backs) of `pv(b)`,
  `b ∈ Γ(X, U)`, is the evaluation of `f^* b`.
* `m5ce_unitHomCoord_pointSection`: for `φ : M ⟶ 𝒪_X`, the functional
  `unit coordinate ∘ (φ at p)` on `pv(s)` is the evaluation of `f^*(φ s)` (`pointMap_section`).
* `m5ce_tau_pointSection`: the canonical point tensor of two point values is the point value of
  the pure tensor section (`receiver_pointSection_tmul`, `m5ce_tensorCoordinate_tau`, and
  injectivity of the receiver).

No private declaration of another module is named in this file, except through the macro
`nrc%` (`actualRRLiteralTensorPointCoordinates_receiver`, `FaltingsRRActualSignedTensorScalarReceiver`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical TensorProduct

local macro "nst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nln%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nsgo%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nsgz%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPositiveSectionZeroIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nrc%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Generic
variable {X Y : Scheme.{0}}

/-- The point value of `f^* s`. -/
abbrev m5cePv (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y) (M : X.Modules) (U : X.Opens)
    (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(M, U)) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) p :=
  geometricComplexPointSection ((Scheme.Modules.pullback f).obj M) p (f ⁻¹ᵁ U) hU
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s)

/-- **The unit coordinate of the point value of a regular function is its evaluation.** -/
theorem m5ce_unitEval_pointSection (p : Spec (CommRingCat.of ℂ) ⟶ Y) (V : Y.Opens)
    (hr : Set.range p ⊆ (V : Set Y)) (c : Γ(Y, V)) :
    geometricComplexUnitFibreIso.hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map (pullbackUnitIso p).hom
        (geometricComplexPointSection (SheafOfModules.unit Y.ringCatSheaf) p V hr c)) =
      actualPointEvaluation p V hr c := by
  have htop : ⊤ ≤ p ⁻¹ᵁ V := fun x _ => hr ⟨x, rfl⟩
  have hnat := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (pullbackUnitIso p).hom).naturality (homOfLE htop).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      (SheafOfModules.unit Y.ringCatSheaf)).app V c)
  change geometricComplexUnitFibreIso.hom ((pullbackUnitIso p).hom.app ⊤
    (((Scheme.Modules.pullback p).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
      (homOfLE htop).op (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
        (SheafOfModules.unit Y.ringCatSheaf)).app V c))) = _
  change (pullbackUnitIso p).hom.app ⊤ _ = (Spec (CommRingCat.of ℂ)).presheaf.map
    (homOfLE htop).op ((pullbackUnitIso p).hom.app (p ⁻¹ᵁ V) _) at hnat
  erw [hnat]
  rw [originalPullbackUnit_scalar, geometricComplexUnitFibreIso_hom_apply]
  rfl

/-- **The unit coordinate of the point value of `f^* b`.** -/
theorem m5ce_unitCoord_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (b : Γ(X, U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso p) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      (m5cePv f p (SheafOfModules.unit X.ringCatSheaf) U hU b) =
    actualPointEvaluation p (f ⁻¹ᵁ U) hU (f.app U b) := by
  rw [Iso.toLinearEquiv_apply]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, ConcreteCategory.comp_apply]
  unfold m5cePv
  rw [pointMap_section, originalPullbackUnit_scalar, m5ce_unitEval_pointSection]

/-- **A unit-valued functional on point values.** -/
theorem m5ce_unitHomCoord_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M : X.Modules) (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(M, U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso p) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback p).map ((Scheme.Modules.pullback f).map φ))
        (m5cePv f p M U hU s)) =
    actualPointEvaluation p (f ⁻¹ᵁ U) hU (f.app U (φ.app U s)) := by
  rw [← m5ce_unitCoord_pointSection f p U hU]
  congr 1
  unfold m5cePv
  rw [pointMap_section, pullbackUnit_naturality]

/-- **The canonical point tensor of point values is the point value of the pure tensor.** -/
theorem m5ce_tau_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) p ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) p ≃ₗ[ℂ] ℂ)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (a : Γ(M, U))
    (b : Γ(N, U)) :
    m5ceTau f p M N hM hN (m5cePv f p M U hU a) (m5cePv f p N U hU b) =
      m5cePv f p (sheafTensor M N) U hU (sheafTensorSection M N U (a ⊗ₜ[Γ(X, U)] b)) := by
  apply ((nrc% actualRRLiteralTensorPointCoordinates_receiver) f p M N hM hN eM eN).injective
  rw [m5ce_tensorCoordinate_tau]
  exact (receiver_pointSection_tmul f p M N hM hN eM eN U hU a b).symm

end Generic

section Factors
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceSCTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : RR.Prime C) (q : ComplexRationalPoint C σ) (U : C.X.Opens)
  (hU : Set.range q.val ⊆ ((complexFibreι C σ ⁻¹ᵁ U : (complexFibre C σ).Opens) :
    Set (complexFibre C σ)))

/-- **The negative coordinate of a point value off the support**: the evaluation of the
ideal inclusion of the section. -/
theorem m5ce_negativeCoordinate_pointSection (hq : m5ceAway C hregular hdim σ p q)
    (e : Γ(RR.primeNegative C p, U)) :
    RR.PointGreenDatum.coordinate C σ
        (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
        (m5cePv (complexFibreι C σ) q.val (RR.primeNegative C p) U hU e) =
      actualPointEvaluation q.val (complexFibreι C σ ⁻¹ᵁ U) hU
        ((complexFibreι C σ).app U ((immersionIdealInclusion (RR.primeImmersion C p)).app U e)) := by
  have h := LinearMap.congr_fun
    (m5ce_negativeCoordinate_away C hregular hdim σ q p hSmooth P A hConnected hq)
    (m5cePv (complexFibreι C σ) q.val (RR.primeNegative C p) U hU e)
  rw [LinearEquiv.coe_coe] at h
  rw [h]
  unfold actualRRPrimeIdealPointFunctional
  exact m5ce_unitHomCoord_pointSection (complexFibreι C σ) q.val _
    (immersionIdealInclusion (RR.primeImmersion C p)) U hU e

/-- The evaluation coordinate `I_p ⊗ O(p) ≅ O` on a point value. -/
theorem m5ce_primeEvalCoordinate_pointSection
    (t : Γ(sheafTensor (RR.primeNegative C p) (RR.primePositive C hregular hdim p), U)) :
    m5cePrimeEvalCoordinate C hregular hdim σ q p
        (m5cePv (complexFibreι C σ) q.val _ U hU t) =
      actualPointEvaluation q.val (complexFibreι C σ ⁻¹ᵁ U) hU
        ((complexFibreι C σ).app U
          (((nln% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom.app U t)) := by
  have h := m5ce_unitHomCoord_pointSection (complexFibreι C σ) q.val _
    ((nln% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom U hU t
  rw [Iso.toLinearEquiv_apply] at h ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ConcreteCategory.comp_apply] at h ⊢
  exact h

/-- **The positive coordinate of a point value**, against any section `e` of `I_p`:
`χ₊(pv s) · χ₋(pv e) = ev(pv(e ⊗ s))`. -/
theorem m5ce_positiveCoordinate_pointSection (e : Γ(RR.primeNegative C p, U))
    (s : Γ(RR.primePositive C hregular hdim p, U)) :
    RR.PointGreenDatum.coordinate C σ
        (RR.primePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
        (m5cePv (complexFibreι C σ) q.val _ U hU s) *
      RR.PointGreenDatum.coordinate C σ
        (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
        (m5cePv (complexFibreι C σ) q.val _ U hU e) =
      actualPointEvaluation q.val (complexFibreι C σ ⁻¹ᵁ U) hU
        ((complexFibreι C σ).app U
          (((nln% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom.app U
            (sheafTensorSection _ _ U (e ⊗ₜ[Γ(C.X, U)] s)))) := by
  set χ := RR.PointGreenDatum.coordinate C σ
    (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
  set ψ := RR.PointGreenDatum.coordinate C σ
    (RR.primePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
  have hI := RR.primeNegative_locallyRankOne C hregular hdim p
  have hP := RR.primePositive_locallyRankOne C hregular hdim p
  have hψ : ∀ t, ψ t = (nst% actualRRPrimePositivePointCoordinates) C σ q hregular hdim p χ t := by
    intro t
    dsimp only [ψ, χ, RR.PointGreenDatum.coordinate, RR.primePositivePointGreenDatum,
      RR.primeNegativePointGreenDatum]
    rw [RR.primePositivePointGreenDatum_eq_1]
  rw [← m5ce_primeEvalCoordinate_pointSection C hregular hdim σ p q U hU,
    ← m5ce_tau_pointSection (complexFibreι C σ) q.val _ _ hI hP χ ψ U hU e s, hψ,
    m5ce_positiveCoordinate_eq]
  have htau : m5ceTau (complexFibreι C σ) q.val _ _ hI hP
      (m5cePv (complexFibreι C σ) q.val _ U hU e) (m5cePv (complexFibreι C σ) q.val _ U hU s) =
      χ (m5cePv (complexFibreι C σ) q.val _ U hU e) •
        m5ceTau (complexFibreι C σ) q.val _ _ hI hP (χ.symm 1)
          (m5cePv (complexFibreι C σ) q.val _ U hU s) := by
    apply ((nrc% actualRRLiteralTensorPointCoordinates_receiver) _ q.val _ _ hI hP χ ψ).injective
    rw [map_smul, m5ce_tensorCoordinate_tau, m5ce_tensorCoordinate_tau,
      LinearEquiv.apply_symm_apply, smul_eq_mul, one_mul]
  rw [htau, map_smul, smul_eq_mul, mul_comm]

/-! ### The unit section of `I_p` and the canonical section of `O(p)` -/

/-- **On an open missing the closure of `p`, `I_p` has the section `1`.** -/
theorem m5ce_negativeUnitSection
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) :
    ∃ e : Γ(RR.primeNegative C p, U),
      (show Γ(C.X, U) from (immersionIdealInclusion (RR.primeImmersion C p)).app U e) = 1 := by
  set i := RR.primeImmersion C p
  have hbot : i ⁻¹ᵁ U = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact (Set.disjoint_left.mp hUp hx ⟨x, rfl⟩).elim
  have h0 : (i.app U).hom 1 = 0 := by
    haveI : Subsingleton Γ(RR.primeClosure C p, i ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    exact Subsingleton.elim _ _
  refine ⟨(ArithCoh.Faltings.Calculus.immersionIdealSectionsIso i U).inv ⟨1, h0⟩, ?_⟩
  exact congrArg (fun φ => φ.hom ⟨1, h0⟩)
    (ArithCoh.Faltings.Calculus.immersionIdealSectionsIso_inv_inclusion i U)

/-- The canonical section `1_p` of `O(p)` on `U`. -/
def m5cePositiveSection : Γ(RR.primePositive C hregular hdim p, U) :=
  ((nsgz% positiveZeroWordIso) C hregular hdim p).hom.app U
    (Scheme.Modules.Hom.app ((nsgo% actualRRPrimeSingletonCanonicalSection) C hregular hdim p) U
      (1 : Γ(C.X, U)))

/-- **Contraction against `1_p`** is the ideal inclusion, on sections. -/
theorem m5ce_positiveSection_contraction (e : Γ(RR.primeNegative C p, U)) :
    ((nln% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom.app U
        (sheafTensorSection _ _ U (e ⊗ₜ[Γ(C.X, U)] m5cePositiveSection C hregular hdim p U)) =
      (immersionIdealInclusion (RR.primeImmersion C p)).app U e := by
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U e)
    (actualRRPrimeSingletonCanonicalSection_contraction C hregular hdim p)
  have hinv : Scheme.Modules.Hom.app (sheafTensorRightUnitIso (RR.primeNegative C p)).inv U e =
      sheafTensorSection (RR.primeNegative C p) (SheafOfModules.unit C.X.ringCatSheaf) U
        (e ⊗ₜ[Γ(C.X, U)] (1 : Γ(C.X, U))) := by
    apply (ConcreteCategory.bijective_of_isIso
      (Scheme.Modules.Hom.app (sheafTensorRightUnitIso (RR.primeNegative C p)).hom U)).1
    rw [(nsgz% positiveZeroRightUnit_tmul), one_smul]
    exact congrArg (fun a => Scheme.Modules.Hom.app a U e)
      (sheafTensorRightUnitIso (RR.primeNegative C p)).inv_hom_id
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  rw [hinv, sheafTensorSection_map] at h
  refine Eq.trans ?_ h
  rfl

/-- **Off the support, the positive coordinate of `1_p` is `1`.** -/
theorem m5ce_positiveCoordinate_one (hq : m5ceAway C hregular hdim σ p q)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) :
    RR.PointGreenDatum.coordinate C σ
        (RR.primePositivePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
        (m5cePv (complexFibreι C σ) q.val _ U hU (m5cePositiveSection C hregular hdim p U)) = 1 := by
  obtain ⟨e, he⟩ := m5ce_negativeUnitSection C p U hUp
  dsimp only at he
  have h1 := m5ce_positiveCoordinate_pointSection C hregular hdim σ hSmooth P A hConnected p q U hU
    e (m5cePositiveSection C hregular hdim p U)
  have h2 := m5ce_negativeCoordinate_pointSection C hregular hdim σ hSmooth P A hConnected p q U
    hU hq e
  rw [m5ce_positiveSection_contraction, he] at h1
  rw [he] at h2
  rw [h2, map_one, map_one, mul_one] at h1
  exact h1

/-- **Off the support, the negative coordinate of the unit section is `1`.** -/
theorem m5ce_negativeCoordinate_one (hq : m5ceAway C hregular hdim σ p q)
    (e : Γ(RR.primeNegative C p, U))
    (he : (show Γ(C.X, U) from (immersionIdealInclusion (RR.primeImmersion C p)).app U e) = 1) :
    RR.PointGreenDatum.coordinate C σ
        (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)
        (m5cePv (complexFibreι C σ) q.val (RR.primeNegative C p) U hU e) = 1 := by
  dsimp only at he
  rw [m5ce_negativeCoordinate_pointSection C hregular hdim σ hSmooth P A hConnected p q U hU hq e,
    he, map_one, map_one]

end Factors

end ArithCoh.Faltings.RiemannRochConstruction
