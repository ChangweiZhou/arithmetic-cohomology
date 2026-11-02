import FaltingsRRActualHorizontalArithmeticGreenFibre
import FaltingsRRActualHorizontalPointGreenNorm
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import RequestProject.Archimedean.ComplexPointInsertion.CoreWeightedHermitian
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen

/-! SOURCE ONLY: off-support clause of the same original negative-prime metric.
All original Green factors remain present; arithmetic coordinate and equation
come from the accepted original local generator. No new norm theory. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualLocalGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)
  (e : (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local notation "E" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : IsAffine U.toScheme := hU
local instance : IsAffine (V).toScheme := hU.preimage i
local instance : Algebra (𝓞 K) S := (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance : IsIntegral (E).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_field C (E)
local instance : FiniteDimensional K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_finite C (E)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_separable C (E)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "t" => ((actualGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion (u) :=
  (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
local notation "q[" j "]" => (actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j
local notation "WI[" W "]" => (show (complexFibre C σ).affineOpens from
  ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩)
local notation "tA[" W "]" => ((u).appIso W.1).inv
  (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
    (homOfLE (le_top : W.1 ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance (T : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ T) :=
  affineSectionAlgebra (complexFibreMap C σ) T
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local macro "actualFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "actualLocalSupport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualLocalSupportKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- The same exact arithmetic equation becomes a unit when the original
chart misses EVERY original support component. Only accepted kernels are used. -/
private theorem actualRRHorizontalAffine_awayEquation_isUnit :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens),
      (∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1) →
      IsUnit (tA[W]) := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro W hAway
  have htop : (arithmeticComplexSupportInclusion C σ (E)).ker.ideal (WI[W]) = ⊤ := by
    rw [primeHorizontalActualSupport_ideal_iInf C (E) σ (WI[W])]
    exact iInf_eq_top.mpr fun b =>
      (actualLocalSupport% primeHorizontalOriginalPoint_ideal_top)
        C (E) σ (WI[W]) b (hAway b)
  have hspan := (actualLocalGenerator% actualRRHorizontalAffine_originalSupport_span)
    C p U e hdim hp hU σ hregular W
  exact Ideal.span_singleton_eq_top.mp (hspan.symm.trans htop)

/-- Evaluation of a unit uses precisely the original Cartier point lift,
restriction and ΓSpec scalar map. No nonzero scalar is assumed. -/
private theorem actualRRHorizontalAffine_unitEvaluation_ne_zero_receiver
    {X : Scheme.{0}} (W : X.affineOpens)
    (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hqW : Set.range q ⊆ (W.1 : Set X))
    (a₀ : Γ(X,W.1)) (ht : IsUnit a₀) :
    cartierPointEquationEvaluation W q hqW a₀ ≠ 0 := by
  apply IsUnit.ne_zero
  exact (((ht.map (X.presheaf.map (homOfLE (W.1.ι_image_le ⊤)).op).hom).map
    (W.1.ι.appIso ⊤).hom.hom).map ((cartierPointLift W q hqW).app ⊤).hom).map
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom

/-- Existing original arithmetic coordinates for an arbitrary original
complex point in this chart, not just a point of the prime support. -/
private def actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt
    (q : ComplexRationalPoint C σ) :=
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  fun (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
    (hqW : Set.range q.val ⊆ ((WI[W]).1 : Set (complexFibre C σ))) => by
      letI : IsAffine U.toScheme := hU
      have hqu : Set.range q.val ⊆ Set.range (u) :=
        hqW.trans (Set.image_subset_range (u) W.1)
      let qS := IsOpenImmersion.lift (u) q.val hqu
      let qU := qS ≫ Spec.map (CommRingCat.ofHom (s)) ≫ U.toScheme.isoSpec.inv
      have hqU : qU ≫ U.ι = q.val ≫ complexFibreι C σ := by
        calc
          qU ≫ U.ι = qS ≫ ((u) ≫ complexFibreι C σ) := by
            rw [(actualTensorChart% actualRRHorizontalAffine_originalTensorChart_first)
              C U hU σ]
            simp only [qU, Category.assoc]
          _ = _ := by simp only [qS, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact (actualFibre% actualRRArithmeticFibreCoordinate_receiver) (complexFibreι C σ)
        ((actualLines% actualRRPrimeNegative) C p) U e q.val qU hqU

#print axioms actualRRHorizontalAffine_awayEquation_isUnit
#print axioms actualRRHorizontalAffine_unitEvaluation_ne_zero_receiver
#print axioms actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt

private def actualRRHorizontalAffine_allOriginalGreenProduct
    (q : ComplexRationalPoint C σ) : ℝ :=
  ∏ k : Fin (primeHorizontalOrderedPoints C (E) σ).length,
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (q[k]) q

private theorem actualRRHorizontalAffine_allOriginalGreenProduct_pos
    (q : ComplexRationalPoint C σ)
    (hq : ∀ k : Fin (primeHorizontalOrderedPoints C (E) σ).length, q ≠ q[k]) :
    0 < actualRRHorizontalAffine_allOriginalGreenProduct
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) q := by
  apply Finset.prod_pos
  intro k _
  exact complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected (q[k]) q (hq k)

/-- Membership in the original chart excludes exactly the ordered original
points, by the already fixed List.ofFn enumeration. -/
private theorem actualRRHorizontalAffine_awayOrderedPoints
    (q : ComplexRationalPoint C σ) :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens),
      (∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1) →
      Set.range q.val ⊆ ((WI[W]).1 : Set (complexFibre C σ)) →
      ∀ k : Fin (primeHorizontalOrderedPoints C (E) σ).length, q ≠ q[k] := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro W hAway hqW k hqk
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C (E))
  letI : Fintype I := Fintype.ofFinite I
  have hk : q[k] ∈ primeHorizontalOrderedPoints C (E) σ := List.get_mem _ _
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hk
  apply hAway ((Fintype.equivFin I).symm b)
  rw [hb, ← hqk]
  exact hqW ⟨default,rfl⟩

/-- Local off-support value of the FULL original negative-prime Green metric.
The coordinate includes the exact original equation evaluation; the weight
is the product of ALL original point Green factors. -/
private def actualRRHorizontalAffine_originalPrimeAwayCore
    (q : ComplexRationalPoint C σ) :=
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  fun (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
    (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
      (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1)
    (hqW : Set.range q.val ⊆ ((WI[W]).1 : Set (complexFibre C σ))) =>
    geometricFibreWeightedHermitianCore
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRPrimeNegative) C p)) q.val
      ((actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt
        (C := C) (p := p) (U := U) (e := e) (hU := hU) (σ := σ) q W hqW).trans
        (LinearEquiv.smulOfNeZero ℂ ℂ (cartierPointEquationEvaluation (WI[W]) q.val hqW (tA[W]))
          (actualRRHorizontalAffine_unitEvaluation_ne_zero_receiver (WI[W]) q.val hqW (tA[W])
            (actualRRHorizontalAffine_awayEquation_isUnit
              (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
              (σ := σ) (hregular := hregular) W hAway))))
      (actualRRHorizontalAffine_allOriginalGreenProduct
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) q)
      (actualRRHorizontalAffine_allOriginalGreenProduct_pos
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) q
        (actualRRHorizontalAffine_awayOrderedPoints
          (C := C) (p := p) (U := U) (hdim := hdim) (hp := hp) (hU := hU)
          (σ := σ) (hregular := hregular) q W hAway hqW))

#print axioms actualRRHorizontalAffine_allOriginalGreenProduct_pos
#print axioms actualRRHorizontalAffine_awayOrderedPoints
#print axioms actualRRHorizontalAffine_originalPrimeAwayCore

end ArithCoh.Faltings.RiemannRochConstruction
