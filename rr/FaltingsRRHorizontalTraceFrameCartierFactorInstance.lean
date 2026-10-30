import FaltingsRRHorizontalTraceFrameCartierFactorFrame
import FaltingsRRHorizontalTraceFramePointNorms

/-! Phase A3, (R3) instance: the O(E) factor `ActualRRTraceFrameCartierFactor` at
every support point, from the frame ratio at the selected original chart. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Geom
open ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped TensorProduct
local macro "cfiLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiResidue%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualCanonicalGreenResidueVector
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cfiKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "dCoord" => (cfiGreen% ActualRRPointGreenDatum.coordinate)

namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierInstance
open TraceFrameCartierFrame

theorem linearEquiv_eq_of_symm_one {F : Type*} [AddCommGroup F] [Module ℂ F]
    (e₁ e₂ : F ≃ₗ[ℂ] ℂ) (h : e₁.symm 1 = e₂.symm 1) : e₁ = e₂ := by
  have hs : e₁.symm = e₂.symm := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext_ring h
  rw [← LinearEquiv.symm_symm e₁, hs, LinearEquiv.symm_symm]

theorem fibreCoord_transport {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) {X : Scheme.{0}}
    (ι : complexFibre C σ ⟶ X) (M : X.Modules)
    (F : ∀ q : ComplexRationalPoint C σ,
      GeometricComplexPointFibre ((Scheme.Modules.pullback ι).obj M) q.val ≃ₗ[ℂ] ℂ)
    (V : (complexFibre C σ).Opens) (s : Γ((Scheme.Modules.pullback ι).obj M, V))
    {q q' : ComplexRationalPoint C σ} (h : q' = q)
    (hr : Set.range q.val ⊆ (V : Set (complexFibre C σ)))
    (hr' : Set.range q'.val ⊆ (V : Set (complexFibre C σ))) :
    F q (geometricComplexPointSection _ q.val V hr s) =
      F q' (geometricComplexPointSection _ q'.val V hr' s) := by
  subst h; rfl

theorem ptEval_sectionEvaluation {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (W₁ : (complexFibre C σ).Opens) (q : ComplexRationalPoint C σ) (hc : q.val default ∈ W₁)
    (q' : Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ) (hq' : q' = q.val)
    (h : Set.range q' ⊆ (W₁ : Set (complexFibre C σ))) (l : Γ(complexFibre C σ, W₁)) :
    ptEval q' W₁ h l = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ W₁ q hc) l := by
  have hfac : (complexRationalPointLift C σ W₁ q hc).1 ≫ W₁.ι = q' := by
    rw [hq']
    exact congrArg Subtype.val (complexRationalPointLift_inclusion C σ W₁ q hc)
  rw [sectionEval_eq (complexFibreMap C σ) W₁ (complexRationalPointLift C σ W₁ q hc)
    (by rw [hfac]; exact h) l]
  exact ptEval_congr hfac.symm W₁ h _ l

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierInstance

namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCartierFrame TraceFrameCartierInstance
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (cfiLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (cfiLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (cfiLines% actualRRPrimeClosure_isIntegral) C₀ p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_field C₀ (E)
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_finite C₀ (E)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ (E)) :=
  primeHorizontalGenericField_separable C₀ (E)
local notation "I" => (cfiLines% actualRRPrimeNegative) C₀ p
local notation "iP" => (cfiLines% actualRRPrimeImmersion) C₀ p
local notation "ιw" => complexFibreι C₀ w.embedding
local notation "Y" => complexFibre C₀ w.embedding
local notation "q[" j "]" => (cfiOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "dI[" q "]" => (cfiGreen% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q

/-- The selected arithmetic point equivalence is the at-chart one for the chart
chosen in its definition. -/
theorem actualRRCanonicalSelected_exists_chart
    (j : Fin (primeHorizontalOrderedPoints C₀ (E) w.embedding).length) :
    letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Algebra K ℂ := w.embedding.toAlgebra
    ∃ (U : C.X.Opens) (hU : IsAffineOpen U)
      (e : (immersionIdealSheaf iP).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf),
      letI : IsAffine U.toScheme := hU
      letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
        (U.ι ≫ C.f).sectionsAlgebra ⊤
      letI : IsOpenImmersion ((cfiChart% actualRRHorizontalAffine_originalTensorChart)
          C₀ U hU w.embedding) :=
        (cfiChart% actualRRHorizontalAffine_originalTensorChart_open) C₀ U hU w.embedding
      ∃ (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).affineOpens)
        (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C₀ (E)),
          primeHorizontalOriginalPoint C₀ (E) w.embedding b ≠ q[j] →
            (primeHorizontalOriginalPoint C₀ (E) w.embedding b).val default ∉
              ((cfiChart% actualRRHorizontalAffine_originalTensorChart) C₀ U hU w.embedding ''ᵁ W.1))
        (hWG : (cfiChart% actualRRHorizontalAffine_originalTensorChart) C₀ U hU w.embedding ''ᵁ W.1 ≤
          (complexFibre C₀ w.embedding).basicOpen
            ((cfiPoint% actualRRHorizontalPointOriginalGreenData)
              (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
              (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
              (hConnected := hConnected)).1)
        (hqW : Set.range (q[j]).val ⊆
          (((cfiChart% actualRRHorizontalAffine_originalTensorChart) C₀ U hU w.embedding ''ᵁ W.1 :
            (Y).Opens) : Set (Y))),
        actualRRCanonicalSelectedArithmeticIdealPointEquiv
            C hregular hdim hSmooth w P A hConnected p hp j =
          (cfiResidue% actualRRCanonicalSelectedArithmeticIdealPointEquivAtChart)
            C hregular hdim hSmooth w P A hConnected p hp U hU e j W hAway hWG hqW := by
  let av := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_3 C hregular hdim hSmooth w P A hConnected p hp j
  let U0 := Classical.choose av
  let x0 := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_18 C hregular hdim hSmooth w P A hConnected p hp j av
  let hU0 := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_10 C hregular hdim hSmooth w P A hConnected p hp j U0 x0
  let x1 := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_13 C hregular hdim hSmooth w P A hConnected p hp j U0 x0
  let e0 := Classical.choose x1
  let x2 := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_9 C hregular hdim hSmooth w P A hConnected p hp j U0 hU0 x1
  let W0 := Classical.choose x2
  let x3 := actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_8 C hregular hdim hSmooth w P A hConnected p hp j U0 hU0 x2
  exact ⟨U0, hU0, e0, W0, actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_4 C hregular hdim hSmooth w P A hConnected p hp j U0 hU0 W0 x3,
    actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_5 C hregular hdim hSmooth w P A hConnected p hp j U0 hU0 W0 x3, actualRRCanonicalSelectedArithmeticIdealPointEquiv._proof_6 C hregular hdim hSmooth w P A hConnected p hp j U0 hU0 W0 x3, rfl⟩

/-- At a support point the negative datum coordinate is the Green coordinate of
the selected arithmetic point equivalence. -/
theorem actualRRNegativeCoordinate_at_support
    (j : Fin (primeHorizontalOrderedPoints C₀ (E) w.embedding).length)
    (x : GeometricComplexPointFibre ((Scheme.Modules.pullback ιw).obj I) (q[j]).val) :
    dCoord (dI[q[j]]) x =
      (cfiPoint% actualRRHorizontalPointOriginalGreenCoordinates)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
          (hConnected := hConnected)
        (actualRRCanonicalSelectedArithmeticIdealPointEquiv
          C hregular hdim hSmooth w P A hConnected p hp j x) := by
  have h1 := actualRRCanonicalGreenIdealVector_at_support C hregular hdim hSmooth w P A
    hConnected p hp j
  unfold actualRRCanonicalGreenIdealVector at h1
  rw [linearEquiv_eq_of_symm_one _ _ h1,
    actualRRCanonicalSelectedArithmeticIdealPointEquiv_coordinate, LinearEquiv.trans_apply]

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCartierFrame TraceFrameCartierInstance
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : ((cfiLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (cfiLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (cfiLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => immersionIdealSheaf (E).ι
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
attribute [local instance] coordinateAlgebra
local instance cfiGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance cfiGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance cfiGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
variable (w : InfinitePlace K)
  (i : actualHorizontalResidueSupportIndex C
    ((cfiLines% actualRRHorizontalCartier) C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding)
local notation "qi" => primeHorizontalOriginalPoint C₀ E w.embedding i
local notation "Wc" => actualRRCartierFactorOpen C hregular hdim hSmooth p hp w i
local notation "xc" => (frrResidueChart C E).k.2.2
local notation "ιw" => complexFibreι C₀ w.embedding
local notation "hWc" => actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i
local notation "q[" j "]" => (cfiOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Ug" => (complexFibre C₀ w.embedding).basicOpen
  (actualRRCartierFactorPrincipal C hregular hdim hSmooth p hp w i)

set_option maxHeartbeats 2000000 in
/-- **(R3)** The O(E) factor at a support point. -/
theorem actualRRTraceFrameCartierFactor_holds :
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w i := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp
    ((cfiKernel% primeHorizontalOriginalPoint_mem_ordered) C₀ E w.embedding i)
  have hj' : q[j] = qi := hj
  obtain ⟨U, hU, e, W, hAway, hWG, hqW, hsel⟩ := actualRRCanonicalSelected_exists_chart
    C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp j
  let sx := CanonicalCartierTensor.cartierFrame C E xc Wc hWc
  have hx : Set.range (q[j]).val ⊆ ((ιw ⁻¹ᵁ Wc : (complexFibre C₀ w.embedding).Opens) :
      Set (complexFibre C₀ w.embedding)) :=
    hj' ▸ actualRRCartierFactorFrame_range C hregular hdim p hp hSmooth w i
  have hV : Set.range ((q[j]).val ≫ ιw) ⊆ (Wc : Set C.X) := by
    rintro _ ⟨x, rfl⟩
    exact hx ⟨x, rfl⟩
  have hO : Set.range (q[j]).val ⊆ (Ug : Set (complexFibre C₀ w.embedding)) := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default, hj']
    exact (actualRRCartierFactorPrincipal_spec C hregular hdim hSmooth p hp w i).1
  obtain ⟨W₁, h₁G, h₁V, h₁O, hq₁, l, h1, h2⟩ := actualRRCartierFactor_frameRatio_atChart
    C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp U hU e j W hAway hWG hqW
    Wc sx hV hx Ug hO
  have hc₁ : (actualHorizontalResidueSupportPoint C E w.embedding i).val default ∈ W₁ := by
    have h := hq₁ ⟨default, rfl⟩
    rw [hj'] at h
    exact h
  refine actualRRTraceFrameCartierFactor_of_frameCoordinate C hregular hdim p hp hSmooth P A
    hConnected w i j hj' W₁ h₁G h₁O hc₁ l ?_ ?_
  · have hamb := CanonicalTensorPoleMetric.actualCartierFrameAmbientLift_lifts C E w.embedding
      hSmooth (actualRRCartierFactorChart C hregular hdim hSmooth p hp w i) xc hWc
    change affineSectionRestriction h₁O (resO _ ((ιw).app Wc (C.embedding.app
      (actualRRCartierFactorChart C hregular hdim hSmooth p hp w i).V
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E w.embedding hSmooth
        (actualRRCartierFactorChart C hregular hdim hSmooth p hp w i) xc hWc)))) =
      l * (complexFibre C₀ w.embedding).presheaf.map (homOfLE h₁G).op _
    rw [hamb, ← h1]
    simp only [affineSectionRestriction, resO]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · have hT : dCoord ((cfiGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim
          w.embedding hSmooth (P w) (A w) (hConnected w) p qi)
          (actualRRCartierFactorFramePoint C hregular hdim p hp hSmooth w i) =
        dCoord ((cfiGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim
          w.embedding hSmooth (P w) (A w) (hConnected w) p (q[j]))
          (geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj I) (q[j]).val
            (ιw ⁻¹ᵁ Wc) hx
            (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app I).app Wc sx)) :=
      fibreCoord_transport C₀ w.embedding ιw I
        (fun q => dCoord ((cfiGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim
          w.embedding hSmooth (P w) (A w) (hConnected w) p q)) (ιw ⁻¹ᵁ Wc) _ hj'
        (actualRRCartierFactorFrame_range C hregular hdim p hp hSmooth w i) hx
    have hE := ptEval_sectionEvaluation C₀ w.embedding W₁
      (actualHorizontalResidueSupportPoint C E w.embedding i) hc₁ (q[j]).val
      (congrArg Subtype.val hj') hq₁ l
    rw [hT, actualRRNegativeCoordinate_at_support C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp j, hsel]
    exact congrArg norm (h2.trans hE)

/-- **(R3)** All O(E) factors. -/
theorem actualRRTraceFrameCartierFactors_holds :
    ActualRRTraceFrameCartierFactors C hregular hdim hSmooth P A hConnected :=
  fun p hp w i => actualRRTraceFrameCartierFactor_holds C hregular hdim p hp hSmooth P A
    hConnected w i

end ArithCoh.Faltings.RiemannRochConstruction
