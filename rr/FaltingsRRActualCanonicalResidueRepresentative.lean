import FaltingsRRActualCanonicalResidueFrame

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. One selected literal dfG/fG vector
per original support point. The selection is from the genuine chart witnesses
and its proved geometric norm, NEVER from a trace value. The chart identity is
retained so the original trace consumer must apply to this exact same vector. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped Classical TensorProduct Topology
local macro "resPointLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resPointLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resPointLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (resPointLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resPointLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resPointLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (resPointLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((resPointLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (resPointOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "dG" => (resPointGreen% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w)
local notation "HG" => (resPointGreen% actualRRHorizontalPointOriginalGreenCoefficient)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w)
local notation "otherG" => (resPointFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w) j
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1


/-- Literal common-chart identity of the supported vector. No trace is part
of this property, and no normalization by an unknown scalar takes place. -/
def actualRRHorizontalGreenResidueRepresentative
    (v : GeometricComplexPointFibre (complexLine C₀ w.embedding S) (qj).val) : Prop :=
    ∃ (i : Fin (C.dimension + 1)) (a : chartRing C₀ w.embedding i)
      (r : principalRing C w.embedding i a) (k : C.regularImmersion.ι)
      (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
      (h : refinedChartMap C₀ w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
        complexFibreι C₀ w.embedding = b ≫ (conormalCover C k).ι)
      (qB : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
        (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
          (localizationMap C w.embedding i a r)))
      (t : ComplexFibreChartSectionRing C₀ w.embedding hSmooth qj),
      let W := (complexFibre C₀ w.embedding).basicOpen t
      let hW := (complexFibreChosenChart C₀ w.embedding hSmooth qj).isAffineOpen.basicOpen t
      ∃ (hRange : W ≤ (refinedChartMap C₀ w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
        (hWG : W ≤ UG) (x0 : ComplexFibreAffinePoint C₀ w.embedding W)
        (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C₀ w.embedding hSmooth qj W
          ((complexFibre C₀ w.embedding).basicOpen_le t) t rfl x0).target)
        (hqW : Set.range (qj).val ⊆ (W : Set (complexFibre C₀ w.embedding))),
        v =
          (actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth
            w (P w) (A w) (hConnected w) p hp omega_rel eOmega j i a r k b h qB
              W hW hWG hRange hqW)

/-- Choose the existing genuine representative and keep both its source
formula and its actual point norm. -/
def actualRRHorizontalGreenResiduePacket :
    {v : GeometricComplexPointFibre (complexLine C₀ w.embedding S) (qj).val //
      actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
        hSmooth w (P w) (A w) (hConnected w) qj v = otherG ∧
      actualRRHorizontalGreenResidueRepresentative C hregular hdim hSmooth
        P A hConnected omega_rel eOmega w p hp j v} := by
  obtain ⟨i,a,r,k,b,h,qB,t,hRange,hWG,x0,hzero,hqW,hn⟩ :=
    actualRRHorizontalGreenResidue_exists_normalizedRepresentative C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp j
  exact ⟨_, hn, ⟨i,a,r,k,b,h,qB,t,hRange,hWG,x0,hzero,hqW,rfl⟩⟩


/-- Positivity uses only the already established off-diagonal Green positivity. -/
theorem actualRRHorizontalOtherGreenProduct_pos : 0 < otherG := by
  change 0 < ∏ k : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length,
    if (primeHorizontalOrderedPoints C₀ E w.embedding)[k.val] =
        (primeHorizontalOrderedPoints C₀ E w.embedding)[j.val] then 1
    else complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
      (hConnected w) (primeHorizontalOrderedPoints C₀ E w.embedding)[k.val]
        (primeHorizontalOrderedPoints C₀ E w.embedding)[j.val]
  apply Finset.prod_pos
  intro k _
  split_ifs with h
  · exact zero_lt_one
  · exact complexFibreMultiplicativeGreen_pos C₀ w.embedding hSmooth
      (P w) (A w) (hConnected w) _ _ h

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _

/-- The existing point order, with only its literal list-length equality. -/
def actualRRHorizontalResidueOrder : J ≃ Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length :=
  (Fintype.equivFin J).trans (finCongr (by simp only [primeHorizontalOrderedPoints, List.length_ofFn]))

@[simp] theorem actualRRHorizontalResidueOrder_point (i : J) :
    (resPointOrdered% actualRRHorizontalOrderedPoint) C₀ hregular hdim p hp w.embedding
      (actualRRHorizontalResidueOrder C hregular hdim w p hp i) =
      primeHorizontalOriginalPoint C₀ E w.embedding i := by
  simp only [resPointOrdered% actualRRHorizontalOrderedPoint,
    actualRRHorizontalResidueOrder, primeHorizontalOrderedPoints, List.getElem_ofFn,
    Equiv.trans_apply, finCongr_apply, Equiv.symm_apply_apply]

/-- The SAME chosen vector, with its source support enumeration merely read
as the original field-embedding index. -/
def actualRRHorizontalCanonicalResidueVector (i : J) :
    GeometricComplexPointFibre (complexLine C₀ w.embedding S)
      (primeHorizontalOriginalPoint C₀ E w.embedding i).val := by
  have v := (actualRRHorizontalGreenResiduePacket C hregular hdim hSmooth P A hConnected
    omega_rel eOmega hcanonical w p hp
      (actualRRHorizontalResidueOrder C hregular hdim w p hp i)).val
  simpa only [actualRRHorizontalResidueOrder_point] using v

def actualRRHorizontalCanonicalResidueMultiplier (i : J) : ℝ :=
  (resPointFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
    (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := w.embedding) (hSmooth := hSmooth) (P := P w) (A := A w)
    (hConnected := hConnected w) (actualRRHorizontalResidueOrder C hregular hdim w p hp i)

theorem actualRRHorizontalCanonicalResidueVector_norm (i : J) :
    actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
      hSmooth w (P w) (A w) (hConnected w) (primeHorizontalOriginalPoint C₀ E w.embedding i)
      (actualRRHorizontalCanonicalResidueVector C hregular hdim hSmooth P A hConnected
        omega_rel eOmega hcanonical w p hp i) =
      actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth P A hConnected
        w p hp i := by
  have h := (actualRRHorizontalGreenResiduePacket C hregular hdim hSmooth P A hConnected
    omega_rel eOmega hcanonical w p hp
      (actualRRHorizontalResidueOrder C hregular hdim w p hp i)).property.1
  simpa only [actualRRHorizontalCanonicalResidueVector,
    actualRRHorizontalCanonicalResidueMultiplier, actualRRHorizontalResidueOrder_point] using h

theorem actualRRHorizontalCanonicalResidueMultiplier_pos (i : J) :
    0 < actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
      P A hConnected w p hp i :=
  actualRRHorizontalOtherGreenProduct_pos C hregular hdim hSmooth P A hConnected w p hp
    (actualRRHorizontalResidueOrder C hregular hdim w p hp i)

theorem actualRRHorizontalCanonicalResidueMultiplier_prod :
    (∏ i : J, actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
      P A hConnected w p hp i) =
      (actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C₀ E w.embedding))⁻¹ ^ 2 := by
  rw [← actualRRHorizontalResidueGreenProduct_eq_unitFactor C₀ w.embedding
    hSmooth (P w) (A w) (hConnected w) hregular hdim p hp]
  exact Equiv.prod_comp (actualRRHorizontalResidueOrder C hregular hdim w p hp) _

end ArithCoh.Faltings.RiemannRochConstruction
