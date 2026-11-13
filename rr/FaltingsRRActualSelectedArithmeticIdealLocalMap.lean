import FaltingsRRActualArithmeticIdealLocalMap

/-!
SOURCE ONLY, UNCOMPILED. Application to the SAME selected arithmetic chart
inside actualRRCanonicalSelectedArithmeticIdealPointEquiv. There is no new
choice in the residue packet: its additional open can be intersected with
this open, or one can use the canonical stalk map exported below directly.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "selectedIdealLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "selectedIdealChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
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
  (p : (selectedIdealLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (selectedIdealLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (selectedIdealLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "Y" => complexFibre C₀ w.embedding
local notation "I" => (selectedIdealLines% actualRRPrimeNegative) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "F" => (PB).obj I
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((selectedIdealLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "q" => (primeHorizontalOrderedPoints C₀ E w.embedding)[j.val]
local notation "J" => (q).val.ker.toModules
local notation "aι" => (PB).map (immersionIdealInclusion (E).ι) ≫
  (pullbackUnitIso (complexFibreι C₀ w.embedding)).hom

/-- The existing choice, now retaining its local sheaf map. The tactic block
through htA is verbatim the one in the already fixed selected fibre map. -/
def actualRRCanonicalSelectedArithmeticIdealLocalData :
    Σ V : (Y).Opens, {a : (F).restrict V.ι ≅ (J).restrict V.ι //
      Set.range (q).val ⊆ (V : Set Y)} := by
  letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := w.embedding.toAlgebra
  let d := (selectedIdealGreen% actualRRHorizontalPointOriginalGreenData)
    (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected)
  let UG : (Y).affineOpens :=
    ⟨(Y).basicOpen d.1,
      (complexFibreChosenChart C₀ w.embedding hSmooth q).isAffineOpen.basicOpen d.1⟩
  have av := actualRRHorizontal_originalChart_available
    C₀ hregular hdim p hp w.embedding q UG.1 d.2.2.2.2.2.1
  choose U hU e W hqW hWG hAway using av
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  have hg := (selectedIdealUnit% actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation)
    (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := w.embedding) (hregular := hregular) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected) j W hAway hWG hqW
  let htA := Classical.choose (Classical.choose_spec hg)
  exact ⟨_, actualRRHorizontalAffine_originalArithmeticIdealIso
    C₀ p U e hdim hp hU w.embedding hregular j W hAway htA, hqW⟩

local notation "D" => actualRRCanonicalSelectedArithmeticIdealLocalData
  C hregular hdim hSmooth w P A hConnected p hp j

/-- Actual inclusion square of the SAME selected local map. -/
theorem actualRRCanonicalSelectedArithmeticIdealLocalData_inclusion :
    (D.2.1).hom ≫ (Scheme.Modules.restrictFunctor D.1.ι).map (q).val.ker.toModulesι ≫
      (Scheme.Modules.restrictUnitIso D.1.ι).hom =
    (Scheme.Modules.restrictFunctor D.1.ι).map aι ≫
      (Scheme.Modules.restrictUnitIso D.1.ι).hom := by
  unfold actualRRCanonicalSelectedArithmeticIdealLocalData
  dsimp only
  exact actualRRHorizontalAffine_originalArithmeticIdealIso_inclusion
    C₀ p _ _ hdim hp _ w.embedding hregular j _ _ _

/-- Fibre equality is to the named selected arithmetic map itself. It does
not merely identify the image of one vector or its norm. -/
theorem actualRRCanonicalSelectedArithmeticIdealLocalData_fibre :
    actualRRLocalIdealFibreIso F J D.1 D.2.1 (q).val
      (IsOpenImmersion.lift D.1.ι (q).val (by simpa using D.2.2))
      (IsOpenImmersion.lift_fac _ _ _) =
    actualRRCanonicalSelectedArithmeticIdealPointEquiv
      C hregular hdim hSmooth w P A hConnected p hp j := by
  unfold actualRRCanonicalSelectedArithmeticIdealLocalData
    actualRRCanonicalSelectedArithmeticIdealPointEquiv
  dsimp only
  exact actualRRHorizontalAffine_originalArithmeticIdealIso_fibre
    C₀ p _ _ hdim hp _ w.embedding hregular j _ _ _ _

/-- Literal point/stalk map needed by the local cone representative. The
canonical restriction-stalk maps eliminate the chosen open, but not the
original sheaf or original inclusion. -/
def actualRRCanonicalSelectedArithmeticIdealStalkIso :
    (F).presheaf.stalk ((q).val default) ≅ (J).presheaf.stalk ((q).val default) := by
  let x : D.1.toScheme := ⟨(q).val default, D.2.2 ⟨default, rfl⟩⟩
  exact (Scheme.Modules.restrictStalkNatIso D.1.ι x).symm.app F ≪≫
    (Scheme.Modules.toPresheaf D.1.toScheme ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso D.2.1 ≪≫
    (Scheme.Modules.restrictStalkNatIso D.1.ι x).app J

/-- No local residue/conormal normalization is assumed: this is exactly the
stalk image of the already proved inclusion square. -/
theorem actualRRCanonicalSelectedArithmeticIdealStalkIso_inclusion :
    (actualRRCanonicalSelectedArithmeticIdealStalkIso
      C hregular hdim hSmooth w P A hConnected p hp j).hom ≫
      (TopCat.Presheaf.stalkFunctor _ ((q).val default)).map
        ((Scheme.Modules.toPresheaf Y).map (q).val.ker.toModulesι) =
    (TopCat.Presheaf.stalkFunctor _ ((q).val default)).map
      ((Scheme.Modules.toPresheaf Y).map aι) := by
  unfold actualRRCanonicalSelectedArithmeticIdealStalkIso
    actualRRCanonicalSelectedArithmeticIdealLocalData
  dsimp only
  exact actualRRHorizontalAffine_originalArithmeticIdealStalkIso_inclusion
    C₀ p _ _ hdim hp _ w.embedding hregular j _ _ _ _

/-- The η-packet's original open and the already selected arithmetic open
have the same point in their literal intersection. No chart is selected here. -/
theorem actualRRCanonicalSelectedArithmeticIdeal_commonOpen
    (Wη : (Y).Opens) (hqη : Set.range (q).val ⊆ (Wη : Set Y)) :
    Set.range (q).val ⊆ ((Wη ⊓ D.1 : (Y).Opens) : Set Y) := by
  intro x hx
  exact ⟨hqη hx, D.2.2 hx⟩

end ArithCoh.Faltings.RiemannRochConstruction
