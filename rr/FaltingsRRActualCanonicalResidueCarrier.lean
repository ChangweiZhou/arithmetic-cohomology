import FaltingsRRActualCanonicalResidueMetric
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.SerreLambda.LineInverseCoherence
import FaltingsRRActualPrimeInverseEvaluation

/- PRIVATE SOURCE-ONLY. The residue-metrized supported line is literally the
S6 target omegaAdj tensor original lineInverse(I_E). This file transports it
through the EXISTING evaluation-normalized inverse-frame map to O(omega) tensor the SAME fixed
positive prime used by the metric fold. No abstract isometry is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Geom
open scoped TensorProduct
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration ArithCoh.Archimedean
local macro "resCarrierInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resCarrierLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (resCarrierLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (resCarrierLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local notation "I" => immersionIdealSheaf (E).ι
local notation "Pp" => (resCarrierLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (resCarrierLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p

/-- The actual map from the S6 inverse into the fixed prime's ORIGINAL
inverse frames. The existing pairing-to-inverse construction retains evaluation
on all local sections, rather than merely supplying an inverse-line iso. -/
def actualRRHorizontalInverseToFixedFrames :=
  let c := commonFrames I I (E).cartier (E).cartier
  pairingToInverseHom (lineInverseSectionPairing I (E).cartier) c.U c.B

private theorem actualRRHorizontalInverseToFixedFrames_isIso :
    IsIso (actualRRHorizontalInverseToFixedFrames C hregular hdim p hp) := by
  let c := commonFrames I I (E).cartier (E).cartier
  let U := lineInverseCover I (E).cartier
  let A := lineInverseOriginalCoordinates I (E).cartier
  let V : C.X × C.X → C.X.Opens := fun z => c.U z.1 ⊓ U z.2
  have hV : (⨆ z, V z) = ⊤ := by
    apply top_unique
    intro x _
    have h1 : x ∈ ⨆ i, c.U i := by rw [c.iSup_eq_top]; trivial
    have h2 : x ∈ ⨆ k, U k := by rw [lineInverseCover_covers]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i,k),hi,hk⟩
  change IsIso (pairingToInverseHom (lineInverseSectionPairing I (E).cartier) c.U c.B)
  apply pairingToInverseHom_isIso (lineInverseSectionPairing I (E).cartier) c.U c.B
    V hV Prod.fst (fun _ => inf_le_left)
  intro z W hW
  let eB := (c.B z.1).e W (hW.trans inf_le_left)
  let eA := (A z.2).e W (hW.trans inf_le_right)
  let eJ := chartSections (inverseLineFrameCocycle U A) z.2
    (hW.trans inf_le_right)
  let u : Γ(I,W) := eB.symm 1
  let e : Γ(lineInverse I (E).cartier,W) ≃ₗ[Γ(C.X,W)] Γ(C.X,W) :=
    eJ.trans (eB.symm.trans eA)
  have he : (lineInverseSectionPairing I (E).cartier).app W u = e.toLinearMap := by
    ext v
    rw [lineInverseSectionPairing_coordinates I (E).cartier z.2 W (hW.trans inf_le_right)]
    change eA u * eJ v = eA (eB.symm (eJ v))
    have hv : eB.symm (eJ v) = eJ v • u := by
      change eB.symm (eJ v) = eJ v • eB.symm 1
      simpa only [smul_eq_mul, mul_one] using (eB.symm.map_smul (eJ v) 1)
    rw [hv, map_smul, smul_eq_mul, mul_comm]
  change Function.Bijective ((lineInverseSectionPairing I (E).cartier).app W u)
  rw [he]
  exact e.bijective

/-- Exact normalized inverse comparison. Its map is constructed from the
original section pairing; no separate scalar or isometry is chosen. -/
def actualRRHorizontalInverseFixedPositiveIso : lineInverse I (E).cartier ≅ Pp := by
  letI := actualRRHorizontalInverseToFixedFrames_isIso C hregular hdim p hp
  exact asIso (actualRRHorizontalInverseToFixedFrames C hregular hdim p hp) ≪≫
    ((resCarrierInverse% actualRRPrimeSameFrameInverseIso) C₀ hregular hdim p).symm

/-- The actual map preserves the original inverse evaluation on EVERY open.
The fixed-frame coordinate is computed after the existing same-cocycle iso. -/
theorem actualRRHorizontalInverseFixedPositiveIso_pairing
    (W : C.X.Opens) (x : Γ(I,W)) (y : Γ(lineInverse I (E).cartier,W)) :
    let c := commonFrames I I (E).cartier (E).cartier
    (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W x
      (((resCarrierInverse% actualRRPrimeSameFrameInverseIso) C₀ hregular hdim p).hom.app W
        ((actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp).hom.app W y)) =
    (lineInverseSectionPairing I (E).cartier).app W x y := by
  let c := commonFrames I I (E).cartier (E).cartier
  let e := (resCarrierInverse% actualRRPrimeSameFrameInverseIso) C₀ hregular hdim p
  let g := actualRRHorizontalInverseToFixedFrames C hregular hdim p hp
  change (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W x
    (e.hom.app W (e.inv.app W (g.app W y))) = _
  have he := congrArg (fun u => u.app W (g.app W y)) e.inv_hom_id
  change e.hom.app W (e.inv.app W (g.app W y)) = g.app W y at he
  rw [he]
  exact pairingToInverseHom_evaluation (lineInverseSectionPairing I (E).cartier)
    c.U c.B c.iSup_eq_top W x y

/-- Generic form: transport along an equality of cocycles does not change
chart coordinates. -/
private theorem actualRRChartSections_eqToIso {X : Scheme.{0}} {ι : Type}
    {U : ι → X.Opens} {g g' : ChartCocycle U} (h : g = g') (i : ι)
    (W : X.Opens) (hW : W ≤ U i) (z : Γ(chartModule U g, W)) :
    chartSections g' i hW ((eqToIso (congrArg (chartModule U) h)).hom.app W z) =
      chartSections g i hW z := by
  subst h
  rfl

/-- Same-cocycle transport preserves the literal original inverse coordinate;
only equality transport occurs here, not a change of frame by a unit. -/
private theorem actualRRHorizontalSameFrameInverse_coordinate
    (i : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames I I (E).cartier (E).cartier).U i)
    (z : Γ(Pp,W)) :
    let c := commonFrames I I (E).cartier (E).cartier
    chartSections (inverseLineFrameCocycle c.U c.B) i hW
      (((resCarrierInverse% actualRRPrimeSameFrameInverseIso) C₀ hregular hdim p).hom.app W z) =
      chartSections (cocycleInv c.cocG) i hW z := by
  let c := commonFrames I I (E).cartier (E).cartier
  have h := (resCarrierInverse% actualRRPrimeInverseCocycle_eq) C₀ hregular hdim p
  change chartSections (inverseLineFrameCocycle c.U c.B) i hW
    ((eqToIso (congrArg (chartModule c.U) h)).hom.app W z) = _
  exact actualRRChartSections_eqToIso h i W hW z

/-- The evaluation-normalized map feeds the SAME original fixed-prime tensor
evaluation. In particular the original ideal generator and its original inverse
still pair to one; no new common-frame normalization is supplied. -/
theorem actualRRHorizontalInverseFixedPositiveIso_original_evaluation
    (i : C.X) (W : C.X.Opens)
    (hW : W ≤ (commonFrames I I (E).cartier (E).cartier).U i)
    (x : Γ(I,W)) (y : Γ(lineInverse I (E).cartier,W)) :
    ((resCarrierLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom.app W
      (sheafTensorSection I Pp W
        (x ⊗ₜ[Γ(C.X,W)]
          (actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp).hom.app W y)) =
      (lineInverseSectionPairing I (E).cartier).app W x y := by
  let c := commonFrames I I (E).cartier (E).cartier
  have h1 := (resCarrierInverse% actualRRPrimeNegativePositiveIso_section_coordinates)
    C₀ hregular hdim p i W hW x
    ((actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp).hom.app W y)
  refine h1.trans ?_
  have h := actualRRHorizontalInverseFixedPositiveIso_pairing
    C hregular hdim p hp W x y
  have h3 := actualRRHorizontalSameFrameInverse_coordinate C hregular hdim p hp i W hW
    ((actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp).hom.app W y)
  dsimp only at h h3
  rw [inverseLineSectionPairing_coordinates _ _ _ i W hW, h3] at h
  exact h

variable (omega_rel : (resCarrierLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resCarrierLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
local notation "Lω" => (resCarrierLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C I (E).cartier

/-- Original S6 target on the actual horizontal prime, with exact factor order. -/
def actualRRHorizontalSerreWordPositiveIso : S ≅ sheafTensor Lω Pp :=
  sheafTensorIso eOmega.symm (actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap (C.toProjectiveFlatRelativeCurve))) (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (FP : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))

/-- No separately supplied supported norm: this is the exact canonical word
and fixed-prime metric evaluated after their original sheaf map. -/
def actualRRHorizontalCanonicalResiduePointNorm (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre (complexLine C₀ w.embedding S) q.val) : ℝ :=
  let e := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso
        (actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega)))).toLinearEquiv
  actualRRCanonicalPositiveTensorPointNorm C₀ hregular hdim hSmooth w FP A hConnected
    omega_rel p q (e v)

end ArithCoh.Faltings.RiemannRochConstruction
