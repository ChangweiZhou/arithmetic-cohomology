import FaltingsRRVerticalPowerCoherence

noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "coherenceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualComplexFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "coherenceCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail_arithmeticIso"
  err.flush : IO Unit)


private theorem verticalTensorUnitTail_arithmeticIso {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G H : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (hH : LocallyRankOne H) (a : F ≅ G)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    verticalTensorUnitTail f F H hF hH ((Scheme.Modules.pullback f).mapIso a ≪≫ eG) =
      (Scheme.Modules.pullback f).mapIso (sheafTensorIso a (Iso.refl H)) ≪≫
        verticalTensorUnitTail f G H hG hH eG := by
  let cF := commonFrames F H hF hH
  let cG := commonFrames G H hG hH
  let U : X → X.Opens := fun i => cF.U i ⊓ cG.U i
  have hU : (⨆ i, U i) = ⊤ :=
    top_unique fun i _ => Opens.mem_iSup.mpr ⟨i, cF.mem i, cG.mem i⟩
  apply Iso.ext
  apply (coherenceCore% verticalTensorPullback_hom_ext) f F H U
    (fun i => (cF.A i).mono inf_le_left) (fun i => (cF.B i).mono inf_le_left) hU _
  intro i x y
  change (verticalTensorUnitTail f F H hF hH _).hom.app _ _ =
    (verticalTensorUnitTail f G H hG hH eG).hom.app _
      (((Scheme.Modules.pullback f).map (sheafTensorMap a.hom (𝟙 H))).app _ _)
  rw [(coherenceCore% verticalTensorUnitTail_section) f F H _ _ _ i (U i) inf_le_left,
    pullbackUnit_naturality, sheafTensorSection_map,
    (coherenceCore% verticalTensorUnitTail_section) f G H _ _ _ i (U i) inf_le_right]
  change (show Γ(Y,f ⁻¹ᵁ U i) from eG.hom.app _
    (((Scheme.Modules.pullback f).map a.hom).app _ _)) • _ = _
  rw [pullbackUnit_naturality]
  rfl

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalComm_section"
  err.flush : IO Unit)


theorem verticalComm_section {X : Scheme.{0}}
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (i : X) (W : X.Opens) (hW : W ≤ (commonFrames F G hF hG).U i)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (tensorCommLineIso F G hF hG).hom.app W
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) =
      sheafTensorSection G F W (y ⊗ₜ[Γ(X,W)] x) := by
  let c := commonFrames F G hF hG
  let f := lineFrameIso c.U c.A c.iSup_eq_top
  let g := lineFrameIso c.U c.B c.iSup_eq_top
  let p := productChartCocycle c.cocF c.cocG
  let L := tensorLineFrameIso c.U c.A c.B c.iSup_eq_top
  let R : sheafTensor G F ≅ chartModule c.U p :=
    sheafTensorIso g.symm f.symm ≪≫
      chartTensorIso (g'' := p) (g := c.cocG) (g' := c.cocF)
        (fun _ _ => mul_comm _ _) c.iSup_eq_top
  apply (ConcreteCategory.bijective_of_isIso (R.hom.app W)).1
  change R.hom.app W (R.inv.app W (L.hom.app W
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)))) = _
  have hid := congrArg
    (fun k : chartModule c.U p ⟶ chartModule c.U p =>
      Scheme.Modules.Hom.app k W
        (L.hom.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))))
    R.inv_hom_id
  change R.hom.app W (R.inv.app W (L.hom.app W
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)))) =
    L.hom.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) at hid
  rw [hid]
  apply (chartSections p i hW).injective
  change tensorLineCoordinate c.U c.A c.B c.iSup_eq_top i W hW
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) = _
  rw [tensorLineCoordinate_tmul]
  change _ = chartSections p i hW
    ((chartTensorIso (g'' := p) (g := c.cocG) (g' := c.cocF)
      (fun _ _ => mul_comm _ _) c.iSup_eq_top).hom.app W
      ((sheafTensorMap g.inv f.inv).app W
        (sheafTensorSection G F W (y ⊗ₜ[Γ(X,W)] x))))
  rw [sheafTensorSection_map, chartTensorIso_section]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change _ = chartSections c.cocG i hW (g.inv.app W y) *
    chartSections c.cocF i hW (f.inv.app W x)
  rw [lineFrameIso_inv_coordinates, lineFrameIso_inv_coordinates, mul_comm]

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnit_commProduct"
  err.flush : IO Unit)


private theorem verticalTensorUnit_commProduct {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback f).mapIso (tensorCommLineIso F G hF hG) ≪≫
        verticalTensorUnitTail f G F hG hF eG ≪≫ eF =
      verticalTensorUnitTail f F G hF hG eF ≪≫ eG := by
  let c := commonFrames F G hF hG
  let d := commonFrames G F hG hF
  let U : X → X.Opens := fun i => c.U i ⊓ d.U i
  have hU : (⨆ i, U i) = ⊤ :=
    top_unique fun i _ => Opens.mem_iSup.mpr ⟨i, c.mem i, d.mem i⟩
  apply Iso.ext
  apply (coherenceCore% verticalTensorPullback_hom_ext) f F G U
    (fun i => (c.A i).mono inf_le_left) (fun i => (c.B i).mono inf_le_left) hU _
  intro i x y
  change eF.hom.app _ ((verticalTensorUnitTail f G F hG hF eG).hom.app _
    (((Scheme.Modules.pullback f).map (tensorCommLineIso F G hF hG).hom).app _ _)) =
      eG.hom.app _ ((verticalTensorUnitTail f F G hF hG eF).hom.app _ _)
  rw [pullbackUnit_naturality, verticalComm_section F G hF hG i (U i) inf_le_left,
    (coherenceCore% verticalTensorUnitTail_section) f G F hG hF eG i (U i) inf_le_right,
    (coherenceCore% verticalTensorUnitTail_section) f F G hF hG eF i (U i) inf_le_left,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  exact mul_comm
    (show Γ(Y,f ⁻¹ᵁ U i) from eG.hom.app (f ⁻¹ᵁ U i)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app (U i) y))
    (show Γ(Y,f ⁻¹ᵁ U i) from eF.hom.app (f ⁻¹ᵁ U i)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app (U i) x))

section ActualCancellation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (coherenceLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "I" => (coherenceLines% actualRRPrimeNegative) C p
local notation "P" => (coherenceLines% actualRRPrimePositive) C hregular hdim p
local notation "hI" => (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hP" => (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalPositiveNegativeCancellation"
  err.flush : IO Unit)


/-- Actual positive-after-negative cancellation on the fixed arithmetic line. -/
def actualRRVerticalPositiveNegativeCancellation (N : C.X.Modules) (hN : LocallyRankOne N) :
    sheafTensor P (sheafTensor I N) ≅ N :=
  (tensorAssocLineIso P I N hP hI hN).symm ≪≫
    sheafTensorIso (tensorCommLineIso P I hP hI ≪≫
      ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)) (Iso.refl N) ≪≫
    sheafTensorLeftUnitIso N

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalNegativePositiveUnit"
  err.flush : IO Unit)


private theorem actualRRVerticalNegativePositiveUnit (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
      pullbackUnitIso (complexFibreι C σ) =
    verticalTensorUnitTail (complexFibreι C σ) I P hI hP
      ((coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ) ≪≫
      ((coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ) := by
  let U := verticalTensorUnitTail (complexFibreι C σ) I P hI hP
    ((coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ)
  let E := (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
    ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
      pullbackUnitIso (complexFibreι C σ)
  change E = U ≪≫ U.symm ≪≫ E
  exact (Iso.self_symm_id_assoc U E).symm

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.actualRRVerticalPositiveNegativeCancellation_complex"
  err.flush : IO Unit)


/-- The signed inverse step uses precisely finite06's two original unit maps.
This is an equality of actual fibre sheaf maps before determinant/norm transport. -/
theorem actualRRVerticalPositiveNegativeCancellation_complex
    (σ : K →+* ℂ) (N : C.X.Modules) (hN : LocallyRankOne N) :
    (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN) =
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ (sheafTensor I N)
        (sheafTensor_locallyRankOne I N hI hN) true ≪≫
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ N hN false := by
  let f := complexFibreι C σ
  let PB := Scheme.Modules.pullback f
  let eI := (coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ
  let eP := (coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ
  let E := tensorCommLineIso P I hP hI ≪≫
    ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)
  have he : PB.mapIso E ≪≫ pullbackUnitIso f =
      verticalTensorUnitTail f P I hP hI eP ≪≫ eI := by
    rw [show PB.mapIso E = PB.mapIso (tensorCommLineIso P I hP hI) ≪≫
      PB.mapIso ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) from
        PB.mapIso_trans _ _]
    rw [Iso.trans_assoc, actualRRVerticalNegativePositiveUnit C hregular hdim p hp σ]
    exact verticalTensorUnit_commProduct f P I hP hI eP eI
  have ha := verticalTensorUnitTail_assoc f P I N hP hI hN eP eI
  rw [← he, verticalTensorUnitTail_arithmeticIso f (sheafTensor P I)
    (SheafOfModules.unit C.X.ringCatSheaf) N _ (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne _) hN E,
    verticalTensorUnitTail_unit] at ha
  apply Iso.ext
  apply (cancel_epi (PB.mapIso (tensorAssocLineIso P I N hP hI hN)).hom).1
  have hh := congrArg Iso.hom ha
  let a := tensorAssocLineIso P I N hP hI hN
  have hc : PB.map a.hom ≫ PB.map a.inv = 𝟙 _ := by
    rw [← PB.map_comp, a.hom_inv_id, PB.map_id]
  simp only [actualRRVerticalPositiveNegativeCancellation, Functor.mapIso_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  change PB.map a.hom ≫
    (PB.map a.inv ≫ PB.map (sheafTensorIso E (Iso.refl N)).hom ≫
      PB.map (sheafTensorLeftUnitIso N).hom) = _
  rw [← Category.assoc, hc, Category.id_comp]
  exact hh

end ActualCancellation
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalComm_section,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPositiveNegativeCancellation_complex,
    Lean.mkPrivateNameCore `FaltingsRRVerticalHeadCoherence `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_arithmeticIso,
    Lean.mkPrivateNameCore `FaltingsRRVerticalHeadCoherence `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnit_commProduct,
    Lean.mkPrivateNameCore `FaltingsRRVerticalHeadCoherence `ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalNegativePositiveUnit]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "FaltingsRRVerticalHeadCoherence COMPLETE"
