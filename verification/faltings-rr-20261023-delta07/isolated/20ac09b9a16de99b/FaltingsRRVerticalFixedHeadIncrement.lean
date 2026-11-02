import FaltingsRRVerticalHeadDeterminantProofReadback

/-! exact fixed-native-head application.
This uses the original row, original arithmeticPoint maps, the specific existing
native/fixed/unit iso, and the actual finite norm-list tail. No arbitrary norm
family, isometry or RR recurrence is a premise. The final fixed-list native/fixed
arithmetic carrier comparison and the canonical/local-intersection readbacks are
not asserted by the head arithmetic equality below. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Faltings.Calculus
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct
local elab "arithmeticStandardOpens" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingBase" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingScalarRing" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechHomologyIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "directToOriginalComplexH" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "originalSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
local macro "rectangleSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)
local macro "arithmeticCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_naturality)
local macro "arithmeticCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_naturality)
local macro "embeddingCech%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_naturality)
local macro "rectangleCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_naturality)
local macro "rectangleCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1_naturality)
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section FixedTail
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (headLines% actualRRPrime) C

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.(w"
  err.flush : IO Unit)

local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (d : ((headLines% actualRRPrime) C) →₀ ℤ) (ps : List ((headLines% actualRRPrime) C))

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadTailPacket"
  err.flush : IO Unit)


/-- Reuse the existing packet of the exact literal suffix, without supplying
any norm on a nonzero divisor or changing its signed presentation. -/
private abbrev verticalHeadTailPacket (w : InfinitePlace K) :=
  (headFiniteNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
    (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps
local notation "Tail" => (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "νTail" => fun w : InfinitePlace K =>
  (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps w).val

variable (p : ((headLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "v" => (headLines% actualRRVerticalPlace) C p hp
local notation "hx" => (headLines% actualRRVerticalPlace_image) C p hp
local notation "NativeHead" => originalRegularModel_verticalPositiveTwist
  C hregular hdim p v hx Tail hTail
local notation "hNativeHead" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx Tail hTail

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.actualRRFixedVerticalHeadNorm_readback"
  err.flush : IO Unit)


/-- Exact whole-integer vertical head clause of the existing fixed list.
There is no permutation of support.toList and no arbitrary-prime successor. -/
theorem actualRRFixedVerticalHeadNorm_readback (w : InfinitePlace K) (t) :
    ((headFiniteNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
      (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w)
      d (p :: ps)).val t =
      νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((headUnit% actualRRFiniteSheafList_vertical_consPullbackIso)
          C hregular hdim w.embedding d p hp ps) t) := by
  dsimp only [verticalHeadTailPacket]
  run_tac
    let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSignedNormList)
    let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRPullNorm)
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      simp only [$id0:ident, dif_neg hp,
        $id1:ident]))
  -- Diagnostic420 established that the packet and sheaf iso are literally shared.
  -- Instantiate the abstract proof-witness readback with those exact expressions;
  -- do not unfold the original norm, determinant map, or vertical geometry again.
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let target ← Lean.instantiateMVars (← goal.getType)
      let sides := target.getAppArgs
      unless target.getAppFn.constName? == some ``Eq && sides.size == 3 do
        throwError "Expected the original residual norm equality."
      let lhs := sides[1]!
      let rhs := sides[2]!
      let la := lhs.getAppArgs
      let ra := rhs.getAppArgs
      unless lhs.getAppFn.constName? == some ``Subtype.val &&
          rhs.getAppFn.constName? == some ``Subtype.val &&
          la.size == 4 && ra.size == 4 && la[2]! == ra[2]! do
        throwError "The exact original suffix packet is not syntactically shared."
      let lv := la[3]!.getAppArgs
      let rv := ra[3]!.getAppArgs
      unless la[3]!.getAppFn.constName? == some ``DFunLike.coe &&
          ra[3]!.getAppFn.constName? == some ``DFunLike.coe &&
          lv.size == 6 && rv.size == 6 && lv[5]! == rv[5]! do
        throwError "Expected the original determinant application at the same section."
      let ld := lv[4]!.getAppArgs
      let rd := rv[4]!.getAppArgs
      unless lv[4]!.getAppFn.constName? == some ``determinantEquiv &&
          rv[4]!.getAppFn.constName? == some ``determinantEquiv &&
          ld.size == 6 && rd.size == 6 && ld[0]! == rd[0]! &&
          ld[2]! == rd[2]! && ld[4]! == rd[4]! && ld[5]! == rd[5]! do
        throwError "The exact original determinant data are not syntactically shared."
      let ν := Lean.mkAppN lhs.getAppFn (la.extract 0 3)
      let proof := Lean.mkAppN
        (Lean.mkConst ``verticalHeadDeterminantApplication_hasExt_readback)
        #[ld[0]!, ld[1]!, rd[1]!, ld[2]!, ld[3]!, ld[4]!, ld[5]!, ν, lv[5]!]
      goal.assign proof
      Lean.Elab.Tactic.replaceMainGoal []
      let err ← IO.getStderr
      err.putStrLn "ORIGINAL FINITE NORM CLAUSE: ABSTRACT HAS-EXT READBACK ASSIGNED"
      err.flush


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.actualRRVerticalNativeHeadNorm"
  err.flush : IO Unit)


/-- The native presentation of the exact positive unit head. The map is the
specific native→fixed→tensor→positive-unit→left-unit map, never a supplied U. -/
def actualRRVerticalNativeHeadNorm (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding NativeHead) → ℝ :=
  fun t => νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding) t)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.actualRRVerticalNativeHeadNorm_eq_transported"
  err.flush : IO Unit)


theorem actualRRVerticalNativeHeadNorm_eq_transported :
    actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx Tail hTail νTail := by
  funext w t
  change νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding) t) = _
  rw [← verticalHeadHaarPointLambda_inverse_unit C hregular hdim p hp Tail hTail w.embedding]
  rfl

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.actualRRVerticalNativeHeadHaarChi_increment"
  err.flush : IO Unit)


/-- Exact original Haar increment at the native positive head of the fixed
signed suffix. Both finite Q degrees, both torsion terms and the base-Haar
normalization are retained. The degree is the independent zero-scheme degree. -/
theorem actualRRVerticalNativeHeadHaarChi_increment :
    (headDensity% originalPointNormHaarChi) C NativeHead hNativeHead
        (actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos d ps p hp) -
      (headDensity% originalPointNormHaarChi) C Tail hTail νTail =
      (((headDegree% actualRRNativeLineDegree) C p hp
          ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p v hx)).obj NativeHead)
          (pullback_locallyRankOne (originalVerticalComponentImmersion C p v hx)
            NativeHead hNativeHead) : ℝ) +
        (originalVerticalComponent_anyLine_eulerDimension C p v hx
          (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
          (originalUnit_locallyRankOne _) : ℝ)) *
        Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ) := by
  rw [actualRRVerticalNativeHeadNorm_eq_transported]
  have hchi := originalVerticalHaarChi_transported C hregular hdim p v hx Tail hTail
    νTail
    (fun w => (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d ps w).property.1)
    (fun w => (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d ps w).property.2)
  let i := originalVerticalComponentImmersion C p v hx
  let L := (Scheme.Modules.pullback i).obj NativeHead
  let hL := pullback_locallyRankOne i NativeHead hNativeHead
  let piV := originalVerticalComponentToResidueField C p v hx
  have hcard (q : ℕ) :
      Nat.card ((headIndex% verticalQ) C hregular hdim p v hx Tail hTail q) =
        Nat.card (HR (baseHom piV) L q) := by
    letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C p v hx
    exact Nat.card_congr
      (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
        i L q C.f).toEquiv
  rw [hcard 0, hcard 1] at hchi
  have hlog := originalVerticalComponent_anyLine_logEuler_absNorm C p v hx L hL
  have hdegree := (headDegree% actualRRNativeLineDegree_euler) C p hp L hL
  have hdegreeReal :
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) =
        ((headDegree% actualRRNativeLineDegree) C p hp L hL : ℝ) +
          (originalVerticalComponent_anyLine_eulerDimension C p v hx
            (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
            (originalUnit_locallyRankOne _) : ℝ) := by
    exact_mod_cast (sub_eq_iff_eq_add.mp hdegree)
  have hlog' : Real.log (Nat.card (HR (baseHom piV) L 0) : ℝ) -
      Real.log (Nat.card (HR (baseHom piV) L 1) : ℝ) =
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) *
        Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ) := by
    simpa only [originalVerticalComponent_anyLine_eulerDimension,
      Int.cast_sub, Int.cast_natCast] using hlog
  exact hchi.trans (hlog'.trans (congrArg
    (fun x : ℝ => x * Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)) hdegreeReal))

end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
