import FaltingsRRM5ceGreenNegativeAway

/-! # M5ce-close, Green dictionary, step 2: the coordinate layers

* `m5ce_tensorCoordinate_tau`: the literal tensor point coordinate
  (`actualRRLiteralTensorPointCoordinates_receiver`, used by the tensor datum) sends the canonical
  point tensor `τ(x, y)` of `x ∈ F[M]`, `y ∈ F[N]` to `e_M(x) · e_N(y)`, whatever `e_M`, `e_N`
  (for point values of pure tensor SECTIONS see the existing
  `TraceFramePointNorms.receiver_pointSection_tmul`).
* `m5ce_positiveCoordinate_eq`: the positive coordinate of the datum of `O(p)` is forced by the
  original evaluation `I_p ⊗ O(p) ≅ O`: `χ₊(t) = ev(τ(χ₋⁻¹(1), t))` (no dependence on the
  `Classical.choice` auxiliary coordinate).
* `m5ce_negativeCoordinate_away`: off `p_σ` (vertical primes: everywhere) the negative
  coordinate is the ideal functional `v ↦ unit coordinate of ι(v)`.

Private names of other modules used (through macros): the receiver of
`FaltingsRRActualSignedTensorScalarReceiver`, the fibre maps of
`FaltingsRRActualSignedFibreTensorMaps`, `actualRRPrimeNegativePositiveIso`
(`FaltingsRRActualSignedDivisorLines`), the vertical datum and unit iso
(`FaltingsRRActualFiniteSignedPointGreenNorm`, `FaltingsRRActualVerticalComplexUnit`),
`sectionGreen_unitEval_hom` (`FaltingsRRHorizontalSectionGreen`).
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct

local macro "nst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nln%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nfm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nsg%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nvu%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nrc%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Tensor
variable {X Y : Scheme.{0}} (f : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
  (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)

/-- The canonical point tensor `τ(x, y) ∈ F[M ⊗ N]` of `x ∈ F[M]`, `y ∈ F[N]`. -/
def m5ceTau (x : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q)
    (y : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj (sheafTensor M N)) q :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullback q).mapIso (lineTensorPullbackIso f M N hM hN) ≪≫
      lineTensorPullbackIso q ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N) (pullback_locallyRankOne f M hM)
        (pullback_locallyRankOne f N hN)).inv
    (sheafTensorSection _ _ ⊤ (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y))

/-- **The tensor point coordinate on canonical point tensors.** -/
theorem m5ce_tensorCoordinate_tau
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q ≃ₗ[ℂ] ℂ)
    (x : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q)
    (y : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q) :
    (nrc% actualRRLiteralTensorPointCoordinates_receiver) f q M N hM hN eM eN
      (m5ceTau f q M N hM hN x y) = eM x * eN y := by
  unfold m5ceTau
  rw [(nrc% actualRRLiteralTensorPointCoordinates_receiver.eq_1)]
  dsimp only
  set e := (Scheme.Modules.pullback q).mapIso (lineTensorPullbackIso f M N hM hN) ≪≫
    lineTensorPullbackIso q ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
      (pullback_locallyRankOne f M hM) (pullback_locallyRankOne f N hN)
  have hc : ∀ w, ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map e.hom)
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map e.inv) w) = w := fun w => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom, ConcreteCategory.comp_apply,
    Functor.mapIso_hom, hc, specGammaTensorIso_section, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

end Tensor

section Positive
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (q : ComplexRationalPoint C σ) (p : RR.Prime C)

/-- The unit coordinate through the original evaluation `I_p ⊗ O(p) ≅ O`. -/
abbrev m5cePrimeEvalCoordinate :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (sheafTensor (RR.primeNegative C p) (RR.primePositive C hregular hdim p))) q.val ≃ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso
        ((nln% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
        pullbackUnitIso (complexFibreι C σ)) ≪≫ pullbackUnitIso q.val) ≪≫
    geometricComplexUnitFibreIso).toLinearEquiv

/-- **The positive coordinate is forced by the evaluation**:
`χ₊(t) = ev(τ(χ₋⁻¹(1), t))`. -/
theorem m5ce_positiveCoordinate_eq
    (eI : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (RR.primeNegative C p)) q.val ≃ₗ[ℂ] ℂ)
    (t : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (RR.primePositive C hregular hdim p)) q.val) :
    (nst% actualRRPrimePositivePointCoordinates) C σ q hregular hdim p eI t =
      m5cePrimeEvalCoordinate C hregular hdim σ q p
        (m5ceTau (complexFibreι C σ) q.val _ _ (RR.primeNegative_locallyRankOne C hregular hdim p)
          (RR.primePositive_locallyRankOne C hregular hdim p) (eI.symm 1) t) := by
  rw [(nst% actualRRPrimePositivePointCoordinates.eq_1)]
  simp only [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  rw [(nst% actualRRPrimePointEvaluation.eq_1), LinearEquiv.trans_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, (nst% actualRRArithmeticTensorFibreEquiv.eq_1),
    LinearEquiv.trans_apply, m5ce_tensorCoordinate_tau, eq_comm, LinearEquiv.symm_apply_eq,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul,
    LinearEquiv.apply_symm_apply, one_mul]

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceCoTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- **The negative coordinate off the support is the ideal functional** (vertical primes:
everywhere; horizontal primes: off `p_σ`). -/
theorem m5ce_negativeCoordinate_away (hq : m5ceAway C hregular hdim σ p q) :
    (RR.PointGreenDatum.coordinate C σ
      (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q)).toLinearMap =
      actualRRPrimeIdealPointFunctional C p σ q := by
  dsimp only [RR.PointGreenDatum.coordinate, RR.primeNegativePointGreenDatum]
  rw [RR.primeNegativePointGreenDatum_eq_1]
  split_ifs with hp
  · exact (m5ce_horizontalNegativeDatum_away C hregular hdim σ hSmooth P A hConnected p hp q
      (hq hp)).1
  · rw [(nfm% actualRRVerticalNegativePointGreenDatum.eq_1)]
    refine LinearMap.ext fun v => ?_
    exact (nsg% sectionGreen_unitEval_hom) q.val ((nvu% actualRRVerticalComplexUnitIso) C p hp σ)
      _ (pullbackUnitIso (complexFibreι C σ)) rfl v

end Positive

end ArithCoh.Faltings.RiemannRochConstruction
