import FaltingsRRM5ceGreenSectionCoordinates
import FaltingsArakelovPrincipalPoints

/-! # M5ce-close, Green dictionary, step 2a: a unit frame of `O(D)` off the support

On an open `U ⊆ X` missing the closures of the primes of a list `ps`, the section
`T_D = ⊗_{p ∈ ps} (1_p^{⊗ d_p} or e_p^{⊗ (−d_p)})` of `O(D) = finiteSheafList d ps`
(`m5ceListSection`; `e_p` the unit section of `I_p`, `1_p` the canonical section of `O(p)`)
has Green datum coordinate `1` at every complex point over `U` (`m5ce_listCoordinate_one`).

* `m5ce_orderedPoint_center`: the ordered complex points of a horizontal prime `p` have
  centre `p`; hence points over `U` are away from `p` (`m5ce_away_of_disjoint`).

Private names of other modules used (through macros): the tensor datum
(`FaltingsRRActualFiniteSignedPointGreenNorm`), the arithmetic tensor coordinate
(`FaltingsRRActualSignedFibreTensorMaps`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical TensorProduct

local macro "nfm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nrc%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)

/-- **The ordered complex points of a horizontal prime have centre `p`.** -/
theorem m5ce_orderedPoint_center (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    RR.arakelovComplexPointCenter C σ (RR.horizontalOrderedPoint C hregular hdim σ p hp j) = p.1 := by
  haveI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI : Algebra K ℂ := σ.toAlgebra
  have hm : RR.horizontalOrderedPoint C hregular hdim σ p hp j ∈
      primeHorizontalOrderedPoints C (RR.horizontalCartier C hregular hdim p hp) σ :=
    List.get_mem _ _
  unfold primeHorizontalOrderedPoints at hm
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
  rw [← hi]
  exact RR.arakelovOriginalPoint_center C (RR.horizontalCartier C hregular hdim p hp) σ p.1
    (RR.primeImmersion_range C p) _

/-- Points over an open missing the closure of `p` are away from `p`. -/
theorem m5ce_away_of_disjoint (p : RR.Prime C) (U : C.X.Opens)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)))
    (q : ComplexRationalPoint C σ) (hq : RR.arakelovComplexPointCenter C σ q ∈ U) :
    m5ceAway C hregular hdim σ p q := by
  intro hp j hj
  have hc := m5ce_orderedPoint_center C hregular hdim σ p hp j
  rw [hj] at hc
  rw [hc] at hq
  refine Set.disjoint_left.mp hUp hq ?_
  rw [RR.primeImmersion_range]
  exact subset_closure rfl

/-- `receiver_pointSection_tmul` in `m5cePv` form. -/
theorem m5ce_tensorCoord_pv {X Y : Scheme.{0}} (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) p ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) p ≃ₗ[ℂ] ℂ)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (a : Γ(M, U))
    (b : Γ(N, U)) :
    (nrc% actualRRLiteralTensorPointCoordinates_receiver) f p M N hM hN eM eN
        (m5cePv f p (sheafTensor M N) U hU (sheafTensorSection M N U (a ⊗ₜ[Γ(X, U)] b))) =
      eM (m5cePv f p M U hU a) * eN (m5cePv f p N U hU b) :=
  receiver_pointSection_tmul f p M N hM hN eM eN U hU a b

variable (U : C.X.Opens)

/-- The unit section of `I_p` on `U` (when `U` misses the closure of `p`; else `0`). -/
def m5ceNegUnit (p : RR.Prime C) : Γ(RR.primeNegative C p, U) :=
  if h : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)) then
    Classical.choose (m5ce_negativeUnitSection C p U h)
  else 0

theorem m5ceNegUnit_spec (p : RR.Prime C)
    (h : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) :
    (show Γ(C.X, U) from
      (immersionIdealInclusion (RR.primeImmersion C p)).app U (m5ceNegUnit C U p)) = 1 := by
  unfold m5ceNegUnit
  rw [dif_pos h]
  exact Classical.choose_spec (m5ce_negativeUnitSection C p U h)

/-- The section `1_p^{⊗ n}` (positive) or `e_p^{⊗ n}` (negative) of `O(±n p)`. -/
def m5cePowerSection (p : RR.Prime C) : (positive : Bool) → (n : ℕ) →
    Γ(RR.primePower C hregular hdim p positive n, U)
  | _, 0 => (1 : Γ(C.X, U))
  | true, n + 1 => sheafTensorSection (RR.primePositive C hregular hdim p)
      (RR.primePower C hregular hdim p true n) U
      (m5cePositiveSection C hregular hdim p U ⊗ₜ[Γ(C.X, U)] m5cePowerSection p true n)
  | false, n + 1 => sheafTensorSection (RR.primeNegative C p)
      (RR.primePower C hregular hdim p false n) U
      (m5ceNegUnit C U p ⊗ₜ[Γ(C.X, U)] m5cePowerSection p false n)

/-- The section of `O(z p)`. -/
def m5ceIntSection (p : RR.Prime C) : (z : ℤ) → Γ(RR.integerPrimeSheaf C hregular hdim p z, U)
  | .ofNat n => m5cePowerSection C hregular hdim U p true n
  | .negSucc n => m5cePowerSection C hregular hdim U p false (n + 1)

/-- The section `T_D` of `O(D) = finiteSheafList d ps`. -/
def m5ceListSection (d : RR.Prime C →₀ ℤ) : (ps : List (RR.Prime C)) →
    Γ(RR.finiteSheafList C hregular hdim d ps, U)
  | [] => (1 : Γ(C.X, U))
  | p :: ps => sheafTensorSection (RR.integerPrimeSheaf C hregular hdim p (d p))
      (RR.finiteSheafList C hregular hdim d ps) U
      (m5ceIntSection C hregular hdim U p (d p) ⊗ₜ[Γ(C.X, U)] m5ceListSection d ps)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceUFTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)
  (hU : Set.range q.val ⊆ ((complexFibreι C σ ⁻¹ᵁ U : (complexFibre C σ).Opens) :
    Set (complexFibre C σ)))

/-- The unit datum coordinate of the point value of `1`. -/
theorem m5ce_unitDatumCoordinate_one :
    RR.PointGreenDatum.coordinate C σ
        (RR.finiteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected 0 [] q)
        (m5cePv (complexFibreι C σ) q.val _ U hU (1 : Γ(C.X, U))) = 1 := by
  dsimp only [RR.PointGreenDatum.coordinate, RR.finiteSheafListPointGreenDatum]
  rw [RR.finiteSheafListPointGreenDatum_eq_1, (nfm% actualRRUnitPointGreenDatum.eq_1)]
  exact (m5ce_unitCoord_pointSection (complexFibreι C σ) q.val U hU 1).trans
    (by rw [map_one, map_one])

/-- **Signed powers: coordinate `1`.** -/
theorem m5ce_powerCoordinate_one (p : RR.Prime C)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)))
    (hq : m5ceAway C hregular hdim σ p q) (positive : Bool) (n : ℕ) :
    RR.PointGreenDatum.coordinate C σ
        (RR.primePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p positive n q)
        (m5cePv (complexFibreι C σ) q.val _ U hU
          (m5cePowerSection C hregular hdim U p positive n)) = 1 := by
  induction n with
  | zero =>
    have h := m5ce_unitDatumCoordinate_one C hregular hdim σ U hSmooth P A hConnected q hU
    dsimp only [RR.PointGreenDatum.coordinate, RR.finiteSheafListPointGreenDatum,
      RR.primePowerPointGreenDatum] at h ⊢
    rw [RR.finiteSheafListPointGreenDatum_eq_1] at h
    rw [RR.primePowerPointGreenDatum_eq_1]
    exact h
  | succ n ih =>
    dsimp only [RR.PointGreenDatum.coordinate, RR.primePowerPointGreenDatum] at ih ⊢
    rw [RR.primePowerPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
    cases positive
    · dsimp only
      rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
      have h1 := m5ce_negativeCoordinate_one C hregular hdim σ hSmooth P A hConnected p q U hU hq
        (m5ceNegUnit C U p) (m5ceNegUnit_spec C U p hUp)
      dsimp only [RR.PointGreenDatum.coordinate, RR.primeNegativePointGreenDatum] at h1
      exact (m5ce_tensorCoord_pv (complexFibreι C σ) q.val (RR.primeNegative C p)
        (RR.primePower C hregular hdim p false n) _ _ _ _ U hU (m5ceNegUnit C U p)
        (m5cePowerSection C hregular hdim U p false n)).trans
        ((congrArg₂ (· * ·) h1 ih).trans (one_mul 1))
    · dsimp only
      rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
      have h1 := m5ce_positiveCoordinate_one C hregular hdim σ hSmooth P A hConnected p q U hU hq
        hUp
      dsimp only [RR.PointGreenDatum.coordinate, RR.primePositivePointGreenDatum] at h1
      exact (m5ce_tensorCoord_pv (complexFibreι C σ) q.val (RR.primePositive C hregular hdim p)
        (RR.primePower C hregular hdim p true n) _ _ _ _ U hU (m5cePositiveSection C hregular hdim p U)
        (m5cePowerSection C hregular hdim U p true n)).trans
        ((congrArg₂ (· * ·) h1 ih).trans (one_mul 1))

/-- **Integer multiples: coordinate `1`.** -/
theorem m5ce_intCoordinate_one (p : RR.Prime C)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)))
    (hq : m5ceAway C hregular hdim σ p q) (z : ℤ) :
    RR.PointGreenDatum.coordinate C σ
        (RR.integerPrimePointGreenDatum C hregular hdim σ hSmooth P A hConnected p z q)
        (m5cePv (complexFibreι C σ) q.val _ U hU (m5ceIntSection C hregular hdim U p z)) = 1 := by
  have hT := m5ce_powerCoordinate_one C hregular hdim σ U hSmooth P A hConnected q hU p hUp hq
  dsimp only [RR.PointGreenDatum.coordinate, RR.primePowerPointGreenDatum] at hT
  dsimp only [RR.PointGreenDatum.coordinate, RR.integerPrimePointGreenDatum]
  cases z with
  | ofNat n =>
    rw [RR.integerPrimePointGreenDatum_eq_1]
    exact hT true n
  | negSucc n =>
    rw [RR.integerPrimePointGreenDatum_eq_2]
    exact hT false (n + 1)

/-- **The unit frame `T_D` of `O(D)` has Green coordinate `1` off the support.** -/
theorem m5ce_listCoordinate_one (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C))
    (hUp : ∀ p ∈ ps, Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)))
    (hqU : RR.arakelovComplexPointCenter C σ q ∈ U) :
    RR.PointGreenDatum.coordinate C σ
        (RR.finiteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected d ps q)
        (m5cePv (complexFibreι C σ) q.val _ U hU (m5ceListSection C hregular hdim U d ps)) = 1 := by
  induction ps with
  | nil =>
    have h := m5ce_unitDatumCoordinate_one C hregular hdim σ U hSmooth P A hConnected q hU
    dsimp only [RR.PointGreenDatum.coordinate, RR.finiteSheafListPointGreenDatum] at h ⊢
    rw [RR.finiteSheafListPointGreenDatum_eq_1] at h ⊢
    exact h
  | cons p ps ih =>
    have hI := m5ce_intCoordinate_one C hregular hdim σ U hSmooth P A hConnected q hU p
      (hUp p List.mem_cons_self)
      (m5ce_away_of_disjoint C hregular hdim σ p U (hUp p List.mem_cons_self) q hqU) (d p)
    have ih' := ih (fun p' hp' => hUp p' (List.mem_cons_of_mem _ hp'))
    dsimp only [RR.PointGreenDatum.coordinate, RR.finiteSheafListPointGreenDatum,
      RR.integerPrimePointGreenDatum] at hI ih' ⊢
    rw [RR.finiteSheafListPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
    dsimp only
    rw [(nst% actualRRArithmeticTensorPointCoordinates.eq_1)]
    exact (m5ce_tensorCoord_pv (complexFibreι C σ) q.val
      (RR.integerPrimeSheaf C hregular hdim p (d p)) (RR.finiteSheafList C hregular hdim d ps)
      _ _ _ _ U hU (m5ceIntSection C hregular hdim U p (d p))
      (m5ceListSection C hregular hdim U d ps)).trans
      ((congrArg₂ (· * ·) hI ih').trans (one_mul 1))

end ArithCoh.Faltings.RiemannRochConstruction
