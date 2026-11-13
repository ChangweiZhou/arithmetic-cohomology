import FaltingsRRActualAdjunctionPointPairings
import FaltingsRRActualAdjunctionInsertionApplication
import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualAdjunctionTraceRows
import Lean.Elab.Tactic.Omega

/-! PRIVATE SOURCE CONSUMER / UNCOMPILED.
The only geometric import still pending while this consumer is assembled is
FaltingsRRActualAdjunctionTraceRows: the four actual S6/cone adjoint equations
and the original computed diagonal signs. No such equation is a hypothesis.

The private coordinate abbreviations below merely apply the existing
rowExterior, topCoordinate and imageFiveTermInsertion_basis. They normalize
finite basis lengths for the THREE particular paired image rows below; they
define neither a determinant map nor a metric. Both canonical quotient frames
are retained throughout. Auxiliary cohomology bases are complex bases only.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps ArithCoh.FiniteHermitian
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped Classical TensorProduct BigOperators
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
open OriginalCompatibleExtension

section FiniteIndexReadback
variable {X Y Z : Type*}
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  {m k n : ℕ}

private def adjunctionRowCoefficient (R : ExactRow ℂ X Y Z)
    (a : Basis (Fin m) ℂ X) (b : Basis (Fin k) ℂ Y)
    (c : Basis (Fin n) ℂ Z) : ℂ :=
  topCoordinate b (rowExterior R (topDetVector a ⊗ₜ[ℂ] topDetVector c))

private theorem adjunctionRowCoefficient_original (R : ExactRow ℂ X Y Z)
    (a : Basis (Fin m) ℂ X) (b : Basis (Fin k) ℂ Y)
    (c : Basis (Fin n) ℂ Z) :
    adjunctionRowCoefficient R a b c = imageRowDeterminantScalar R
      (a.reindex (finCongr (basisLength_eq_finrank a)))
      (b.reindex (finCongr (basisLength_eq_finrank b)))
      (c.reindex (finCongr (basisLength_eq_finrank c))) := by
  have hm := basisLength_eq_finrank a
  have hk := basisLength_eq_finrank b
  have hn := basisLength_eq_finrank c
  subst m k n
  rfl

private theorem adjunctionRowCoefficient_ne_zero (R : ExactRow ℂ X Y Z)
    (a : Basis (Fin m) ℂ X) (b : Basis (Fin k) ℂ Y)
    (c : Basis (Fin n) ℂ Z) : adjunctionRowCoefficient R a b c ≠ 0 := by
  rw [adjunctionRowCoefficient_original]
  exact imageRowDeterminantScalar_ne_zero _ _ _ _

/-- Coordinate of the SAME rowExterior, with arbitrary sum-index ordering.
The independent row/column reindex theorem discards only a permutation sign. -/
private theorem adjunctionRowCoefficient_norm_sum (R : ExactRow ℂ X Y Z)
    (a : Basis (Fin m) ℂ X) (b : Basis (Fin k) ℂ Y)
    (c : Basis (Fin n) ℂ Z) (s : R.Section)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) :
    ‖adjunctionRowCoefficient R a b c‖ =
      ‖(b.reindex e.symm).det ((a.prod c).map (R.split s))‖ := by
  let ab := (orderedSumBasis a c).map (R.split s)
  have h : m+n = k := (basisLength_eq_finrank ab).trans
    (basisLength_eq_finrank b).symm
  let ab' := ab.reindex (finCongr h)
  have hc : adjunctionRowCoefficient R a b c = b.det ab' := by
    unfold adjunctionRowCoefficient
    rw [rowExterior_topDetVector R a c s]
    have ht : topDetVector ab = b.det ab' • topDetVector b := by
      rw [← topDetVector_reindex_finCongr ab h]
      have hid : ab'.map (LinearEquiv.refl ℂ Y) = ab' := by
        ext i
        rfl
      simpa only [hid, determinantScalar, finCongr_refl,
        Basis.reindex_refl, LinearEquiv.refl_apply] using
        topDetVector_map_coordinates ab' b rfl (LinearEquiv.refl ℂ Y)
    rw [ht, map_smul, topCoordinate_topDetVector, smul_eq_mul, mul_one]
  rw [hc, Basis.det_apply, Basis.det_apply]
  let f : Fin k ≃ (Fin m ⊕ Fin n) :=
    (finCongr h).symm.trans finSumFinEquiv.symm
  have hmat : (b.reindex e.symm).toMatrix ((a.prod c).map (R.split s)) =
      (b.toMatrix ab').reindex e.symm f := by
    ext i j
    simp only [Basis.toMatrix_apply, Basis.reindex_apply, Basis.map_apply,
      Basis.repr_reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      ab', ab, f, orderedSumBasis, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hmat, originalComplexMatrix_norm_det_reindex]

private theorem adjunctionPairedRow_norm
    {X' Y' Z' : Type*}
    [AddCommGroup X'] [Module ℂ X'] [FiniteDimensional ℂ X']
    [AddCommGroup Y'] [Module ℂ Y'] [FiniteDimensional ℂ Y']
    [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ Z']
    (R : ExactRow ℂ X Y Z) (T : ExactRow ℂ Z' Y' X')
    (PA : X' →ₗ[ℂ] Module.Dual ℂ X)
    (PB : Y' →ₗ[ℂ] Module.Dual ℂ Y)
    (PC : Z' →ₗ[ℂ] Module.Dual ℂ Z)
    (εA εC : ℕ)
    (hi : ∀ y x, PB y (R.i x) = (-1 : ℂ)^εA * PA (T.q y) x)
    (hq : ∀ z y, PB (T.i z) y = (-1 : ℂ)^εC * PC z (R.q y))
    (a : Basis (Fin m) ℂ X) (b : Basis (Fin k) ℂ Y)
    (c : Basis (Fin n) ℂ Z)
    (a' : Basis (Fin m) ℂ X') (b' : Basis (Fin k) ℂ Y')
    (c' : Basis (Fin n) ℂ Z') :
    ‖(originalPairingMatrix PB b' b).det‖ *
      ‖adjunctionRowCoefficient R a b c‖ *
      ‖adjunctionRowCoefficient T c' b' a'‖ =
    ‖(originalPairingMatrix PA a' a).det‖ *
      ‖(originalPairingMatrix PC c' c).det‖ := by
  let s := R.chooseSection
  let t := T.chooseSection
  have h : m+n=k := (basisLength_eq_finrank
    ((orderedSumBasis a c).map (R.split s))).trans (basisLength_eq_finrank b).symm
  let e : (Fin m ⊕ Fin n) ≃ Fin k := finSumFinEquiv.trans (finCongr h)
  let e' : (Fin n ⊕ Fin m) ≃ Fin k := (Equiv.sumComm _ _).trans e
  have hp := originalDualRowPairing_determinants R T PA PB PC εA εC hi hq
    a c a' c' s t (b.reindex e.symm) (b'.reindex e.symm)
  have hb : ‖(originalPairingMatrix PB (b'.reindex e.symm)
      (b.reindex e.symm)).det‖ = ‖(originalPairingMatrix PB b' b).det‖ := by
    change ‖((originalPairingMatrix PB b' b).reindex e.symm e.symm).det‖ = _
    exact originalComplexMatrix_norm_det_reindex _ _ _
  have ht : ‖(b'.reindex e.symm).det
      (originalDualRowReversedAdaptedBasis T a' c' t)‖ =
      ‖(b'.reindex e'.symm).det ((c'.prod a').map (T.split t))‖ := by
    have hrev : originalDualRowReversedAdaptedBasis T a' c' t =
        (((c'.prod a').map (T.split t)).reindex (Equiv.sumComm _ _)) := by
      ext i
      rcases i with i | i <;> rfl
    rw [hrev, Basis.det_reindex]
    congr 1
    rw [Basis.det_reindex]
    rfl
  rw [hb, ht, ← adjunctionRowCoefficient_norm_sum T c' b' a' t e'] at hp
  change ‖(originalPairingMatrix PB b' b).det‖ *
      ‖(b.reindex e.symm).det ((a.prod c).map (R.split s))‖ *
      ‖adjunctionRowCoefficient T c' b' a'‖ = _ at hp
  rw [← adjunctionRowCoefficient_norm_sum R a b c s e] at hp
  exact hp

end FiniteIndexReadback

/-- Only finite-index normalization of the existing original insertion
coefficient theorem. The maps and the three row coefficients are unchanged. -/
private theorem adjunctionImageCoefficient_norm
    {A0 B0 Q A1 B1 : Type*}
    [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
    [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
    [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
    (f : A0 →ₗ[ℂ] B0) (q : B0 →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A1) (h : A1 →ₗ[ℂ] B1)
    (hf : Function.Injective f) (h0 : Function.Exact f q)
    (hQ : Function.Exact q δ) (h1 : Function.Exact δ h) (hh : Function.Surjective h)
    {a b c d e u v : ℕ}
    (bA0 : Basis (Fin a) ℂ A0) (bB0 : Basis (Fin b) ℂ B0)
    (bQ : Basis (Fin c) ℂ Q) (bA1 : Basis (Fin d) ℂ A1)
    (bB1 : Basis (Fin e) ℂ B1)
    (bU : Basis (Fin u) ℂ (LinearMap.range q))
    (bV : Basis (Fin v) ℂ (LinearMap.range δ)) :
    ‖topLineCoordinate bB0 bB1
      (imageFiveTermInsertion f q δ h hf h0 hQ h1 hh
        (topLineVector bA0 bA1 ⊗ₜ[ℂ] topDetVector bQ))‖ =
    ‖adjunctionRowCoefficient (firstImageRow f q hf h0) bA0 bB0 bU‖ *
      ‖adjunctionRowCoefficient (lastImageRow δ h h1 hh) bV bA1 bB1‖ /
      ‖adjunctionRowCoefficient (middleImageRow q δ hQ) bU bQ bV‖ := by
  have ha := basisLength_eq_finrank bA0
  have hb := basisLength_eq_finrank bB0
  have hc := basisLength_eq_finrank bQ
  have hd := basisLength_eq_finrank bA1
  have he := basisLength_eq_finrank bB1
  have hu := basisLength_eq_finrank bU
  have hv := basisLength_eq_finrank bV
  subst a b c d e u v
  exact imageFiveTermInsertion_basis_coordinate_norm f q δ h hf h0 hQ h1 hh
    bA0 bB0 bQ bA1 bB1 bU bV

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

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "n" => (originalSupportedCanonicalDetData C₀ E S hS).rank
local notation "b" => originalSupportedCanonicalPointBasis C₀ E S hS w.embedding
local notation "c[" j "]" => actualRRHorizontalCanonicalResiduePointCoordinate
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp omega_rel eOmega
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "a[" j "]" => actualRRHorizontalCanonicalResiduePointWeight
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "ha[" j "]" => actualRRHorizontalCanonicalResiduePointWeight_pos
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "η[" j "]" => actualRRHorizontalCanonicalResidueVector C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp j
local notation "G[" j "]" => actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
  P A hConnected w p hp j
local notation "e" => actualRRSupportFramePointIndex C₀ E w.embedding S hS
  (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])



local instance : Algebra (𝓞 K) ℂ :=
  (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf (E).ι
local notation "hO" => locallyRankOne_unit C.X
local notation "M" => commonCechFiniteModel C₀ I (E).cartier
local notation "p₀" => integralDeterminantData R K (M).P0
local notation "p₁" => integralDeterminantData R K (M).P1
local notation "eI" => originalArithmeticPointLambdaEquiv C I (E).cartier w.embedding


open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.DRR.InsertionMaps ArithCoh.FiniteHermitian
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I (E).cartier
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "qE" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "S0" => insertionSequence qE (complexLine C₀ w.embedding O)
local notation "S1" => insertionSequence qE (complexLine C₀ w.embedding SI)
local notation "H[" L "," q "]" => pointH C₀ w.embedding (complexLine C₀ w.embedding L) q
local notation "HR[" L "," q "]" => HR φ L q

local instance : FiniteDimensional ℂ H[I,0] :=
  Module.Finite.equiv (originalRRFiniteModelPointH0 C₀ I (E).cartier
    (commonCechFiniteModel C₀ I (E).cartier) w.embedding)
local instance : FiniteDimensional ℂ H[I,1] :=
  Module.Finite.equiv (originalRRFiniteModelPointH1 C₀ I (E).cartier
    (commonCechFiniteModel C₀ I (E).cartier) w.embedding)
local instance : FiniteDimensional ℂ H[O,0] :=
  Module.Finite.equiv (originalRRFiniteModelPointH0 C₀ O hO
    (commonCechFiniteModel C₀ O hO) w.embedding)
local instance : FiniteDimensional ℂ H[O,1] :=
  Module.Finite.equiv (originalRRFiniteModelPointH1 C₀ O hO
    (commonCechFiniteModel C₀ O hO) w.embedding)
local instance : FiniteDimensional ℂ H[SO,0] :=
  Module.Finite.equiv (originalRRFiniteModelPointH0 C₀ SO hSO
    (commonCechFiniteModel C₀ SO hSO) w.embedding)
local instance : FiniteDimensional ℂ H[SO,1] :=
  Module.Finite.equiv (originalRRFiniteModelPointH1 C₀ SO hSO
    (commonCechFiniteModel C₀ SO hSO) w.embedding)
local instance : FiniteDimensional ℂ H[SI,0] :=
  Module.Finite.equiv (originalRRFiniteModelPointH0 C₀ SI hSI
    (commonCechFiniteModel C₀ SI hSI) w.embedding)
local instance : FiniteDimensional ℂ H[SI,1] :=
  Module.Finite.equiv (originalRRFiniteModelPointH1 C₀ SI hSI
    (commonCechFiniteModel C₀ SI hSI) w.embedding)

local notation "i0" => originalAdjunctionIdealPointKernel0 C hregular hdim w p hp
local notation "i1" => originalAdjunctionIdealPointKernel1 C hregular hdim w p hp
local notation "s0" => originalAdjunctionDualPointKernel0 C hregular hdim w p hp
local notation "s1" => originalAdjunctionDualPointKernel1 C hregular hdim w p hp
local instance : FiniteDimensional ℂ HR[(S0).X₁,0] := Module.Finite.equiv i0
local instance : FiniteDimensional ℂ HR[(S0).X₁,1] := Module.Finite.equiv i1
local instance : FiniteDimensional ℂ HR[(S1).X₁,0] := Module.Finite.equiv s0
local instance : FiniteDimensional ℂ HR[(S1).X₁,1] := Module.Finite.equiv s1
local instance : FiniteDimensional ℂ HR[(S0).X₃,0] :=
  Module.Finite.equiv (originalArithmeticQuotientPointH0 C E O hO w.embedding)
local instance : FiniteDimensional ℂ HR[(S1).X₃,0] :=
  Module.Finite.equiv (originalArithmeticQuotientPointH0 C E SI hSI w.embedding)
local instance : Subsingleton HR[(S0).X₃,1] :=
  arithmeticComplexQuotientH1_subsingleton C₀ w.embedding E O hO
local instance : Subsingleton HR[(S1).X₃,1] :=
  arithmeticComplexQuotientH1_subsingleton C₀ w.embedding E SI hSI
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app
    (complexLine C₀ w.embedding O)) := closedImmersion_unit_epi qE _
      (complexLine_locallyRankOne C₀ w.embedding O hO)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app
    (complexLine C₀ w.embedding SI)) := closedImmersion_unit_epi qE _
      (complexLine_locallyRankOne C₀ w.embedding SI hSI)
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app (complexLine C₀ w.embedding O))
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app (complexLine C₀ w.embedding SI))
local notation "f" => PointPair.seqF φ S0 0
local notation "q" => PointPair.seqG φ S0 0
local notation "δ" => PointPair.seqδ φ S0 hs0
local notation "h" => PointPair.seqF φ S0 1
local notation "f'" => PointPair.seqF φ S1 0
local notation "q'" => PointPair.seqG φ S1 0
local notation "δ'" => PointPair.seqδ φ S1 hs1
local notation "h'" => PointPair.seqF φ S1 1
local notation "hf" => PointPair.seqF_zero_injective φ S0 hs0
local notation "hq" => PointPair.seqFG_exact φ S0 hs0 0
local notation "hδ" => PointPair.seqGδ_exact φ S0 hs0
local notation "hh" => PointPair.seqδF_exact φ S0 hs0
local notation "hs" => PointPair.seqF_one_surjective φ S0 hs0
local notation "hf'" => PointPair.seqF_zero_injective φ S1 hs1
local notation "hq'" => PointPair.seqFG_exact φ S1 hs1 0
local notation "hδ'" => PointPair.seqGδ_exact φ S1 hs1
local notation "hh'" => PointPair.seqδF_exact φ S1 hs1
local notation "hs'" => PointPair.seqF_one_surjective φ S1 hs1
local notation "R0" => firstImageRow f q hf hq
local notation "RQ" => middleImageRow q δ hδ
local notation "R1" => lastImageRow δ h hh hs
local notation "T0" => firstImageRow f' q' hf' hq'
local notation "TQ" => middleImageRow q' δ' hδ'
local notation "T1" => lastImageRow δ' h' hh' hs'
local notation "PA0" => originalAdjunctionPointPairA0 C hregular hdim w p hp
local notation "PB0" => originalAdjunctionPointPairB0 C hregular hdim w p hp
local notation "PA1" => originalAdjunctionPointPairA1 C hregular hdim w p hp
local notation "PB1" => originalAdjunctionPointPairB1 C hregular hdim w p hp
local notation "eps" => actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "PQ" => actualRRCanonicalSignedResidueEvaluationPairing C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp eps
local notation "epsF" => originalAdjunctionPointPair_f_exponent C hregular hdim w p hp
local notation "epsH" => originalAdjunctionPointPair_h_exponent C hregular hdim w p hp
local notation "epsQ" => originalAdjunctionPointPair_q_exponent C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "epsD" => originalAdjunctionPointPair_delta_exponent C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp

-- These are auxiliary COMPLEX cohomology bases. Their duals are transported
-- by the actual S6 pairings, not selected by a determinant normalization.
local notation "bI0" => Module.finBasis ℂ H[I,0]
local notation "bI1" => Module.finBasis ℂ H[I,1]
local notation "bO0" => Module.finBasis ℂ H[O,0]
local notation "bO1" => Module.finBasis ℂ H[O,1]
local notation "bSO0" => (bO1).dualBasis.map (originalPointSerrePairing1 C O hO w.embedding).symm
local notation "bSO1" => (bO0).dualBasis.map (originalPointSerrePairing0 C O hO w.embedding).symm
local notation "bSI0" => (bI1).dualBasis.map (originalPointSerrePairing1 C I (E).cartier w.embedding).symm
local notation "bSI1" => (bI0).dualBasis.map (originalPointSerrePairing0 C I (E).cartier w.embedding).symm
local notation "bA0" => (bI0).map i0
local notation "bA1" => (bI1).map i1
local notation "bD0" => (bSO0).map s0
local notation "bD1" => (bSO1).map s1
local notation "bQ0" => originalSupportedUnitPointBasis C₀ E w.embedding
local notation "bW" => originalSupportedCanonicalPointBasis C₀ E SI hSI w.embedding
local notation "zI" => topLineVector bI0 bI1
local notation "zSO" => topLineVector bSO0 bSO1
local notation "alpha" => topLineCoordinate bO0 bO1
  (originalAdjunctionPointScalarInsertion C E hO w.embedding
    (zI ⊗ₜ[ℂ] topDetVector bQ0))
local notation "beta" => topLineCoordinate bSI0 bSI1
  (originalAdjunctionPointDualInsertion C E hO w.embedding
    (zSO ⊗ₜ[ℂ] topDetVector bW))

private theorem adjunction_actual_outer_frames :
    originalPairingMatrix (PA0).toLinearMap bSI1 bA0 = 1 ∧
    originalPairingMatrix (PB0).toLinearMap bD1 bO0 = 1 ∧
    originalPairingMatrix (PA1).toLinearMap bSI0 bA1 = 1 ∧
    originalPairingMatrix (PB1).toLinearMap bD0 bO1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [originalPairingMatrix, originalAdjunctionPointPairA0,
      originalAdjunctionPointPairB0, originalAdjunctionPointPairA1,
      originalAdjunctionPointPairB1, Basis.map_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.dualMap_apply, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem adjunction_actual_kernel_frames :
    originalAdjunctionScalarKernelPointLambda C E hO w.embedding zI =
      topLineVector bA0 bA1 ∧
    originalAdjunctionDualKernelPointLambda C E hO w.embedding zSO =
      topLineVector bD0 bD1 := by
  constructor
  · rw [originalAdjunctionScalarKernelPointLambda, LinearEquiv.trans_apply,
      ← cohomologyExteriorTransport_eq_determinantEquiv, topLineVector_transport,
      arithmeticOriginalKernelPointLambdaEquiv, topLineVector_transport]
    rfl
  · rw [originalAdjunctionDualKernelPointLambda, LinearEquiv.trans_apply,
      ← cohomologyExteriorTransport_eq_determinantEquiv, topLineVector_transport,
      arithmeticOriginalKernelPointLambdaEquiv, topLineVector_transport]
    rfl

/-- The finite cancellation on the TWO ACTUAL original point rows. The
cohomology bases are fixed above using the actual Serre duals. Neither the
original unit quotient frame nor the original SI quotient frame is changed.
Every adjoint square is a concrete imported trace theorem, not a premise. -/
private theorem adjunction_actual_insertion_pair_norm :
    ‖alpha‖ * ‖beta‖ =
      ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp eps).det‖ := by
  let U := LinearMap.range q
  let V := LinearMap.range δ
  let U' := LinearMap.range q'
  let V' := LinearMap.range δ'
  have hu : Module.finrank ℂ V' = Module.finrank ℂ U := by
    have hr := ((R0).split (R0).chooseSection).finrank_eq
    have ht := ((T1).split (T1).chooseSection).finrank_eq
    have ha := (PA0).finrank_eq
    have hb := (PB0).finrank_eq
    simp only [Module.finrank_prod, Subspace.dual_finrank_eq] at hr ht ha hb
    dsimp only [U, V']
    omega
  have hv : Module.finrank ℂ U' = Module.finrank ℂ V := by
    have hr := ((R1).split (R1).chooseSection).finrank_eq
    have ht := ((T0).split (T0).chooseSection).finrank_eq
    have ha := (PA1).finrank_eq
    have hb := (PB1).finrank_eq
    simp only [Module.finrank_prod, Subspace.dual_finrank_eq] at hr ht ha hb
    dsimp only [V, U']
    omega
  let bU := Module.finBasis ℂ U
  let bV := Module.finBasis ℂ V
  let bU' := (Module.finBasis ℂ U').reindex (finCongr hv)
  let bV' := (Module.finBasis ℂ V').reindex (finCongr hu)
  have hn : (originalSupportedUnitDetData C₀ E).rank =
      (originalSupportedCanonicalDetData C₀ E SI hSI).rank := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (actualRRCanonicalResidueUnitIndex C hregular hdim hSmooth P A hConnected
        omega_rel eOmega w p hp)
  let bQ := (bQ0).reindex (finCongr hn)
  let PU : V' →ₗ[ℂ] Module.Dual ℂ U :=
    (R0).chooseSection.val.dualMap.comp ((PB0).toLinearMap.comp V'.subtype)
  let PV : U' →ₗ[ℂ] Module.Dual ℂ V :=
    V.subtype.dualMap.comp ((PA1).toLinearMap.comp (T0).chooseSection.val)
  have hF := originalAdjunctionPointPair_f_adjoint C hregular hdim w p hp
  have hH := originalAdjunctionPointPair_h_adjoint C hregular hdim w p hp
  have hQ := originalAdjunctionPointPair_q_adjoint C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp
  have hD := originalAdjunctionPointPair_delta_adjoint C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp
  -- These image pairings descend by the OUTER original arrow equations.
  have hU : ∀ (v : V') (b : H[O,0]),
      PB0 (v : HR[(S1).X₁,1]) b = PU v ((q).rangeRestrict b) := by
    intro v b
    obtain ⟨t, ht⟩ := v.property
    have hz : h' (v : HR[(S1).X₁,1]) = 0 := (hh' _).2 ⟨t, ht⟩
    let z := ((R0).split (R0).chooseSection).symm b
    have hb : ((R0).split (R0).chooseSection) z = b :=
      ((R0).split (R0).chooseSection).apply_symm_apply b
    have hqz : z.2 = (q).rangeRestrict b := (R0).split_symm_snd (R0).chooseSection b
    conv_lhs => rw [← hb]
    change PB0 (v : HR[(S1).X₁,1]) (f z.1 + (R0).chooseSection.val z.2) = _
    rw [map_add, hF, hz, map_zero, LinearMap.zero_apply, mul_zero, zero_add]
    change PB0 (v : HR[(S1).X₁,1]) ((R0).chooseSection.val z.2) = _
    rw [hqz]
    rfl
  have hV : ∀ (y : H[SI,0]) (v : V),
      PA1 y (v : HR[(S0).X₁,1]) = PV ((q').rangeRestrict y) v := by
    intro y v
    obtain ⟨t, ht⟩ := v.property
    have hz : h (v : HR[(S0).X₁,1]) = 0 := (hh _).2 ⟨t, ht⟩
    let z := ((T0).split (T0).chooseSection).symm y
    have hy : ((T0).split (T0).chooseSection) z = y :=
      ((T0).split (T0).chooseSection).apply_symm_apply y
    have hqz : z.2 = (q').rangeRestrict y := (T0).split_symm_snd (T0).chooseSection y
    conv_lhs => rw [← hy]
    change PA1 (f' z.1 + (T0).chooseSection.val z.2) (v : HR[(S0).X₁,1]) = _
    rw [map_add, LinearMap.add_apply, hH, hz, map_zero, mul_zero, zero_add]
    change PA1 ((T0).chooseSection.val z.2) (v : HR[(S0).X₁,1]) = _
    rw [hqz]
    rfl
  have hmid0 : ∀ (t : HR[(S1).X₃,0]) (u : U),
      PQ t ((RQ).i u) = (-1 : ℂ)^epsQ * PU ((TQ).q t) u := by
    intro t u
    have hs0 : q ((R0).chooseSection.val u) = (u : HR[(S0).X₃,0]) :=
      congrArg Subtype.val (LinearMap.congr_fun (R0).chooseSection.property u)
    change PQ t (u : HR[(S0).X₃,0]) = _
    rw [← hs0, hQ]
    rfl
  have hmid1 : ∀ (u : U') (t : HR[(S0).X₃,0]),
      PQ ((TQ).i u) t = (-1 : ℂ)^epsD * PV u ((RQ).q t) := by
    intro u t
    have hs1 : q' ((T0).chooseSection.val u) = (u : HR[(S1).X₃,0]) :=
      congrArg Subtype.val (LinearMap.congr_fun (T0).chooseSection.property u)
    change PQ (u : HR[(S1).X₃,0]) t = _
    rw [← hs1, hD]
    rfl
  have first := adjunctionPairedRow_norm R0 T1
    (PA0).toLinearMap (PB0).toLinearMap PU epsF 0 hF
    (by intro v t; simpa only [pow_zero, one_mul] using hU v t)
    bA0 bO0 bU bSI1 bD1 bV'
  have middle := adjunctionPairedRow_norm RQ TQ PU PQ PV epsQ epsD hmid0 hmid1
    bU bQ bV bV' bW bU'
  have last := adjunctionPairedRow_norm R1 T0 PV (PA1).toLinearMap (PB1).toLinearMap 0 epsH
    (by intro y v; simpa only [pow_zero, one_mul] using hV y v) hH
    bV bA1 bO1 bU' bSI0 bD0
  obtain ⟨hPA0, hPB0, hPA1, hPB1⟩ :=
    adjunction_actual_outer_frames C hregular hdim w p hp
  rw [hPA0, hPB0, Matrix.det_one, norm_one] at first
  rw [hPA1, hPB1, Matrix.det_one, norm_one] at last
  have ha := adjunctionImageCoefficient_norm f q δ h hf hq hδ hh hs
    bA0 bO0 bQ bA1 bO1 bU bV
  have hb := adjunctionImageCoefficient_norm f' q' δ' h' hf' hq' hδ' hh' hs'
    bD0 bSI0 bW bD1 bSI1 bU' bV'
  have hAlpha : ‖alpha‖ =
      ‖adjunctionRowCoefficient R0 bA0 bO0 bU‖ *
      ‖adjunctionRowCoefficient R1 bV bA1 bO1‖ /
      ‖adjunctionRowCoefficient RQ bU bQ bV‖ := by
    rw [originalAdjunctionPointScalarInsertion_apply C E hO w.embedding hSmooth,
      (adjunction_actual_kernel_frames C hregular hdim w p hp).1,
      map_smul, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← topDetVector_reindex_finCongr bQ0 hn]
    exact ha
  have hBeta : ‖beta‖ =
      ‖adjunctionRowCoefficient T0 bD0 bSI0 bU'‖ *
      ‖adjunctionRowCoefficient T1 bV' bD1 bSI1‖ /
      ‖adjunctionRowCoefficient TQ bU' bW bV'‖ := by
    rw [originalAdjunctionPointDualInsertion_apply C E hO w.embedding hSmooth,
      (adjunction_actual_kernel_frames C hregular hdim w p hp).2,
      map_smul, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hb
  have hcancel := originalAdjunctionThreeImageRows_cancel
    ‖adjunctionRowCoefficient R0 bA0 bO0 bU‖
    ‖adjunctionRowCoefficient RQ bU bQ bV‖
    ‖adjunctionRowCoefficient R1 bV bA1 bO1‖
    ‖adjunctionRowCoefficient T0 bD0 bSI0 bU'‖
    ‖adjunctionRowCoefficient TQ bU' bW bV'‖
    ‖adjunctionRowCoefficient T1 bV' bD1 bSI1‖
    1 1 ‖(originalPairingMatrix PQ bW bQ).det‖ 1 1
    ‖(originalPairingMatrix PU bV' bU).det‖
    ‖(originalPairingMatrix PV bU' bV).det‖
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    (norm_ne_zero_iff.mpr (adjunctionRowCoefficient_ne_zero _ _ _ _))
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero first middle last
  rw [hAlpha, hBeta]
  simp only [div_one, mul_one] at hcancel
  refine hcancel.trans ?_
  let jE := actualRRCanonicalResidueUnitIndex C hregular hdim hSmooth
    P A hConnected omega_rel eOmega w p hp
  let g := (finCongr hn).symm.trans jE
  have hm : actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp eps =
      (originalPairingMatrix PQ bW bQ).reindex (Equiv.refl _) g := by
    ext i j
    simp only [actualRRCanonicalSignedResiduePairingMatrix,
      actualRRCanonicalResidueUnitBasis, originalPairingMatrix,
      Basis.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      bQ, g, jE, Equiv.trans_symm, Equiv.trans_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply]
  rw [hm, originalComplexMatrix_norm_det_reindex]

/-- The auxiliary dual frames are made from the ACTUAL S6 pairings. Their
Serre coefficients have norm one by the already written original coefficient
formula, not by a chosen determinant-line isometry. -/
private theorem adjunction_actual_serre_coefficients :
    ‖topLineCoordinate bSO0 bSO1
      (originalPointSerreLambda C O hO w.embedding (topLineVector bO0 bO1))‖ = 1 ∧
    ‖topLineCoordinate bSI0 bSI1
      (originalPointSerreLambda C I (E).cartier w.embedding zI)‖ = 1 := by
  constructor
  · rw [originalPointSerreLambda_coefficient_norm]
    have h0 : originalPairingMatrix (originalPointSerrePairing0 C O hO w.embedding).toLinearMap
        bSO1 bO0 = 1 := by
      ext i j
      simp only [originalPairingMatrix, Basis.map_apply,
        LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self, Matrix.one_apply]
    have h1 : originalPairingMatrix (originalPointSerrePairing1 C O hO w.embedding).toLinearMap
        bSO0 bO1 = 1 := by
      ext i j
      simp only [originalPairingMatrix, Basis.map_apply,
        LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self, Matrix.one_apply]
    rw [h0, h1, Matrix.det_one, norm_one, div_self one_ne_zero]
  · rw [originalPointSerreLambda_coefficient_norm]
    have h0 : originalPairingMatrix (originalPointSerrePairing0 C I (E).cartier w.embedding).toLinearMap
        bSI1 bI0 = 1 := by
      ext i j
      simp only [originalPairingMatrix, Basis.map_apply,
        LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self, Matrix.one_apply]
    have h1 : originalPairingMatrix (originalPointSerrePairing1 C I (E).cartier w.embedding).toLinearMap
        bSI0 bI1 = 1 := by
      ext i j
      simp only [originalPairingMatrix, Basis.map_apply,
        LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self, Matrix.one_apply]
    rw [h0, h1, Matrix.det_one, norm_one, div_self one_ne_zero]

/-- Actual stabilized adjunction on genuine integral elements. This is the
concrete original-row application consumed by the final canonical scalar
extraction. Both quotient determinant scalars and the full H1 determinant
remain; only explicit Koszul signs have had their norm taken. -/
theorem originalAdjunctionIntegralStabilized_originalRows_norm
    (x : originalAdjunctionIdealLambda C E)
    (u : (originalSupportedUnitDetData C₀ E).lattice)
    (v : originalAdjunctionDualQuotientDet C E) :
    let l := originalAdjunctionIdealPointCoordinate C E w.embedding
    ‖l (eI (((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
      ((1 : ℂ) ⊗ₜ[R]
        ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm u) ⊗ₜ[R] v))))‖ =
    ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp eps).det‖ *
      (‖w.embedding (u : K)‖ * ‖w.embedding (v : K)‖ *
        ‖l (eI ((1 : ℂ) ⊗ₜ[R] x))‖) := by
  let l := originalAdjunctionIdealPointCoordinate C E w.embedding
  let z := eI ((1 : ℂ) ⊗ₜ[R] x)
  let tO := topLineCoordinate bSO0 bSO1
    (originalPointSerreLambda C O hO w.embedding (topLineVector bO0 bO1))
  let tI := topLineCoordinate bSI0 bSI1
    (originalPointSerreLambda C I (E).cartier w.embedding zI)
  let t := alpha * tO * beta / tI
  have hframe := originalAdjunctionPointStabilized_frame C E hO w.embedding
    bI0 bI1 bO0 bO1 bSO0 bSO1 bSI0 bSI1
  change originalAdjunctionPointStabilized C E hO w.embedding
      ((zI ⊗ₜ[ℂ] topDetVector bQ0) ⊗ₜ[ℂ] topDetVector bW) = t • zI at hframe
  have ht : ‖t‖ =
      ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp eps).det‖ := by
    obtain ⟨hO', hI'⟩ := adjunction_actual_serre_coefficients C hregular hdim w p hp
    dsimp only [t, tO, tI]
    rw [norm_div, norm_mul, norm_mul, hO', hI', mul_one, div_one]
    exact adjunction_actual_insertion_pair_norm C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp
  let c := topLineCoordinate bI0 bI1 z
  have hz : c • zI = z := topLineVector_spans bI0 bI1 z
  have hout : eI (((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
      ((1 : ℂ) ⊗ₜ[R]
        ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm u) ⊗ₜ[R] v))) =
      (t * w.embedding (u : K) * w.embedding (v : K)) • z := by
    rw [← originalAdjunctionPointStabilized_integral C E hO w.embedding x u v,
      originalAdjunctionCanonicalUnitPointExterior_tmul,
      originalArithmeticQuotientPointExterior_tmul, one_mul]
    change originalAdjunctionPointStabilized C E hO w.embedding
      ((z ⊗ₜ[ℂ] (w.embedding (u : K) • topDetVector bQ0)) ⊗ₜ[ℂ]
        (w.embedding (v : K) • topDetVector bW)) = _
    rw [← hz, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
      map_smul, hframe, smul_smul, smul_smul]
    congr 1
    ring
  change ‖l _‖ = _
  rw [hout, map_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul, ht]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
