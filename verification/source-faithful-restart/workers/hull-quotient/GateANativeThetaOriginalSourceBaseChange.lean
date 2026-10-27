import GateANativeThetaOriginalSourceBaseConstruction

/-! UNVERIFIED source-only restriction assembly for the SAME original point/maps.
Construction15 is split so a checked constructor can be cached independently.
No marked-cover, canonical E or all-N native comparison is assumed. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange
open NumberField Iut.LocalConstruct FormalSpectrum RestrictedLaurentSeries
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateASourceConstTower.Actual GateANativeThetaSourceCoefficientMap
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalMarkedCoordinate
open GateALevelNodeMap GateANativeThetaSourceIdeal
universe u

/- Generic vendor extensionality is proved BEFORE inserting actual source data. -/
private theorem rps_scalar_continuous {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
    (H : RestrictedPowerSeries R I 2 →+* S)
    (hH : ∀ a : R, H (algebraMap R (RestrictedPowerSeries R I 2) a) = φ a)
    (m : ℕ) (x : RestrictedPowerSeries R I 2)
    (hx : x ∈ RestrictedPowerSeries.idealOfDefinition R I 2 ^ m) : H x ∈ J ^ m := by
  have hs : H.comp (algebraMap R (RestrictedPowerSeries R I 2)) = φ := RingHom.ext hH
  have hi : (RestrictedPowerSeries.idealOfDefinition R I 2).map H ≤ J := by
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map, Ideal.map_map, hs]
    exact hφ
  have hm : (RestrictedPowerSeries.idealOfDefinition R I 2 ^ m).map H ≤ J ^ m := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hi m
  exact hm (Ideal.mem_map_of_mem _ hx)

private theorem rps_scalar_ext {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (φ : R →+* S)
    (hφ : I.map φ ≤ J) (hI : I.FG)
    (F G : RestrictedPowerSeries R I 2 →+* S)
    (hF : ∀ a : R, F (algebraMap R (RestrictedPowerSeries R I 2) a) = φ a)
    (hG : ∀ a : R, G (algebraMap R (RestrictedPowerSeries R I 2) a) = φ a)
    (hX : ∀ i : Fin 2, F (AdicCompletion.of _ _ (MvPolynomial.X i)) =
      G (AdicCompletion.of _ _ (MvPolynomial.X i))) : F = G :=
  RestrictedPowerSeries.hom_ext J hI
    (rps_scalar_continuous I J φ hφ F hF)
    (rps_scalar_continuous I J φ hφ G hG)
    (fun a => (hF a).trans (hG a).symm) hX

private theorem rps_eval_base_naturality {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [Algebra R S] [IsAdicComplete I R] [IsAdicComplete J S]
    (hI : I.FG) (hIJ : I.map (algebraMap R S) ≤ J) (v : Fin 2 → R) :
    RestrictedPowerSeries.evalHom R I 2 J hIJ (fun i => algebraMap R S (v i)) =
      (algebraMap R S).comp (RestrictedPowerSeries.evalHom R I 2 I
        (by simpa only [Algebra.algebraMap_self, Ideal.map_id] using (le_rfl : I ≤ I)) v) := by
  apply rps_scalar_ext I J (algebraMap R S) hIJ hI
  · intro a
    exact RestrictedPowerSeries.evalHom_algebraMap J hIJ (fun i => algebraMap R S (v i)) a
  · intro a
    rw [RingHom.comp_apply, RestrictedPowerSeries.evalHom_algebraMap,
      Algebra.algebraMap_self, RingHom.id_apply]
  · intro i
    simp only [RingHom.comp_apply, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]

private theorem rps_eval_coordinate {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [Algebra R S] [IsAdicComplete J S]
    (hIJ : I.map (algebraMap R S) ≤ J) (v : Fin 2 → S) (i : Fin 2) :
    RestrictedPowerSeries.evalHom R I 2 J hIJ v
      (AdicCompletion.of _ _ (MvPolynomial.X i)) = v i := by
  rw [RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)
local instance restrictionOriginalAlgebra :
    Algebra (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb) :=
  originalSourceAlgebra h27 D htwo w hb
local instance restrictionSourceComplete :
    IsAdicComplete (sourceIdeal h27 D htwo w hb) (SourceRing h27 D htwo w hb) :=
  sourceComplete h27 D htwo w hb

/-- Dense polynomial equality extends to the actual completed map by DERIVED filtration continuity.
No completed-map compatibility is supplied as a premise. -/
theorem originalToSourcePolyEval_eq (j : ℕ) :
    originalToSourcePolyEval h27 D htwo w hw hb z tau htau j =
      (algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb)).comp
        (nodeSourcePolyEval h27 D htwo w hw hb z tau htau j) := by
  exact rps_eval_base_naturality (maximalIdeal D (D.V.sectFin w))
    (sourceIdeal h27 D htwo w hb) (maximalIdeal_fg D (D.V.sectFin w))
    (sourceOriginalIdeal_le h27 D htwo w hb)
    (integerSourcePoint h27 D htwo w hw hb z tau htau j)

/-- The ACTUAL source node basechange restricts to the original polynomial-completion
point. Continuity is derived from the exact scalar square, not assumed. -/
theorem sourceNodeBaseChange_completed (j : ℕ) :
    (sourceNodeEval h27 D htwo w hw hb z tau htau j).comp
      ((sourceNodeBaseChange h27 D htwo w hb).comp
        ((annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb)).toRingHom)) =
      originalToSourcePolyEval h27 D htwo w hw hb z tau htau j := by
  let F := (sourceNodeEval h27 D htwo w hw hb z tau htau j).comp
    ((sourceNodeBaseChange h27 D htwo w hb).comp
      ((annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)).toRingHom))
  let G := originalToSourcePolyEval h27 D htwo w hw hb z tau htau j
  change F = G
  have hF : ∀ a : Integers D (D.V.sectFin w),
      F (algebraMap (Integers D (D.V.sectFin w)) _ a) =
        algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb) a := by
    intro a
    change sourceNodeEval h27 D htwo w hw hb z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb)
          (algebraMap (Integers D (D.V.sectFin w)) _ a))) = _
    rw [AlgHom.commutes (annulusMk (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)) a]
    rw [sourceNodeBaseChange, nodeLevelMap_algebraMap, sourceNodeEval_base]
  have hG : ∀ a : Integers D (D.V.sectFin w),
      G (algebraMap (Integers D (D.V.sectFin w)) _ a) =
        algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb) a := by
    intro a
    exact RestrictedPowerSeries.evalHom_algebraMap
      (sourceIdeal h27 D htwo w hb) (sourceOriginalIdeal_le h27 D htwo w hb)
      (sourcePoint h27 D htwo w hw hb z tau htau j) a
  have heval (i : Fin 2) : originalToSourcePolyEval h27 D htwo w hw hb z tau htau j
      (AdicCompletion.of
        ((maximalIdeal D (D.V.sectFin w)).map
          (algebraMap (Integers D (D.V.sectFin w))
            (MvPolynomial (Fin 2) (Integers D (D.V.sectFin w)))))
        (MvPolynomial (Fin 2) (Integers D (D.V.sectFin w))) (MvPolynomial.X i)) =
      sourcePoint h27 D htwo w hw hb z tau htau j i :=
    rps_eval_coordinate (maximalIdeal D (D.V.sectFin w)) (sourceIdeal h27 D htwo w hb)
      (sourceOriginalIdeal_le h27 D htwo w hb) (sourcePoint h27 D htwo w hw hb z tau htau j) i
  apply rps_scalar_ext (maximalIdeal D (D.V.sectFin w)) (sourceIdeal h27 D htwo w hb)
    (algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb))
    (sourceOriginalIdeal_le h27 D htwo w hb) (maximalIdeal_fg D (D.V.sectFin w)) F G hF hG
  intro i
  fin_cases i
  · change sourceNodeEval h27 D htwo w hw hb z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))) =
      originalToSourcePolyEval h27 D htwo w hw hb z tau htau j (annulusX _ _)
    rw [sourceNodeBaseChange, nodeLevelMap_x, pow_one, sourceNodeEval_X]
    exact (heval 0).symm
  · change sourceNodeEval h27 D htwo w hw hb z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))) =
      originalToSourcePolyEval h27 D htwo w hw hb z tau htau j (annulusY _ _)
    rw [sourceNodeBaseChange, nodeLevelMap_y, pow_one, sourceNodeEval_Y]
    exact (heval 1).symm

/-- The actual SOURCE completed node evaluation restricts to the SAME accepted
originalNodeEval, using the retained coefficient square. No marked-cover premise. -/
theorem sourceCompletedNodeEval_restrict (j : ℕ) :
    (sourceCompletedNodeEval h27 D htwo w hw hb prime z tau htau j).comp
      (sourceNodeBaseChange h27 D htwo w hb) =
        originalNodeEval h27 D htwo w hw hb prime z tau htau j := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  have hp := RingHom.congr_fun
    (sourceNodeBaseChange_completed h27 D htwo w hw hb z tau htau j) p
  change sourceNodeEval h27 D htwo w hw hb z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb) p)) =
      originalToSourcePolyEval h27 D htwo w hw hb z tau htau j p at hp
  change coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
      (sourceNodeEval h27 D htwo w hw hb z tau htau j
        (sourceNodeBaseChange h27 D htwo w hb
          (annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
            (parameter D (D.V.sectFin w) htwo hb) p))) = _
  have h1 := congrArg (coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)) hp
  have h2 := congrArg (coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
    (RingHom.congr_fun (originalToSourcePolyEval_eq h27 D htwo w hw hb z tau htau j) p)
  have h3 := coefficientMap_base D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
    (nodeSourcePolyEval h27 D htwo w hw hb z tau htau j p)
  have h4 := originalNodeEval_mk h27 D htwo w hw hb prime z tau htau j p
  exact h1.trans (h2.trans (h3.trans h4.symm))

end Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.originalToSourcePolyEval_eq
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeBaseChange_completed
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceCompletedNodeEval_restrict
