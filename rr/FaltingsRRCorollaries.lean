import FaltingsRRPublicNames

/-! # Cheap corollaries of line-bundle Faltings–Riemann–Roch (roadmap M0(b))

All statements use the public names of `FaltingsRRPublicNames`; this file has no
private-name lookup.

* `actualRRLineBundleCanonicalPairing_eq_pair_sub_chi`: κ_ω is forced by RR,
  κ_ω(D) = D·D − 2(χ D − χ 0).
* `actualRRLineBundleCanonicalPairing_independent`: κ_ω does not depend on the auxiliary
  pair (omega_rel, eOmega). Proved from `RR.riemannRoch` (i.e. `faltingsRiemannRoch`) for
  the two pairs, with a positive homogeneous `ν0` built here
  (`actualRR_exists_homogeneous_norm`).
* Numeric word independence, from `lbRRFixedWord_riemannRoch`:
  `actualRRFixedWordChi_eq_greenHaarChi` (every word ps: χWord d ps = χ (wordD d ps)),
  `actualRRFixedWordChi_of_nodup_cover` (a duplicate-free word covering the support of d
  gives χ of the divisor d) and `actualRRFixedWordChi_perm` (reordering the word).
  These hold for every connectedness witness and need no σ or hGI, but they are
  conditional on an auxiliary pair (omega_rel, eOmega), as RR itself is.
* `RR.riemannRoch_forall_areaDensity`: the explicitly typed ∀A form of RR, with the
  connectedness witness produced from hGI.

Scope (roadmap decision 0.1): χ is the insertion-defined Green–Haar χ, not Faltings'
Theorem-1 χ; for A ≠ μ_Ar it is not an invariant of the hermitian line bundle.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Generic lemmas -/

/-- Every complex vector space carries a positive, absolutely homogeneous function
(the ℓ¹ norm in a basis). Used to supply a `ν0` where a statement does not involve one. -/
theorem actualRR_exists_homogeneous_norm (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ∃ ν : V → ℝ, (∀ (c : ℂ) (x : V), ν (c • x) = ‖c‖ * ν x) ∧ ∀ x : V, x ≠ 0 → 0 < ν x := by
  let b := Module.Basis.ofVectorSpace ℂ V
  refine ⟨fun x => (b.repr x).sum (fun _ a => ‖a‖), ?_, ?_⟩
  · intro c x
    change (b.repr (c • x)).sum (fun _ a => ‖a‖) = ‖c‖ * (b.repr x).sum (fun _ a => ‖a‖)
    rw [map_smul, Finsupp.sum_smul_index' (fun _ => norm_zero), Finsupp.mul_sum]
    simp only [norm_smul]
  · intro x hx
    have hr : b.repr x ≠ 0 := (b.repr).map_ne_zero_iff.mpr hx
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hr
    change 0 < ∑ j ∈ (b.repr x).support, ‖b.repr x j‖
    exact lt_of_lt_of_le (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hi))
      (Finset.single_le_sum (f := fun j => ‖b.repr x j‖) (fun j _ => norm_nonneg _) hi)

/-- A word sum of weighted coefficients is the `Finsupp.sum` over the divisor the word
spells (duplicates counted with multiplicity). -/
theorem actualRRWordSum_eq_finsuppSum {P : Type*} (d : P →₀ ℤ) (f : P → ℝ) (ps : List P) :
    (ps.map (fun q => (d q : ℝ) * f q)).sum =
      ((ps.map (fun p => Finsupp.single p (d p))).sum).sum (fun q n => (n : ℝ) * f q) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_single_index (by simp), ih]

/-- A duplicate-free word covering the support spells the finitely supported function. -/
theorem actualRRWordSingleSum_of_nodup_cover {P : Type*} (d : P →₀ ℤ) (ps : List P)
    (hnd : ps.Nodup) (hcov : ∀ p, d p ≠ 0 → p ∈ ps) :
    (ps.map (fun p => Finsupp.single p (d p))).sum = d := by
  rw [← List.sum_toFinset _ hnd]
  have hsub : d.support ⊆ ps.toFinset := fun p hp =>
    List.mem_toFinset.mpr (hcov p (Finsupp.mem_support_iff.mp hp))
  rw [← Finsupp.sum_of_support_subset d hsub (fun p n => Finsupp.single p n)
    (fun _ _ => Finsupp.single_zero _)]
  exact d.sum_single

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-! ### Numeric word independence -/

section Word
variable
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : RR.Divisor (C.toProjectiveFlatRelativeCurve))
  (eOmega : RR.divisorSheaf (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅
    omegaAdj C)

include omega_rel eOmega in
/-- **Numeric word independence.** For every word `ps` (any order, any repetitions),
the fixed-word χ equals the support-word Green–Haar χ of the divisor the word spells.

Hypotheses: those of `lbRRFixedWord_riemannRoch` (any connectedness witness), with the
A3 identity discharged by `actualRRTraceFrameCartierFactor_holds`; in particular an
auxiliary pair `omega_rel`, `eOmega : O(omega_rel) ≅ omegaAdj C`, which does not occur
in the conclusion. -/
theorem actualRRFixedWordChi_eq_greenHaarChi
    (d : RR.Prime (C.toProjectiveFlatRelativeCurve) →₀ ℤ)
    (ps : List (RR.Prime (C.toProjectiveFlatRelativeCurve))) :
    actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (actualRRFixedWordDivisor C d ps) := by
  have hA3 : ActualRRTraceAdjunction C hregular hdim hSmooth P A hConnected omega_rel eOmega :=
    actualRRTraceAdjunction_of_pointNorms C hregular hdim hSmooth P A hConnected
      omega_rel eOmega
      (actualRRTraceFramePointNorms_of_cartierFactors C hregular hdim hSmooth P A hConnected
        omega_rel eOmega
        (fun p hp w j => actualRRTraceFrameCartierFactor_holds C hregular hdim p hp hSmooth
          P A hConnected w j))
  have hw := lbRRFixedWord_riemannRoch C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos omega_rel eOmega hA3 d ps
  have hf := lbRRGreenHaarChi_finite_riemannRoch C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos omega_rel eOmega hA3 ((ps.map (fun p => Finsupp.single p (d p))).sum)
  have hD : actualRRFixedWordDivisor C d ps =
      includeFinite (RR.Prime C₀) (InfinitePlace K)
        ((ps.map (fun p => Finsupp.single p (d p))).sum) := rfl
  rw [hw, hD, hf, actualRRWordSum_eq_finsuppSum]

include omega_rel eOmega in
/-- **Numeric word independence, covering words.** If `ps` has no repetitions and contains
the support of `d`, the fixed-word χ is the Green–Haar χ of the divisor `d`; so it is the
same for all such words.

Hypotheses: as for `actualRRFixedWordChi_eq_greenHaarChi` (an auxiliary pair
`omega_rel`, `eOmega`, not in the conclusion). -/
theorem actualRRFixedWordChi_of_nodup_cover
    (d : RR.Prime (C.toProjectiveFlatRelativeCurve) →₀ ℤ)
    (ps : List (RR.Prime (C.toProjectiveFlatRelativeCurve)))
    (hnd : ps.Nodup) (hcov : ∀ p, d p ≠ 0 → p ∈ ps) :
    actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (includeFinite (RR.Prime C₀) (InfinitePlace K) d) := by
  rw [actualRRFixedWordChi_eq_greenHaarChi C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos omega_rel eOmega d ps]
  have hD : actualRRFixedWordDivisor C d ps = includeFinite (RR.Prime C₀) (InfinitePlace K) d :=
    congrArg (includeFinite (RR.Prime C₀) (InfinitePlace K))
      (actualRRWordSingleSum_of_nodup_cover d ps hnd hcov)
  rw [hD]

include omega_rel eOmega in
/-- **Numeric word independence, reordering.** Permuting the word does not change the
fixed-word χ.

Hypotheses: as for `actualRRFixedWordChi_eq_greenHaarChi` (an auxiliary pair
`omega_rel`, `eOmega`, not in the conclusion). -/
theorem actualRRFixedWordChi_perm
    (d : RR.Prime (C.toProjectiveFlatRelativeCurve) →₀ ℤ)
    (ps qs : List (RR.Prime (C.toProjectiveFlatRelativeCurve))) (h : ps.Perm qs) :
    actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps =
      actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d qs := by
  rw [actualRRFixedWordChi_eq_greenHaarChi C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos omega_rel eOmega d ps,
    actualRRFixedWordChi_eq_greenHaarChi C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos omega_rel eOmega d qs]
  have hD : actualRRFixedWordDivisor C d ps = actualRRFixedWordDivisor C d qs :=
    congrArg (includeFinite (RR.Prime C₀) (InfinitePlace K))
      (List.Perm.sum_eq (h.map _))
  rw [hD]

end Word

/-! ### κ_ω is forced by RR, hence independent of (omega_rel, eOmega) -/

variable (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth hGI

/-- **κ_ω is forced by RR**: κ_ω(D) = D·D − 2(χ D − χ 0), for every `ν0`.

Hypotheses: those of `RR.riemannRoch`. -/
theorem actualRRLineBundleCanonicalPairing_eq_pair_sub_chi
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (D : RR.Divisor C₀) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon omega_rel eOmega D =
      (actualRRIntersection C₀ hregular hdim hSmooth P A hCon).pair D D -
        2 * (actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos D -
          actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos 0) := by
  have h := RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI D
  linarith only [h]

/-- **κ_ω does not depend on the auxiliary pair (omega_rel, eOmega).** For two divisors
with O(omega_rel) ≅ omegaAdj C ≅ O(omega_rel'), the line-bundle canonical pairings agree
at every divisor. Proved by subtracting `RR.riemannRoch` for the two pairs (χ and the
pairing do not involve the pair); the `ν0` needed there comes from
`actualRR_exists_homogeneous_norm`.

Hypotheses: `hregular`, `hdim`, `hSmooth`, `hGI`, `P`, `A` and the two pairs. -/
theorem actualRRLineBundleCanonicalPairing_independent
    (omega_rel omega_rel' : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (eOmega' : RR.divisorSheaf C₀ hregular hdim omega_rel' ≅ omegaAdj C)
    (D : RR.Divisor C₀) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon omega_rel eOmega D =
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
        omega_rel' eOmega' D := by
  have hν := fun w : InfinitePlace K => actualRR_exists_homogeneous_norm
    (pointLambda C₀ w.embedding (complexLine C₀ w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)))
  choose ν0 hν0Hom hν0Pos using hν
  rw [actualRRLineBundleCanonicalPairing_eq_pair_sub_chi C hregular hdim hSmooth P A hGI
      ν0 hν0Hom hν0Pos omega_rel eOmega D,
    actualRRLineBundleCanonicalPairing_eq_pair_sub_chi C hregular hdim hSmooth P A hGI
      ν0 hν0Hom hν0Pos omega_rel' eOmega' D]

end ArithCoh.Faltings.RiemannRochConstruction

/-! ### The ∀A corollary -/

namespace ArithCoh.Faltings.RR
open ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **RR for every smooth area density (the ∀A corollary).** One auxiliary datum
(P, ν0, omega_rel, eOmega) — none of which depends on A — gives
χ_A D = (D·_A D − κ_ω^A D)/2 + χ_A 0 for every area density A and every divisor D.
The connectedness witness is produced from `hGI`.

Hypotheses: `hregular`, `hdim`, `hSmooth`, `hGI`, `P`, `ν0` (homogeneous, positive) and an
auxiliary pair `omega_rel`, `eOmega : O(omega_rel) ≅ omegaAdj C`. This is RR for the
insertion-defined χ; for A ≠ μ_Ar that χ is not Faltings' χ (roadmap decision 0.1); the
instance A := μ_Ar is milestone M3. -/
theorem riemannRoch_forall_areaDensity
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C) :
    ∀ (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf)) (D : RR.Divisor C₀),
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          ν0 hν0Hom hν0Pos D =
        ((actualRRIntersection C₀ hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair D D -
          actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
            omega_rel eOmega D) / 2 +
        actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          ν0 hν0Hom hν0Pos 0 :=
  fun A D => RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI D

end ArithCoh.Faltings.RR
