import FaltingsLambdaWordIndependence

/-! # d3 refined: the λ-metric in any-word form (Λ lane, M5f; roadmap rows T1-W, T1-iii)

`FaltingsLambdaMetricWord` refines the d3 interface `FaltingsLambdaMetric`
(rr/FaltingsIfaceLambdaMetric.lean, not edited) by one field, `anyWord`: the norm `N (d, 0)`
on λ(O(D)) at the place w is the insertion norm of ANY duplicate-free word l covering the
support of d (horizontal letters with nonzero coefficient; vertical letters arbitrary),
transported by canonical moves (`FaltingsLambdaWordIsMove`, rr/FaltingsLambdaWordMoves.lean).
In d3 this held only for the fixed word `d.support.toList` (field `fixedWord`).

## Results
* `FaltingsLambdaMetric.toWord`: every d3 metric is word independent, under the two
  isolated inputs `FaltingsLambdaHorizontalSwap` and `FaltingsLambdaHorizontalLiftNatural`
  (rr/FaltingsLambdaWordIndependence.lean);
* `faltingsLambdaFoldMetricWord`: the instance (the signed insertion fold), under the same
  two inputs;
* **T1-iii at every place, for every D and every point (prime) P** (roadmap row T1-iii:
  "for a divisor D and a point P, λ(RΓ(O(D))) ≅ λ(RΓ(O(D−P))) ⊗ O(D)[P] is an isometry";
  the row's remaining work is "for all D and P, at each place: follows from T1-W"):
  - `FaltingsLambdaMetricWord.insert_horizontal`: for a horizontal P in the support,
    N(D) is, through moves, the insertion of P (with multiplicity d_P, each step the
    actual one-point insertion isomorphism with the Green point metric) on top of the norm
    of the remaining word, whatever that word is;
  - `FaltingsLambdaMetricWord.insert_vertical`: the same for a vertical prime, with the
    actual vertical cons isomorphism.

## Note on the roadmap row T1-iii
The row's statement is the INSERTION isometry (Theorem 1 (iii), p. 395), not isometry
invariance: isometry invariance is (i) (row T1-i, M8c). Neither (iii) nor word independence
needs A = μ_Ar; the d3 file's deviation note 5 ("isometry invariance (M5(f), needs
A = μ_Ar)") refers to (i).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.LambdaWord

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsLambdaMetricWordPointTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local notation "Prime" => (faltingsLambdaPrime%) C
local notation "Tail[" d "," ps "]" => (faltingsLambdaTail%) C hregular hdim d ps

section OnePlace
variable (w : InfinitePlace K)
  (Pw : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (Aw : ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hCw : PreconnectedSpace (ComplexRationalPoint C w.embedding))
local notation "CL" => complexLine C w.embedding
local notation "PK" => FiniteSignedNormCore.actualRRNormPacket C w.embedding

/-- **d3 in any-word form.** A d3 metric whose norm on λ(O(D)) is the insertion norm of
every admissible word, through canonical moves. -/
structure FaltingsLambdaMetricWord (ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf)))
    extends FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0 where
  anyWord : ∀ (d : (faltingsLambdaPrime%) C →₀ ℤ) (l : List Prime), l.Nodup →
    (∀ p, d p ≠ 0 → p ∈ l) → (∀ p ∈ l, (C.f p.1).asIdeal = ⊥ → d p ≠ 0) →
    ∃ (n : List Prime) (e : CL (Tail[d, l]) ≅ CL (Tail[d, n]))
      (f : CL (Tail[d, d.support.toList]) ≅ CL (Tail[d, n])),
      FaltingsLambdaWordIsMove C hregular hdim w d e ∧
      FaltingsLambdaWordIsMove C hregular hdim w d f ∧
      ∀ x, N (d, 0) ((faltingsLambdaWordDet C w f).symm (faltingsLambdaWordDet C w e x)) =
        (word d l).val x

variable {C hregular hdim hSmooth w Pw Aw hCw}

/-- Every d3 metric is word independent, under the two isolated inputs of T1-W. -/
def FaltingsLambdaMetric.toWord {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (hSW : FaltingsLambdaHorizontalSwap C hregular hdim hSmooth w Pw Aw hCw)
    (hNAT : FaltingsLambdaHorizontalLiftNatural C hregular hdim hSmooth w Pw Aw hCw) :
    FaltingsLambdaMetricWord C hregular hdim hSmooth w Pw Aw hCw ν0 :=
  { S with anyWord := fun d _ hl hcl hhl => S.N_word_independent hSW hNAT d hl hcl hhl }

namespace FaltingsLambdaMetricWord

/-- **T1-iii, horizontal (every D, every P, at the place w).** For a horizontal prime P in
the support of d and ANY duplicate-free word `rest` completing it, the norm on λ(O(D)) is,
through canonical moves, the insertion of P (multiplicity d_P) on top of the norm of
`rest`. -/
theorem insert_horizontal {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (M : FaltingsLambdaMetricWord C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) (P : Prime) (hP : (C.f P.1).asIdeal = ⊥)
    (rest : List Prime) (hnd : (P :: rest).Nodup) (hcov : ∀ p, d p ≠ 0 → p ∈ P :: rest)
    (hh : ∀ p ∈ P :: rest, (C.f p.1).asIdeal = ⊥ → d p ≠ 0) :
    ∃ (n : List Prime) (e : CL (Tail[d, P :: rest]) ≅ CL (Tail[d, n]))
      (f : CL (Tail[d, d.support.toList]) ≅ CL (Tail[d, n])),
      FaltingsLambdaWordIsMove C hregular hdim w d e ∧
      FaltingsLambdaWordIsMove C hregular hdim w d f ∧
      ∀ x, M.N (d, 0) ((faltingsLambdaWordDet C w f).symm (faltingsLambdaWordDet C w e x)) =
        (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw P hP d rest
          (M.word d rest)).val x := by
  obtain ⟨n, e, f, he, hf, h⟩ := M.anyWord d (P :: rest) hnd hcov hh
  refine ⟨n, e, f, he, hf, fun x => ?_⟩
  rw [h x, M.insertH d P rest hP]

/-- **T1-iii, vertical.** For a vertical prime V and any duplicate-free word `rest`
completing it, the norm on λ(O(D)) is, through canonical moves, the norm of `rest` pulled
back along the actual vertical cons isomorphism. -/
theorem insert_vertical {ν0 : PK (CL (SheafOfModules.unit C.X.ringCatSheaf))}
    (M : FaltingsLambdaMetricWord C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : (faltingsLambdaPrime%) C →₀ ℤ) (V : Prime) (hV : (C.f V.1).asIdeal ≠ ⊥)
    (rest : List Prime) (hnd : (V :: rest).Nodup) (hcov : ∀ p, d p ≠ 0 → p ∈ V :: rest)
    (hh : ∀ p ∈ V :: rest, (C.f p.1).asIdeal = ⊥ → d p ≠ 0) :
    ∃ (n : List Prime) (e : CL (Tail[d, V :: rest]) ≅ CL (Tail[d, n]))
      (f : CL (Tail[d, d.support.toList]) ≅ CL (Tail[d, n])),
      FaltingsLambdaWordIsMove C hregular hdim w d e ∧
      FaltingsLambdaWordIsMove C hregular hdim w d f ∧
      ∀ x, M.N (d, 0) ((faltingsLambdaWordDet C w f).symm (faltingsLambdaWordDet C w e x)) =
        (M.word d rest).val (faltingsLambdaVerticalTransport C hregular hdim w d V hV rest x) := by
  obtain ⟨n, e, f, he, hf, h⟩ := M.anyWord d (V :: rest) hnd hcov hh
  exact ⟨n, e, f, he, hf, fun x => (h x).trans (M.insertV d V rest hV x)⟩

end FaltingsLambdaMetricWord
end OnePlace

/-! ### The instance -/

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

/-- **Instance of the any-word d3**: the signed insertion fold, under the two isolated
inputs of T1-W at the place w. -/
def faltingsLambdaFoldMetricWord (w : InfinitePlace K)
    (hSW : FaltingsLambdaHorizontalSwap C hregular hdim hSmooth w (P w) (A w) (hConnected w))
    (hNAT : FaltingsLambdaHorizontalLiftNatural C hregular hdim hSmooth w (P w) (A w)
      (hConnected w)) :
    FaltingsLambdaMetricWord C hregular hdim hSmooth w (P w) (A w) (hConnected w)
      (faltingsLambdaBasePacket C ν0 hν0Hom hν0Pos w) :=
  (faltingsLambdaFoldMetric C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w).toWord
    hSW hNAT

end ArithCoh.Faltings.RiemannRochConstruction
