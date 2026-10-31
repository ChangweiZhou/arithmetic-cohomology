import FaltingsRRActualNumericalInfinity
import FaltingsRRVerticalFixedHeadIncrement

/-! # d3. The λ metric interface, with its instance (Λ lane, M0(c))

Interface `FaltingsLambdaMetric` of FRR_ROADMAP_NOETHER.md §(d) d3, compiled together
with its instance `faltingsLambdaFoldMetric`: the signed insertion fold
`actualRRFiniteSignedNormList` (rr/FaltingsRRActualFiniteSignedNorm.lean), scaled at
infinity as in `actualRRGreenLambdaNorm` (rr/FaltingsRRActualNumericalInfinity.lean),
whose Haar χ is the χ of `faltingsRiemannRoch` (`faltingsLambdaFoldMetric_haarChi`).
The concrete fold is unfolded only in this file.

## Deviation from roadmap

1. **Fixed-word form of (iii) (`insertH`, `insertV`).** The roadmap's
   `N (D + E) = transport (N D ⊗ ‖·‖_{O(D+E)|E})` for an arbitrary D and prime E is NOT
   stated. For the fold it would require word independence of the per-place norm,
   i.e. M5(f), which is open. The fields are stated instead on the word-indexed fold
   `word d ps`, a norm on λ(Tail[d, ps]) with Tail[d, ps] = ⊗_{q ∈ ps} O(d_q·q) (the
   literal tensor fold, in the order of the list):
   * `nil`: the empty word carries the base norm `ν0` on λ(O_X);
   * `insertH`: for a horizontal head p, `word d (p :: ps)` is the |d_p|-fold point
     insertion of p (`faltingsLambdaSignedPowerNorm`: one step is the transport, through
     the actual twist-down / ordered point-insertion iso, of the previous norm with the
     Green point metric on the restriction) applied to `word d ps`;
   * `insertV`: for a vertical head p, `word d (p :: ps)` is `word d ps` pulled back along
     the actual vertical cons iso O(V)_w ≅ O (`faltingsLambdaVerticalStep`).
   The norm on λ(O(D)) is tied to the FIXED word `d.support.toList` (`fixedWord`). The
   roadmap's "partial divisor D" is the word ps, and "D + E" is p :: ps.
2. **`ν0` is a parameter, not a field.** The base norm on λ(O_X) is free until M5(d)
   normalizes it by (iv), so it is a parameter of the structure. Then no field is free
   (§(f).3): `word` is determined by `ν0` (`word_eq`), and `N` by `word` (`N_eq_word`).
   The roadmap's `unique : N 0 = N' 0 → N = N'` is `FaltingsLambdaMetric.unique`, for
   metrics with possibly different bases.
3. **`scale` in integrated form.** The field is
   `N (d, r) = exp(−r_w · χgeom) · N (d, 0)`. The roadmap's per-fibre form (ii),
   `N (D + t·F_v) = exp(−[v=w]·t·χgeom D) · N D`, is the theorem `scale_fibre`, stated on
   `(d, r + t·[· = v])`. The carrier λ(O(D + t·F_v)) equals λ(O(D)) only
   propositionally (`D.1 + 0`), while `(d, r + t·[· = v])` has the same carrier
   definitionally, as in `actualRRGreenLambdaNorm_infinite_action`.
4. **Per place.** The structure is for one place w, with that place's `Pw Aw hCw`
   (partition, area density, connectedness). The instance takes the all-place families.
5. Isometry invariance (M5(f), needs A = μ_Ar) and normalization (iv) at K̂ (M5(d)) are,
   as in the roadmap, not part of the structure.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option profiler true
set_option profiler.threshold 500
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct BigOperators

local macro "lambdaLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lambdaFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lambdaHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lambdaHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Transport along a type equation is heterogeneously the identity. -/
theorem faltingsLambda_mpr_heq {α β : Sort _} (h : α = β) (b : β) : HEq (h.mpr b) b := by
  subst h
  rfl

theorem faltingsLambda_congr_heq {α : Sort _} {β : α → Sort _} (f : ∀ a, β a) {a b : α}
    (h : a = b) : HEq (f a) (f b) := by
  subst h
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsLambdaPointTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local notation "Prime" => (lambdaLines% actualRRPrime) C
local notation "Divisor" => (lambdaLines% actualRRDivisor) C
local notation "Tail[" d "," ps "]" => (lambdaLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "ODiv" => (lambdaLines% actualRRDivisorSheaf) C hregular hdim
local notation "χgeom" => actualRRGeometricEuler C hregular hdim

section OnePlace
variable (w : InfinitePlace K)
  (Pw : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (Aw : ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hCw : PreconnectedSpace (ComplexRationalPoint C w.embedding))
local notation "PK" => FiniteSignedNormCore.actualRRNormPacket C w.embedding

run_cmd Lean.logInfo "MARK faltingsLambdaTail_cons"

/-- The two literal sheaf equations of the fold (cheap, by `rfl`). -/
theorem faltingsLambdaTail_cons (d : Prime →₀ ℤ) (p : Prime) (ps : List Prime) :
    Tail[d,p :: ps] = sheafTensor ((lambdaLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
      (Tail[d,ps]) := rfl

theorem faltingsLambdaIntegerPrime_ofNat (p : Prime) (n : ℕ) :
    (lambdaLines% actualRRIntegerPrimeSheaf) C hregular hdim p (Int.ofNat n) =
      (lambdaLines% actualRRPrimePower) C hregular hdim p true n := rfl

theorem faltingsLambdaIntegerPrime_negSucc (p : Prime) (n : ℕ) :
    (lambdaLines% actualRRIntegerPrimeSheaf) C hregular hdim p (Int.negSucc n) =
      (lambdaLines% actualRRPrimePower) C hregular hdim p false (n + 1) := rfl

run_cmd Lean.logInfo "MARK faltingsLambdaPowerTailNorm"

/-- The signed power insertion of a horizontal prime p with integer coefficient z
in front of the word ps: the |z|-fold point insertion `actualRRHorizontalPowerTailNorm`.
Each step transports the previous norm through the actual twist-down / ordered
point-insertion iso, with the Green point metric on the restriction. The carrier is
moved along the literal `rfl` sheaf equation (an explicit cast keeps the elaborator
from unfolding determinant-line instances). -/
def faltingsLambdaPowerTailNorm (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (η : PK (complexLine C w.embedding (Tail[d,ps]))) :
    (z : ℤ) → PK (complexLine C w.embedding
      (sheafTensor ((lambdaLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) (Tail[d,ps])))
  | .ofNat n => (congrArg (fun M => PK (complexLine C w.embedding (sheafTensor M (Tail[d,ps]))))
      (faltingsLambdaIntegerPrime_ofNat C hregular hdim p n)).mpr
      (FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding
        hSmooth Pw Aw hCw hregular hdim p hp true d ps η n)
  | .negSucc n => (congrArg (fun M => PK (complexLine C w.embedding (sheafTensor M (Tail[d,ps]))))
      (faltingsLambdaIntegerPrime_negSucc C hregular hdim p n)).mpr
      (FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding
        hSmooth Pw Aw hCw hregular hdim p hp false d ps η (n + 1))

run_cmd Lean.logInfo "MARK faltingsLambdaSignedPowerNorm"

/-- (iii) for a horizontal prime p in front of the word ps, with its coefficient d_p:
`faltingsLambdaPowerTailNorm` at z = d_p, on the cons carrier Tail[d, p :: ps]. -/
def faltingsLambdaSignedPowerNorm (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (η : PK (complexLine C w.embedding (Tail[d,ps]))) :
    PK (complexLine C w.embedding (Tail[d,p :: ps])) :=
  (congrArg (fun M => PK (complexLine C w.embedding M))
    (faltingsLambdaTail_cons C hregular hdim d p ps)).mpr
    (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw p hp d ps η (d p))


/-- (iii) for a vertical prime p in front of the word ps: the actual vertical cons iso
O(V)_w ≅ O, acting on determinant lines. The body is written exactly as in the built
readback `actualRRFixedVerticalHeadNorm_readback`, so the fold satisfies `insertV` by
that lemma. -/
def faltingsLambdaVerticalTransport (d : Prime →₀ ℤ) (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (ps : List Prime) (t : pointLambda C w.embedding (complexLine C w.embedding (Tail[d,p :: ps]))) :
    pointLambda C w.embedding (complexLine C w.embedding (Tail[d,ps])) :=
  determinantEquiv (baseHom (complexFibreMap C w.embedding))
    ((lambdaHead% actualRRFiniteSheafList_vertical_consPullbackIso)
      C hregular hdim w.embedding d p hp ps) t

theorem faltingsLambdaSignedPowerNorm_heq (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (η : PK (complexLine C w.embedding (Tail[d,ps]))) :
    HEq (faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw p hp d ps η)
      (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw p hp d ps η (d p)) :=
  faltingsLambda_mpr_heq _ _

theorem faltingsLambdaPowerTailNorm_ofNat_heq (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (η : PK (complexLine C w.embedding (Tail[d,ps]))) (n : ℕ) :
    HEq (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw p hp d ps η (Int.ofNat n))
      (FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding
        hSmooth Pw Aw hCw hregular hdim p hp true d ps η n) := by
  rw [faltingsLambdaPowerTailNorm]
  exact faltingsLambda_mpr_heq _ _

theorem faltingsLambdaPowerTailNorm_negSucc_heq (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) (η : PK (complexLine C w.embedding (Tail[d,ps]))) (n : ℕ) :
    HEq (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w Pw Aw hCw p hp d ps η (Int.negSucc n))
      (FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding
        hSmooth Pw Aw hCw hregular hdim p hp false d ps η (n + 1)) := by
  rw [faltingsLambdaPowerTailNorm]
  exact faltingsLambda_mpr_heq _ _

run_cmd Lean.logInfo "MARK FaltingsLambdaMetric"

/-- **d3.** A metric on λ(O(D)) = det RΓ(X_w, O(D)) at the place w, built by
insertion from the base norm `ν0` on λ(O_X), in the FIXED-WORD form (see the
deviation note at the top of the file):
* `word d ps`: a norm on λ(Tail[d, ps]) for every word ps;
* `nil`, `insertH`, `insertV`: axioms (iii) along the cons steps of every word;
* `fixedWord`: the norm on λ(O(D)) is `word` along the fixed word `d.support.toList`;
* `scale`: axiom (ii), integrated over the fibre coefficients.
The insertion axioms are NOT asserted for an arbitrary decomposition D + E at the
level of `N` (word independence, M5(f)). Isometry invariance (M5(f)) and
normalization (iv) (M5(d)) are not part of the structure. -/
structure FaltingsLambdaMetric (ν0 : PK (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf))) where
  word : ∀ (d : Prime →₀ ℤ) (ps : List Prime), PK (complexLine C w.embedding (Tail[d,ps]))
  nil : ∀ d : Prime →₀ ℤ, (word d []).val = ν0.val
  insertH : ∀ (d : Prime →₀ ℤ) (p : Prime) (ps : List Prime) (hp : (C.f p.1).asIdeal = ⊥),
    word d (p :: ps) = faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w Pw Aw hCw
      p hp d ps (word d ps)
  insertV : ∀ (d : Prime →₀ ℤ) (p : Prime) (ps : List Prime) (hp : (C.f p.1).asIdeal ≠ ⊥)
      (t : pointLambda C w.embedding (complexLine C w.embedding (Tail[d,p :: ps]))),
    (word d (p :: ps)).val t =
      (word d ps).val (faltingsLambdaVerticalTransport C hregular hdim w d p hp ps t)
  N : ∀ D : Divisor, pointLambda C w.embedding (complexLine C w.embedding (ODiv D)) → ℝ
  fixedWord : ∀ (d : Prime →₀ ℤ) x, N (d, 0) x = (word d d.support.toList).val x
  scale : ∀ (d : Prime →₀ ℤ) (r : InfinitePlace K → ℝ) x,
    N (d, r) x = Real.exp (-r w * χgeom (d, r)) * N (d, 0) x

namespace FaltingsLambdaMetric
variable {C hregular hdim hSmooth w Pw Aw hCw}

run_cmd Lean.logInfo "MARK word_eq"

/-- The words are determined by the base norm. -/
theorem word_eq {ν0 : PK (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf))}
    (S S' : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0) :
    S.word = S'.word := by
  funext d ps
  induction ps with
  | nil => exact Subtype.ext ((S.nil d).trans (S'.nil d).symm)
  | cons p ps ih =>
      by_cases hp : (C.f p.1).asIdeal = ⊥
      · rw [S.insertH d p ps hp, S'.insertH d p ps hp, ih]
      · exact Subtype.ext (funext fun t => by
          rw [S.insertV d p ps hp t, S'.insertV d p ps hp t, ih])

run_cmd Lean.logInfo "MARK N_eq_word"

/-- `N` is the fixed-word fold, scaled at w. -/
theorem N_eq_word {ν0 : PK (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : Prime →₀ ℤ) (r : InfinitePlace K → ℝ) (x) :
    S.N (d, r) x = Real.exp (-r w * χgeom (d, r)) * (S.word d d.support.toList).val x := by
  rw [S.scale, S.fixedWord]

run_cmd Lean.logInfo "MARK scale_fibre"

/-- The roadmap form of (ii): adding t·F_v multiplies the norm at w by
exp(−[v = w]·t·χgeom). -/
theorem scale_fibre {ν0 : PK (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (d : Prime →₀ ℤ) (r : InfinitePlace K → ℝ) (v : InfinitePlace K) (t : ℝ) (x) :
    S.N (d, fun z => r z + if z = v then t else 0) x =
      Real.exp (-(if w = v then t else 0) * χgeom (d, r)) * S.N (d, r) x := by
  rw [S.scale, S.scale d r]
  have hχ : χgeom (d, fun z => r z + if z = v then t else 0) = χgeom (d, r) := rfl
  rw [hχ, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

run_cmd Lean.logInfo "MARK base_eq"

/-- `N 0` recovers the base norm. -/
theorem base_eq {ν0 ν0' : PK (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (S' : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0')
    (h : ∀ x, S.N 0 x = S'.N 0 x) : ν0 = ν0' := by
  have h1 : ∀ x, (S.word 0 (0 : Prime →₀ ℤ).support.toList).val x =
      (S'.word 0 (0 : Prime →₀ ℤ).support.toList).val x := by
    intro x
    rw [← S.fixedWord, ← S'.fixedWord]
    exact h x
  have key : ∀ l : List Prime, l = [] →
      (∀ x, (S.word 0 l).val x = (S'.word 0 l).val x) → ν0 = ν0' := by
    rintro l rfl hl
    rw [S.nil, S'.nil] at hl
    exact Subtype.ext (funext hl)
  exact key _ (by rw [Finsupp.support_zero, Finset.toList_empty]) h1

run_cmd Lean.logInfo "MARK unique"

/-- **Uniqueness** (roadmap `unique`): two metrics with the same norm on λ(O) at
D = 0 coincide on every λ(O(D)). -/
theorem unique {ν0 ν0' : PK (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf))}
    (S : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0)
    (S' : FaltingsLambdaMetric C hregular hdim hSmooth w Pw Aw hCw ν0')
    (h : ∀ x, S.N 0 x = S'.N 0 x) : S.N = S'.N := by
  obtain rfl := base_eq S S' h
  funext D x
  obtain ⟨d, r⟩ := D
  rw [S.N_eq_word, S'.N_eq_word, word_eq S S']

end FaltingsLambdaMetric
end OnePlace

/-! ### The instance: the fold, for the fixed word -/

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
local notation "fold" w:arg => (lambdaFold% actualRRFiniteSignedNormList) C (NumberField.InfinitePlace.embedding w) hSmooth
  (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w)

run_cmd Lean.logInfo "MARK faltingsLambdaBasePacket"

/-- The base packet of the fold at w. -/
abbrev faltingsLambdaBasePacket (w : InfinitePlace K) :
    FiniteSignedNormCore.actualRRNormPacket C w.embedding
      (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) :=
  ⟨ν0 w, hν0Hom w, hν0Pos w⟩

run_cmd Lean.logInfo "MARK faltingsLambdaFold_nil"

theorem faltingsLambdaFold_nil (w : InfinitePlace K) (d : Prime →₀ ℤ) :
    ((fold w) d []).val = (faltingsLambdaBasePacket C ν0 hν0Hom hν0Pos w).val := rfl

run_cmd Lean.logInfo "MARK faltingsLambdaFold_insertH"

theorem faltingsLambdaFold_insertH (w : InfinitePlace K) (d : Prime →₀ ℤ) (p : Prime)
    (ps : List Prime) (hp : (C.f p.1).asIdeal = ⊥) :
    (fold w) d (p :: ps) = faltingsLambdaSignedPowerNorm C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp d ps ((fold w) d ps) := by
  rw [(lambdaFold% actualRRFiniteSignedNormList.eq_2)]
  dsimp only
  rw [dif_pos hp]
  split
  · rename_i m heq
    refine eq_of_heq ((faltingsLambda_mpr_heq _ _).trans ?_)
    refine HEq.symm ((faltingsLambdaSignedPowerNorm_heq C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp d ps ((fold w) d ps)).trans ?_)
    refine (faltingsLambda_congr_heq (fun z => faltingsLambdaPowerTailNorm C hregular hdim
      hSmooth w (P w) (A w) (hConnected w) p hp d ps ((fold w) d ps) z) heq).trans ?_
    exact faltingsLambdaPowerTailNorm_ofNat_heq C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp d ps ((fold w) d ps) m
  · rename_i m heq
    refine eq_of_heq ((faltingsLambda_mpr_heq _ _).trans ?_)
    refine HEq.symm ((faltingsLambdaSignedPowerNorm_heq C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp d ps ((fold w) d ps)).trans ?_)
    refine (faltingsLambda_congr_heq (fun z => faltingsLambdaPowerTailNorm C hregular hdim
      hSmooth w (P w) (A w) (hConnected w) p hp d ps ((fold w) d ps) z) heq).trans ?_
    exact faltingsLambdaPowerTailNorm_negSucc_heq C hregular hdim hSmooth w (P w) (A w)
      (hConnected w) p hp d ps ((fold w) d ps) m

run_cmd Lean.logInfo "MARK faltingsLambdaFold_insertV"

theorem faltingsLambdaFold_insertV (w : InfinitePlace K) (d : Prime →₀ ℤ) (p : Prime)
    (ps : List Prime) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (t : pointLambda C w.embedding (complexLine C w.embedding (Tail[d,p :: ps]))) :
    ((fold w) d (p :: ps)).val t =
      ((fold w) d ps).val (faltingsLambdaVerticalTransport C hregular hdim w d p hp ps t) :=
  actualRRFixedVerticalHeadNorm_readback C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp w t

run_cmd Lean.logInfo "MARK faltingsLambdaFold_fixedWord"

theorem faltingsLambdaFold_fixedWord (w : InfinitePlace K) (d : Prime →₀ ℤ) (x) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos (d, 0) w x =
      ((fold w) d d.support.toList).val x := by
  show Real.exp (-(0 : InfinitePlace K → ℝ) w * _) * _ = _
  rw [Pi.zero_apply, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rfl

run_cmd Lean.logInfo "MARK faltingsLambdaFold_scale"

theorem faltingsLambdaFold_scale (w : InfinitePlace K) (d : Prime →₀ ℤ)
    (r : InfinitePlace K → ℝ) (x) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos (d, r) w x =
      Real.exp (-r w * χgeom (d, r)) *
        actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos (d, 0) w x := by
  show _ = _ * (Real.exp (-(0 : InfinitePlace K → ℝ) w * _) * _)
  rw [Pi.zero_apply, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rfl

run_cmd Lean.logInfo "MARK faltingsLambdaFoldMetric"

/-- **Instance of d3**: the signed insertion fold for the fixed word, scaled at
infinity: `N = actualRRGreenLambdaNorm`. -/
def faltingsLambdaFoldMetric (w : InfinitePlace K) :
    FaltingsLambdaMetric C hregular hdim hSmooth w (P w) (A w) (hConnected w)
      (faltingsLambdaBasePacket C ν0 hν0Hom hν0Pos w) where
  word := (fold w)
  nil := faltingsLambdaFold_nil C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w
  insertH := faltingsLambdaFold_insertH C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w
  insertV := faltingsLambdaFold_insertV C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w
  N D := actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w
  fixedWord := faltingsLambdaFold_fixedWord C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos w
  scale := faltingsLambdaFold_scale C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w

run_cmd Lean.logInfo "MARK faltingsLambdaFoldMetric_haarChi"

/-- The χ of `faltingsRiemannRoch` is the Haar χ of the d3 instance. -/
theorem faltingsLambdaFoldMetric_haarChi (D : Divisor) :
    actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D =
      (lambdaHaar% originalPointNormHaarChi) C (ODiv D)
        ((lambdaLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
        (fun w => (faltingsLambdaFoldMetric C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos w).N D) := rfl

end ArithCoh.Faltings.RiemannRochConstruction
