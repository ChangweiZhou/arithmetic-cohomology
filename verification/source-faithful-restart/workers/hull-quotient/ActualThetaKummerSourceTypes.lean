import ActualHolomorphicPrimeStrip
import ActualNonarchPrimeStrip
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Minimal genuine source types for the accepted étale-theta/Kummer inputs

EtTh§1pp10-19; IUTII4.6,4.10; III3.11. All group/field carriers below are
existing ORIGINAL arithmetic objects. An arithmetic projection is pinned
by a genuine constant-field embedding and its action on EVERY lifted
function-field Galois automorphism. It is not an arbitrary hom to GK.
The tempered projection is then CONSTRUCTED via the existing comparison.

The graph character and theta classes must be supplied JOINTLY by the
exact accepted source theorem; defining their containers does not prove
canonical source existence/identification. No final interpretation,
containment, q-degree approximation, SHE or comparison is an input.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaKummerSourceTypes
open NumberField CategoryTheory Iut.Frobenioid Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (w : Index h27 D)

/-- The ORIGINAL local arithmetic tempered group, with its actual topology. -/
def PiX : Type u := temperedGroup h27 D w
instance piXGroup : Group (PiX h27 D w) :=
  inferInstanceAs (Group (temperedGroup h27 D w))
instance piXTopology : TopologicalSpace (PiX h27 D w) :=
  inferInstanceAs (TopologicalSpace (temperedGroup h27 D w))

/-- The same actual étale group, with its existing operations retained explicitly. -/
def PiEtale : Type u := etaleGroup h27 D w
instance piEtaleGroup : Group (PiEtale h27 D w) :=
  inferInstanceAs (Group (etaleGroup h27 D w))
instance piEtaleTopology : TopologicalSpace (PiEtale h27 D w) :=
  inferInstanceAs (TopologicalSpace (etaleGroup h27 D w))
/-- The ORIGINAL actual local field-Galois group in its retained completion realization. -/
def GK : Type := PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
  (ActualNonarchPrimeStrip.localField D w)
instance gkGroup : Group (GK h27 D w) :=
  inferInstanceAs (Group (PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
    (ActualNonarchPrimeStrip.localField D w)))
instance gkTopology : TopologicalSpace (GK h27 D w) :=
  inferInstanceAs (TopologicalSpace (PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
    (ActualNonarchPrimeStrip.localField D w)))
/-- Actual arithmetic Galois automorphism, made explicit to retain native coercions. -/
def galoisAction (σ : GK h27 D w) :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) ≃ₐ[
      ActualNonarchPrimeStrip.localField D w]
      PadicAlgCl (ActualNonarchPrimeStrip.prime D w) := σ

/-- Genuine function-field algebraic closure for the same original localized curve. -/
abbrev FunctionClosure := Genuine.Ω (localCurve h27 D w).E
/-- Actual prequotient curve Galois group, before dividing by curve inertia. -/
abbrev CurveGalois := Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
  (localCurve h27 D w).M (localCurve h27 D w).pm

/-- Actual quotient map to the original unramified arithmetic étale group. -/
def curveQuotient : CurveGalois h27 D w →* PiEtale h27 D w :=
  QuotientGroup.mk' _

/-- Existing genuine tempered-to-étale comparison, on the SAME localized curve. -/
def tempToEtale : PiX h27 D w →* PiEtale h27 D w :=
  (temperedTheory (genuineEtaleData h27)).tempToEtale (localCurve h27 D w)

theorem tempToEtale_continuous : Continuous (tempToEtale h27 D w) :=
  (temperedTheory (genuineEtaleData h27)).tempToEtale_continuous (localCurve h27 D w)

set_option maxHeartbeats 1000000 in
/-- The actual base-completion inclusion into the genuine function-field closure. -/
def functionFieldBase : Iut.completionAt D.Kt (D.V.sectFin w) →+* FunctionClosure h27 D w :=
  algebraMap (Iut.localCompletion (D.V.sectFin w)) (FunctionClosure h27 D w)

/-- Literal native-completion compatibility of a genuine constant-field embedding. -/
def PreservesNativeConstants
    (c : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* FunctionClosure h27 D w) : Prop :=
  ∀ x : Iut.completionAt D.Kt (D.V.sectFin w),
    c (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x) =
      functionFieldBase h27 D w x

/-- Actual action of a prequotient curve Galois automorphism on its function field. -/
def curveAction (σ : CurveGalois h27 D w) (x : FunctionClosure h27 D w) :
    FunctionClosure h27 D w := σ.1 x

/-- The exact restriction-to-constants identity, stated before the bundled source input. -/
def IsConstantRestriction
    (c : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* FunctionClosure h27 D w)
    (r : PiEtale h27 D w →* GK h27 D w) : Prop :=
  ∀ (σ : CurveGalois h27 D w) (a : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)),
    c (galoisAction h27 D w (r (curveQuotient h27 D w σ)) a) = curveAction h27 D w σ (c a)

/-- Accepted standard arithmetic exact-sequence data, pinned as actual restriction.
Existence is not asserted. Sigma packaging avoids re-elaborating huge original group instances. -/
def ArithmeticProjection :=
  Σ c : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* FunctionClosure h27 D w,
    {r : PiEtale h27 D w →* GK h27 D w //
      PreservesNativeConstants h27 D w c ∧ Continuous r ∧
        Function.Surjective r ∧ Function.Surjective (r.comp (tempToEtale h27 D w)) ∧
        IsConstantRestriction h27 D w c r}

/-- The retained genuine constant-field embedding. -/
def ArithmeticProjection.constants (A : ArithmeticProjection h27 D w) := A.1
/-- The retained actual arithmetic quotient. -/
def ArithmeticProjection.etaleProjection (A : ArithmeticProjection h27 D w) := A.2.1
/-- The original quotient is continuous. -/
theorem ArithmeticProjection.continuous_etale (A : ArithmeticProjection h27 D w) :
    Continuous (A.etaleProjection h27 D w) := A.2.2.2.1
/-- Every actual function-field lift acts on constants by the retained arithmetic quotient. -/
theorem ArithmeticProjection.restriction (A : ArithmeticProjection h27 D w) :
    IsConstantRestriction h27 D w (A.constants h27 D w) (A.etaleProjection h27 D w) :=
  A.2.2.2.2.2.2
/-- The same original native completion embedding is retained. -/
theorem ArithmeticProjection.constants_base (A : ArithmeticProjection h27 D w) :
    PreservesNativeConstants h27 D w (A.constants h27 D w) := A.2.2.1

/-- Exact surjectivity of the actual arithmetic étale quotient, as part of the upstream sequence. -/
theorem ArithmeticProjection.surjective_etale (A : ArithmeticProjection h27 D w) :
    Function.Surjective (A.etaleProjection h27 D w) := A.2.2.2.2.1

/-- The genuine arithmetic tempered projection is constructed, not chosen independently. -/
def arithmetic (A : ArithmeticProjection h27 D w) : PiX h27 D w →* GK h27 D w :=
  (A.etaleProjection h27 D w).comp (tempToEtale h27 D w)

theorem arithmetic_continuous (A : ArithmeticProjection h27 D w) :
    Continuous (arithmetic h27 D w A) :=
  (A.continuous_etale h27 D w).comp (tempToEtale_continuous h27 D w)

/-- Exact arithmetic surjectivity on the original tempered group, retained from the upstream sequence. -/
theorem arithmetic_surjective (A : ArithmeticProjection h27 D w) :
    Function.Surjective (arithmetic h27 D w A) := A.2.2.2.2.2.1

set_option maxHeartbeats 1000000 in
/-- Source graph-cover character on the ORIGINAL group. The exact EtTh input must identify
this with its canonical cusp/orientation-marked character; arbitrary data is not that theorem. -/
structure GraphCharacter where
  bad : w ∈ D.VBad
  character : PiX h27 D w →* Multiplicative ℤ
  continuous_character : Continuous character
  surjective_character : Function.Surjective character

/-- Actual graph-cover subgroup, not an anonymous replacement group. -/
abbrev PiY (C : GraphCharacter h27 D w) := C.character.ker

/-- The actual graph kernel is open in the genuine original tempered group. -/
theorem graph_kernel_open (C : GraphCharacter h27 D w) :
    IsOpen (C.character.ker : Set (PiX h27 D w)) := by
  exact C.continuous_character.isOpen_preimage {1} (isOpen_discrete _)

/-- The real graph cover is an object of the full connected-cover category. -/
def graphCover (C : GraphCharacter h27 D w) : OrbitObj (PiX h27 D w) :=
  ⟨C.character.ker,graph_kernel_open h27 D w C⟩

/-- Source countability is proved from the true quotient; no cover arrows are discarded. -/
theorem graphCover_countable (C : GraphCharacter h27 D w) :
    Countable ((PiX h27 D w) ⧸ C.character.ker) :=
  (QuotientGroup.quotientKerEquivOfSurjective C.character
      C.surjective_character).injective.countable

/-- The SAME actual kernel cover in the source connected countable tempered-cover category. -/
def graphCountableCover (C : GraphCharacter h27 D w) : CountableCovers (PiX h27 D w) :=
  ⟨graphCover h27 D w C,graphCover_countable h27 D w C⟩

/-- The source's ACTUAL co-free condition (EtTh§0p7): open normal subgroup with free quotient. -/
def CoFree (H : Subgroup (PiX h27 D w)) [H.Normal] : Prop :=
  IsOpen (H : Set (PiX h27 D w)) ∧ IsFreeGroup ((PiX h27 D w) ⧸ H)

/-- The canonical graph kernel is the source MINIMAL co-free subgroup.
This is an exact group-theoretic source identification, beyond an arbitrary character container;
existence is the separately accepted EtTh source input, not proved by this definition. -/
def IsCanonicalGraph (C : GraphCharacter h27 D w) : Prop :=
  CoFree h27 D w C.character.ker ∧
    ∀ (H : Subgroup (PiX h27 D w)) [H.Normal], CoFree h27 D w H → C.character.ker ≤ H

/-- The source marking pins the actual graph kernel uniquely; only its orientation may vary. -/
theorem canonicalGraph_kernel_unique (C C' : GraphCharacter h27 D w)
    (hC : IsCanonicalGraph h27 D w C) (hC' : IsCanonicalGraph h27 D w C') :
    C.character.ker = C'.character.ker :=
  le_antisymm (hC.2 _ hC'.1) (hC'.2 _ hC.1)

/-- ACTUAL coefficient group for EtTh1.3; use m=2N to retain the half-denominator. -/
abbrev Mu (m : ℕ) := rootsOfUnity m (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))

/-- True field-Galois action on the actual roots of unity, before any quotient. -/
def galoisMu (m : ℕ) (σ : GK h27 D w) : Mu h27 D w m →* Mu h27 D w m where
  toFun a := ⟨Units.map (galoisAction h27 D w σ).toMonoidHom a.1, by
    rw [mem_rootsOfUnity,← map_pow,a.2,map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

set_option maxHeartbeats 1000000 in
/-- Standard continuous actual multiplicative1-cocycles on the SAME original graph kernel.
The group action is the pinned original arithmetic projection; it is not an arbitrary action. -/
structure ContinuousMuCocycle (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) where
  value : PiY h27 D w C → Mu h27 D w m
  continuous_value : Continuous value
  cocycle : ∀ g h, value (g*h) =
    galoisMu h27 D w m (arithmetic h27 D w A g.1) (value h) * value g

/-- Actual change-of-trivialization relation in H¹; coefficients remain genuine roots of unity. -/
def CoboundaryEquivalent (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    (c d : ContinuousMuCocycle h27 D w A C m) : Prop :=
  ∃ a : Mu h27 D w m, ∀ g,
    d.value g = galoisMu h27 D w m (arithmetic h27 D w A g.1) a / a * c.value g

/-- A trivialization is equivalent to itself by the actual coefficient1. -/
theorem coboundary_refl (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    (c : ContinuousMuCocycle h27 D w A C m) :
    CoboundaryEquivalent h27 D w A C m c c := by
  exact ⟨1,fun g => by simp⟩

/-- Inverting the actual coefficient reverses a coboundary change. -/
theorem coboundary_symm (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    {c d : ContinuousMuCocycle h27 D w A C m}
    (h : CoboundaryEquivalent h27 D w A C m c d) :
    CoboundaryEquivalent h27 D w A C m d c := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a⁻¹,fun g => ?_⟩
  rw [ha g,map_inv]
  simp only [div_eq_mul_inv,inv_inv]
  symm
  calc
    _ = ((galoisMu h27 D w m (arithmetic h27 D w A g.1) a)⁻¹ *
        galoisMu h27 D w m (arithmetic h27 D w A g.1) a) * (a*a⁻¹) * c.value g := by ac_rfl
    _ = c.value g := by simp

/-- Multiplying the actual coefficients composes the true coboundary relation. -/
theorem coboundary_trans (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    {c d e : ContinuousMuCocycle h27 D w A C m}
    (h : CoboundaryEquivalent h27 D w A C m c d)
    (k : CoboundaryEquivalent h27 D w A C m d e) :
    CoboundaryEquivalent h27 D w A C m c e := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a*b,fun g => ?_⟩
  rw [hb g,ha g,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

/-- The actual continuousH¹ set, as a quotient by actual coefficient coboundaries. -/
def cocycleSetoid (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) :
    Setoid (ContinuousMuCocycle h27 D w A C m) where
  r := CoboundaryEquivalent h27 D w A C m
  iseqv := ⟨coboundary_refl h27 D w A C m,
    coboundary_symm h27 D w A C m,coboundary_trans h27 D w A C m⟩

/-- Genuine continuous cohomology classes with actual μ_m coefficients.
This is a standard class carrier; it does not manufacture the sourceηΘ class. -/
def ContinuousH1 (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) := Quotient (cocycleSetoid h27 D w A C m)

/-- The actual coefficient reduction μ_(mk)→μ_m is the k-th power map. -/
def muPower (m k : ℕ) : Mu h27 D w (m*k) →* Mu h27 D w m where
  toFun a := ⟨a.1^k, by
    rw [mem_rootsOfUnity,← pow_mul,Nat.mul_comm k m]
    exact a.2⟩
  map_one' := by apply Subtype.ext; exact one_pow k
  map_mul' a b := by apply Subtype.ext; exact mul_pow _ _ _

/-- Coefficient reduction is continuous in the ACTUAL root topology. -/
theorem muPower_continuous (m k : ℕ) : Continuous (muPower h27 D w m k) :=
  (continuous_subtype_val.pow k).subtype_mk _

/-- Every actual field-Galois automorphism commutes with coefficient reduction. -/
theorem muPower_galois (m k : ℕ) (σ : GK h27 D w) (a : Mu h27 D w (m*k)) :
    muPower h27 D w m k (galoisMu h27 D w (m*k) σ a) =
      galoisMu h27 D w m σ (muPower h27 D w m k a) := by
  apply Subtype.ext
  exact (map_pow (Units.map (galoisAction h27 D w σ).toMonoidHom) a.1 k).symm

/-- The actual N-divisibility map on continuous cocycles, on the SAME graph kernel. -/
def cocyclePower (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m k : ℕ) (c : ContinuousMuCocycle h27 D w A C (m*k)) :
    ContinuousMuCocycle h27 D w A C m where
  value g := muPower h27 D w m k (c.value g)
  continuous_value := (muPower_continuous h27 D w m k).comp c.continuous_value
  cocycle g h := by
    change muPower h27 D w m k (c.value (g*h)) = _
    rw [c.cocycle,map_mul,muPower_galois]

/-- True coefficient changes preserve ACTUAL changes of trivialization. -/
theorem cocyclePower_coboundary (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m k : ℕ)
    {c d : ContinuousMuCocycle h27 D w A C (m*k)}
    (h : CoboundaryEquivalent h27 D w A C (m*k) c d) :
    CoboundaryEquivalent h27 D w A C m (cocyclePower h27 D w A C m k c)
      (cocyclePower h27 D w A C m k d) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨muPower h27 D w m k a,fun g => ?_⟩
  change muPower h27 D w m k (d.value g) = _
  rw [ha g,map_mul,map_div,muPower_galois]
  rfl

/-- The genuine continuous-H¹ coefficient map is well-defined, without choosing representatives. -/
def h1Power (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m k : ℕ) : ContinuousH1 h27 D w A C (m*k) → ContinuousH1 h27 D w A C m :=
  Quotient.map (cocyclePower h27 D w A C m k)
    (fun _ _ h => cocyclePower_coboundary h27 D w A C m k h)

/-- Exact genuine cusp condition: native constants are units and the actual curve coordinate is∞. -/
def IsCuspRing (V : ValuationSubring (FunctionClosure h27 D w)) : Prop :=
  (∀ x : Iut.completionAt D.Kt (D.V.sectFin w), x ≠ 0 →
    functionFieldBase h27 D w x ∈ V ∧ functionFieldBase h27 D w x⁻¹ ∈ V) ∧
  V.valuation (Genuine.xG (localCurve h27 D w).E)⁻¹ < 1

/-- A genuine cusp prolongation of the ORIGINAL curve function field.
Its existence and source cusp-label identification are accepted upstream inputs if used. -/
def CuspProlongation :=
  {V : ValuationSubring (FunctionClosure h27 D w) // IsCuspRing h27 D w V}

/-- The actual prequotient decomposition group is the valuation-ring stabilizer. -/
def cuspDecomposition (V : CuspProlongation h27 D w) : Subgroup (CurveGalois h27 D w) where
  carrier := {σ | ∀ x : FunctionClosure h27 D w,
    curveAction h27 D w σ x ∈ V.1 ↔ x ∈ V.1}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    exact (hσ (curveAction h27 D w τ x)).trans (hτ x)
  inv_mem' := by
    intro σ hσ x
    have hcancel : curveAction h27 D w σ (curveAction h27 D w σ⁻¹ x) = x := by
      change curveAction h27 D w (σ*σ⁻¹) x = x
      rw [mul_inv_cancel]
      rfl
    simpa only [hcancel] using (hσ (curveAction h27 D w σ⁻¹ x)).symm

/-- The genuine cuspidal decomposition subgroup in the ORIGINAL étale quotient. -/
def cuspEtaleDecomposition (V : CuspProlongation h27 D w) : Subgroup (PiEtale h27 D w) :=
  (cuspDecomposition h27 D w V).map (curveQuotient h27 D w)

/-- The SAME actual cusp subgroup on the original tempered group, by the actual comparison. -/
def cuspTemperedDecomposition (V : CuspProlongation h27 D w) : Subgroup (PiX h27 D w) :=
  (cuspEtaleDecomposition h27 D w V).comap (tempToEtale h27 D w)

/-- The SAME original pointed affine orbifold presentation used to construct PiX. -/
abbrev nativeAffine := (localCurve h27 D w).temperedPresentation.1

/-- Genuine native rational points of the ORIGINAL coordinate ring, with exact base identity.
This is a standard geometric-point carrier; it does not identify the source pointμ−. -/
def RationalEvaluationPoint :=
  {e : (nativeAffine h27 D w).R →+* Iut.completionAt D.Kt (D.V.sectFin w) //
    ∀ x : Iut.completionAt D.Kt (D.V.sectFin w),
      e (algebraMap (Iut.localCompletion (D.V.sectFin w)) (nativeAffine h27 D w).R x) = x}

/-- Native Qp structure already used by completionEmbedding, made locally explicit. -/
local instance nativePadicAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (Iut.completionAt D.Kt (D.V.sectFin w)) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- The actual geometric evaluation into the original p-adic algebraic closure. -/
def evaluationEmbedding (e : RationalEvaluationPoint h27 D w) :
    (nativeAffine h27 D w).R →+* PadicAlgCl (ActualNonarchPrimeStrip.prime D w) :=
  (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom.comp e.1

/-- Every geometric evaluation retains the original base-completion map literally. -/
theorem evaluationEmbedding_base (e : RationalEvaluationPoint h27 D w)
    (x : Iut.completionAt D.Kt (D.V.sectFin w)) :
    evaluationEmbedding h27 D w e
      (algebraMap (Iut.localCompletion (D.V.sectFin w)) (nativeAffine h27 D w).R x) =
        completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x := by
  change completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) (e.1 _) = _
  rw [e.2 x]

/-- The actual finite-étale fiber functor at that SAME native point, on every genuine cover.
Only the universe of the target varies from the library etaleFibre; the actual algebra-hom fibers
and ALL cover morphisms are retained. No arbitrary torsor or evaluation rule is inserted. -/
def evaluationFibre (e : RationalEvaluationPoint h27 D w) :
    Pi1.Orbifold.EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A ⥤ Type u := by
  letI : Algebra (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    (evaluationEmbedding h27 D w e).toAlgebra
  exact {
    obj X := X.B →ₐ[(nativeAffine h27 D w).R] PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
    map φ := TypeCat.ofHom fun t => t.comp φ.f
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- The actual native GK fixes the chosen point's entire base-coordinate image. -/
theorem evaluationEmbedding_galois (e : RationalEvaluationPoint h27 D w)
    (σ : GK h27 D w) (r : (nativeAffine h27 D w).R) :
    galoisAction h27 D w σ (evaluationEmbedding h27 D w e r) =
      evaluationEmbedding h27 D w e r := by
  exact (galoisAction h27 D w σ).commutes
    (completionImageEquiv (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) (e.1 r))

/-- Actual Galois evaluation on every geometric cover fiber, by composition on field values. -/
def evaluationGaloisMap (e : RationalEvaluationPoint h27 D w)
    (σ : GK h27 D w)
    (X : Pi1.Orbifold.EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A) :
    (evaluationFibre h27 D w e).obj X → (evaluationFibre h27 D w e).obj X := by
  letI : Algebra (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    (evaluationEmbedding h27 D w e).toAlgebra
  change (X.B →ₐ[(nativeAffine h27 D w).R] PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) →
    (X.B →ₐ[(nativeAffine h27 D w).R] PadicAlgCl (ActualNonarchPrimeStrip.prime D w))
  intro t
  exact {
    toRingHom := (galoisAction h27 D w σ).toRingHom.comp t.toRingHom
    commutes' r := by
      change galoisAction h27 D w σ (t (algebraMap (nativeAffine h27 D w).R X.B r)) =
        evaluationEmbedding h27 D w e r
      rw [t.commutes]
      exact evaluationEmbedding_galois h27 D w e σ r }

/-- Literal evaluation of an actual geometric-fiber algebra homomorphism. -/
def evaluationValue (e : RationalEvaluationPoint h27 D w)
    (X : Pi1.Orbifold.EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A)
    (t : (evaluationFibre h27 D w e).obj X) (x : X.B) :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) := by
  letI : Algebra (nativeAffine h27 D w).R
      (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
    (evaluationEmbedding h27 D w e).toAlgebra
  exact (show X.B →ₐ[(nativeAffine h27 D w).R]
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) from t) x

/-- This is evaluation on actual algebraic values, not an independently specified map. -/
theorem evaluationGaloisMap_apply (e : RationalEvaluationPoint h27 D w)
    (σ : GK h27 D w)
    (X : Pi1.Orbifold.EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A)
    (t : (evaluationFibre h27 D w e).obj X) (x : X.B) :
    evaluationValue h27 D w e X (evaluationGaloisMap h27 D w e σ X t) x =
      galoisAction h27 D w σ (evaluationValue h27 D w e X t x) := rfl

/-- The SAME true GK evaluation action is natural for EVERY genuine cover map. -/
theorem evaluationGaloisMap_natural (e : RationalEvaluationPoint h27 D w)
    (σ : GK h27 D w)
    {X Y : Pi1.Orbifold.EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A}
    (φ : X ⟶ Y) (t : (evaluationFibre h27 D w e).obj X) :
    evaluationGaloisMap h27 D w e σ Y ((evaluationFibre h27 D w e).map φ t) =
      (evaluationFibre h27 D w e).map φ (evaluationGaloisMap h27 D w e σ X t) := rfl

end Iut.SourceFaithful.ActualThetaKummerSourceTypes

-- Declaration-local audit of the newly implemented actual source types.
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.PiX
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.piXGroup
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.piXTopology
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.PiEtale
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.piEtaleGroup
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.piEtaleTopology
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.GK
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.gkGroup
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.gkTopology
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.galoisAction
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.FunctionClosure
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.CurveGalois
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.curveQuotient
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.tempToEtale
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.tempToEtale_continuous
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.functionFieldBase
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.PreservesNativeConstants
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.curveAction
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.IsConstantRestriction
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.constants
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.etaleProjection
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.continuous_etale
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.restriction
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.constants_base
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ArithmeticProjection.surjective_etale
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.arithmetic
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.arithmetic_continuous
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.arithmetic_surjective
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.GraphCharacter
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.PiY
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.graph_kernel_open
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.graphCover
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.graphCover_countable
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.graphCountableCover
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.CoFree
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.IsCanonicalGraph
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.canonicalGraph_kernel_unique
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.Mu
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.galoisMu
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ContinuousMuCocycle
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.CoboundaryEquivalent
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.coboundary_refl
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.coboundary_symm
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.coboundary_trans
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cocycleSetoid
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.ContinuousH1
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.muPower
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.muPower_continuous
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.muPower_galois
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cocyclePower
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cocyclePower_coboundary
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.h1Power
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.IsCuspRing
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.CuspProlongation
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cuspDecomposition
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cuspEtaleDecomposition
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.cuspTemperedDecomposition
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.nativeAffine
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.RationalEvaluationPoint
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.nativePadicAlgebra
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationEmbedding
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationEmbedding_base
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationFibre
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationEmbedding_galois
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationGaloisMap
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationValue
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationGaloisMap_apply
#print axioms Iut.SourceFaithful.ActualThetaKummerSourceTypes.evaluationGaloisMap_natural
