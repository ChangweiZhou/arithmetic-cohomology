import FaltingsArakelovPrincipalNormFormulaLocal

/-! # M5b: the finite norm formula, and M5b with only Poincaré–Lelong and the balance left

* **`arakelovPrincipalFiniteNormFormula_holds`**: the named Prop `ArakelovPrincipalFiniteNormFormula`
  (rr/FaltingsArakelovAlgebraicMeromorphicDim.lean) holds for every `f`:
  `Σ_q ord_q(f) (p,q)_fin = − log ∏_{v finite} ‖N_{L/K}(f|_p)‖_v`.
  Proof: write `f|_p = a/b` in `A = Γ(E_p, O)` (`normCoordinate_isFractionRing`); the right side
  is `log #(A/(a)) − log #(A/(b))` (`log_card_quot_sub_eq_neg_log_finiteMass_norm_div`), a sum of
  local lengths over closed points (`log_card_eq_sum_localLength`); the local identity
  `normFormula_local` and a swap of the two summations give the left side.
* `arakelovPrincipalFiniteProduct_holds`.
* **`arakelovPrincipal_pair_eq_zero_of_logAbsCurrent`**: M5b, `(div f, D) = 0`, from
  `ArakelovPrincipalLogAbsCurrent` and the in-support balance `hS` only.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus

namespace ArithCoh.Faltings.RR

section Local
open CategoryTheory.Limits ArithCoh.DRR.Divisor ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean ArithCoh.Deligne.FRR
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)

attribute [local instance] coordinateAlgebra
local notation "Ep" => RR.horizontalCartier C hregular hdim p hp

theorem normLocalLength_congr {A : Type*} [CommRing A] {I J : Ideal A} [I.IsPrime] [J.IsPrime]
    (h : I = J) (N : Type*) [AddCommGroup N] [Module A N] : localLength I N = localLength J N := by
  subst h; rfl

/-- **The finite norm formula at one horizontal prime.** -/
theorem normFormula_at (f : C.X.functionFieldˣ)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (Ep)
    ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
        ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
          actualRRDistinctPrimeFiniteIntersection C hdim p q.1 (fun h => hpf (h ▸ q.2)) =
      -Real.log (ArithCoh.Faltings.Calculus.principalFiniteMass (Algebra.norm K
        (arakelovPrimeRestriction C (Ep) (f : C.X.functionField)))) := by
  letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (Ep)
  letI := normCoordinateAlgebra C (Ep)
  haveI := normCoordinate_isFractionRing C (Ep)
  haveI := normCoordinate_finite_int C (Ep)
  haveI := normCoordinate_free_int C (Ep)
  have hr0 := arakelovPrimeRestriction_ne_zero C hregular hdim f p hp hpf
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ((Ep).D, ⊤))
    (arakelovPrimeRestriction C (Ep) (f : C.X.functionField))
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hr0
    rw [← hab, map_zero, zero_div]
  have hfinQ : ∀ c : Γ((Ep).D, ⊤), c ≠ 0 → Finite (Γ((Ep).D, ⊤) ⧸ Ideal.span {c}) := fun c hc =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hfl : ∀ c : Γ((Ep).D, ⊤), c ≠ 0 →
      IsFiniteLength Γ((Ep).D, ⊤) (Γ((Ep).D, ⊤) ⧸ Ideal.span {c}) := fun c hc => by
    haveI := hfinQ c hc
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩
  -- the right side as a sum of local lengths
  change _ = -Real.log (∏ᶠ w : FinitePlace K, w (Algebra.norm K
    (arakelovPrimeRestriction C (Ep) (f : C.X.functionField))))
  rw [← hab, ← log_card_quot_sub_eq_neg_log_finiteMass_norm_div
    (primeHorizontalGenericField C (Ep)) K a b ha0 hb0]
  -- points
  set hA := isAffineOpen_top (Ep).D with hhA
  let ym : MaximalSpectrum Γ((Ep).D, ⊤) → (Ep).D := fun m => hA.fromSpec ⟨m.asIdeal, m.isMaximal.isPrime⟩
  let xm : MaximalSpectrum Γ((Ep).D, ⊤) → C.X := fun m => (Ep).ι (ym m)
  have hprim : ∀ m, (hA.primeIdealOf ⟨ym m, trivial⟩).asIdeal = m.asIdeal := fun m =>
    congrArg PrimeSpectrum.asIdeal
      (ArithCoh.Faltings.CanonicalCartier.frrCanonical_primeIdealOf_fromSpec hA _)
  have hxinj : Function.Injective xm := by
    intro m m' h
    have h1 := (Ep).ι.isClosedEmbedding.injective h
    have h2 := hA.fromSpec.isOpenEmbedding.injective h1
    exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h2)
  let T : Finset C.X := (actualRRFiniteOrdDivisor C hregular f).support.attach.biUnion
    (fun q => distinctPrimeMeetingSupport C hdim p q.1 (fun h => hpf (h ▸ q.2)))
  haveI := hfinQ (a * b) (mul_ne_zero ha0 hb0)
  let s : Finset (MaximalSpectrum Γ((Ep).D, ⊤)) :=
    (normFormula_maximal_superset_finite (Ideal.span {a * b})).toFinset ∪
      T.preimage xm hxinj.injOn
  have hoff : ∀ c : Γ((Ep).D, ⊤), c ∣ a * b → ∀ m ∉ s,
      localLength m.asIdeal (Γ((Ep).D, ⊤) ⧸ Ideal.span {c}) = 0 := by
    intro c hc m hm
    apply normFormula_localLength_eq_zero_of_not_mem
    intro hcm
    apply hm
    apply Finset.mem_union_left
    rw [Set.Finite.mem_toFinset]
    change Ideal.span {a * b} ≤ m.asIdeal
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨d, hd⟩ := hc
    rw [hd]
    exact m.asIdeal.mul_mem_right d hcm
  haveI := hfinQ a ha0
  haveI := hfinQ b hb0
  rw [log_card_eq_sum_localLength s _ (hfl a ha0) (hoff a (dvd_mul_right a b)),
    log_card_eq_sum_localLength s _ (hfl b hb0) (hoff b (dvd_mul_left b a)),
    ← Finset.sum_sub_distrib]
  have hmeet : ∀ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
      distinctPrimeMeetingSupport C hdim p q.1 (fun h => hpf (h ▸ q.2)) =
        (s.filter (fun m => xm m ∈ closure ({q.1.1} : Set C.X))).image xm := by
    intro q hq
    ext x
    rw [distinctPrimeMeetingSupport_mem_iff, Finset.mem_image]
    constructor
    · rintro ⟨hxp, hxq⟩
      rw [← RR.primeImmersion_range C p] at hxp
      obtain ⟨y, rfl⟩ := hxp
      have hqp : q.1 ≠ p := fun h => hpf (h ▸ q.2)
      have hmax := normPoint_isMaximal C hregular hdim p hp y q.1 hqp
        (specializes_iff_mem_closure.mpr hxq)
      let m : MaximalSpectrum Γ((Ep).D, ⊤) := ⟨(hA.primeIdealOf ⟨y, trivial⟩).asIdeal, hmax⟩
      have hym : ym m = y := hA.fromSpec_primeIdealOf ⟨y, trivial⟩
      have hxm : xm m = (Ep).ι y := by
        change (Ep).ι (ym m) = _
        rw [hym]
      refine ⟨m, Finset.mem_filter.mpr ⟨?_, ?_⟩, hxm⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_preimage, hxm]
        refine Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩
        rw [distinctPrimeMeetingSupport_mem_iff]
        exact ⟨by rw [← RR.primeImmersion_range C p]; exact ⟨y, rfl⟩, hxq⟩
      · rw [hxm]; exact hxq
    · rintro ⟨m, hm, rfl⟩
      exact ⟨by rw [← RR.primeImmersion_range C p]; exact ⟨_, rfl⟩, (Finset.mem_filter.mp hm).2⟩
  have hloc : ∀ m ∈ s,
      ((localLength m.asIdeal (Γ((Ep).D, ⊤) ⧸ Ideal.span {a})).toNat : ℝ) *
          Real.log (Nat.card (Γ((Ep).D, ⊤) ⧸ m.asIdeal) : ℝ) -
        ((localLength m.asIdeal (Γ((Ep).D, ⊤) ⧸ Ideal.span {b})).toNat : ℝ) *
          Real.log (Nat.card (Γ((Ep).D, ⊤) ⧸ m.asIdeal) : ℝ) =
      ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
        if xm m ∈ closure ({q.1.1} : Set C.X) then
          ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
            (((Module.length (C.X.presheaf.stalk (xm m))
              (C.X.presheaf.stalk (xm m) ⧸
                (primeIdealAt C p (xm m) ⊔ primeIdealAt C q.1 (xm m)))).toNat : ℝ) *
              Real.log (ArithCoh.Faltings.Calculus.surfacePointResidueCard C.X (xm m) : ℝ))
        else 0 := by
    intro m _
    haveI hmax : (hA.primeIdealOf ⟨ym m, trivial⟩).asIdeal.IsMaximal := by
      rw [hprim m]; exact m.isMaximal
    have h := normFormula_local C hregular hdim p hp f hpf (ym m) hmax a b ha0 hb0 hab.symm
    rw [normLocalLength_congr (hprim m), normLocalLength_congr (hprim m)] at h
    have hcard := normResidueCard C (Ep) (ym m)
    rw [hprim m] at hcard
    rw [hcard, ← sub_mul]
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    rw [h', Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs
    · ring
    · rfl
  calc _ = ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
        ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
          ∑ m ∈ s.filter (fun m => xm m ∈ closure ({q.1.1} : Set C.X)),
            (((Module.length (C.X.presheaf.stalk (xm m))
              (C.X.presheaf.stalk (xm m) ⧸
                (primeIdealAt C p (xm m) ⊔ primeIdealAt C q.1 (xm m)))).toNat : ℝ) *
              Real.log (ArithCoh.Faltings.Calculus.surfacePointResidueCard C.X (xm m) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [distinctPrimeFiniteIntersection_eq, hmeet q hq, Finset.sum_image hxinj.injOn]
    _ = ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach, ∑ m ∈ s,
        if xm m ∈ closure ({q.1.1} : Set C.X) then
          ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
            (((Module.length (C.X.presheaf.stalk (xm m))
              (C.X.presheaf.stalk (xm m) ⧸
                (primeIdealAt C p (xm m) ⊔ primeIdealAt C q.1 (xm m)))).toNat : ℝ) *
              Real.log (ArithCoh.Faltings.Calculus.surfacePointResidueCard C.X (xm m) : ℝ))
        else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun m hm => (hloc m hm).symm)

end Local

/-! ### `ArakelovPrincipalFiniteNormFormula` and M5b -/

section Final
open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **`ArakelovPrincipalFiniteNormFormula` holds** for every `f`. -/
theorem arakelovPrincipalFiniteNormFormula_holds (f : C.X.functionFieldˣ) :
    ArakelovPrincipalFiniteNormFormula C hregular hdim f :=
  fun p hp hpf => normFormula_at C hregular hdim p hp f hpf

/-- **`ArakelovPrincipalFiniteProduct` holds** for every `f`. -/
theorem arakelovPrincipalFiniteProduct_holds (f : C.X.functionFieldˣ) :
    ArakelovPrincipalFiniteProduct C hregular hdim f :=
  arakelovPrincipalFiniteProduct_of_normFormula C hregular hdim f
    (arakelovPrincipalFiniteNormFormula_holds C hregular hdim f)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovNormFormulaTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  ArithCoh.Archimedean.complexRationalPointTopology C w.embedding
local instance arakelovNormFormulaMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C w.embedding
    hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ArithCoh.Archimedean.ComplexFibreSmoothAreaDensity C w.embedding
    hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **M5b** from Poincaré–Lelong for `f` and the in-support balance only (the finite norm
formula and the continuity of `log |f|_w` off `div f` are proved). -/
theorem arakelovPrincipal_pair_eq_zero_of_logAbsCurrent
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hC : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_current_normFormula C hregular hdim hSmooth P A hConnected S f
    hC (arakelovPrincipalFiniteNormFormula_holds C hregular hdim f) hS D

end Final

end ArithCoh.Faltings.RR
