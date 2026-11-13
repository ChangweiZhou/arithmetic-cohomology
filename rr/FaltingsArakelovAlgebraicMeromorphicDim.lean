import FaltingsArakelovAlgebraicMeromorphicCentres

/-! # M5b-close, algebraic ↔ meromorphic, part 4: centres of complex points, and continuity

* `arakelovStalk_dim_add_one_le`: if `x ⤳ y` and `x ≠ y`, then
  `dim O_{X,x} + 1 ≤ dim O_{X,y}` (heights of primes in an affine open containing `y`).
* `arakelovComplexPointCentreDim_holds`: the named Prop `ArakelovComplexPointCentreDim`
  (a non-generic centre has a one-dimensional stalk), from `hdim : dim O_{X,y} ≤ 2`, properness
  of `C.X → Spec 𝓞_K` (the closure of a centre meets a closed fibre) and `𝓞_K` not a field.
* `arakelovComplexPointCentres_holds`: the named Prop `ArakelovComplexPointCentres`.
* **`arakelovPrincipalLogAbsContinuous_holds`**: `ArakelovPrincipalLogAbsContinuous` holds for
  every `f`, with no further hypothesis.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical

namespace ArithCoh.Faltings.RR

/-- A proper specialisation raises the dimension of the stalk. -/
theorem arakelovStalk_dim_add_one_le {X : Scheme.{0}} {x y : X} (hxy : x ⤳ y) (hne : x ≠ y) :
    ringKrullDim (X.presheaf.stalk x) + 1 ≤ ringKrullDim (X.presheaf.stalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have hxU : x ∈ U := hxy.mem_open U.isOpen hyU
  let P := hU'.primeIdealOf ⟨x, hxU⟩
  let Q := hU'.primeIdealOf ⟨y, hyU⟩
  have hdx : ringKrullDim (X.presheaf.stalk x) = P.asIdeal.height := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
    haveI := hU'.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (X.presheaf.stalk x)
  have hdy : ringKrullDim (X.presheaf.stalk y) = Q.asIdeal.height := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyU⟩ : U)
    haveI := hU'.isLocalization_stalk ⟨y, hyU⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal (X.presheaf.stalk y)
  have hsp : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff).mp hxy
  have hPQ : P ≤ Q := (PrimeSpectrum.le_iff_specializes P Q).mpr
    (hsp.map hU'.isoSpec.hom.continuous)
  have hPQne : P ≠ Q := by
    intro h
    apply hne
    have h1 := hU'.fromSpec_primeIdealOf ⟨x, hxU⟩
    have h2 := hU'.fromSpec_primeIdealOf ⟨y, hyU⟩
    change hU'.fromSpec P = x at h1
    change hU'.fromSpec Q = y at h2
    rw [← h1, ← h2, h]
  have hlt : P.asIdeal < Q.asIdeal :=
    lt_of_le_of_ne hPQ (fun h => hPQne (PrimeSpectrum.ext h))
  rw [hdx, hdy, Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  exact_mod_cast Ideal.primeHeight_add_one_le_of_lt hlt

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The closure of a centre contains a point over a closed point of `Spec 𝓞_K`. -/
theorem arakelovComplexPointCenter_exists_specialization (σ : K →+* ℂ)
    (y : ComplexRationalPoint C σ) :
    ∃ m : C.X, arakelovComplexPointCenter C σ y ⤳ m ∧ m ≠ arakelovComplexPointCenter C σ y := by
  set c := arakelovComplexPointCenter C σ y with hc
  haveI := C.proper
  have hcl : IsClosed (C.f '' closure {c}) := C.f.isClosedMap _ isClosed_closure
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal (𝓞 K)
  have hMne : M ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hMmax (NumberField.RingOfIntegers.not_isField K)
  have hbot : (C.f c).asIdeal = ⊥ := arakelovComplexPointCenter_over_bot C σ y
  have hsp : C.f c ⤳ (⟨M, hMmax.isPrime⟩ : PrimeSpectrum (𝓞 K)) := by
    rw [← PrimeSpectrum.le_iff_specializes]
    change (C.f c).asIdeal ≤ M
    rw [hbot]; exact bot_le
  obtain ⟨m, hm, hmM⟩ := hsp.mem_closed hcl ⟨c, subset_closure rfl, rfl⟩
  refine ⟨m, specializes_iff_mem_closure.mpr hm, ?_⟩
  rintro rfl
  apply hMne
  have h := congrArg PrimeSpectrum.asIdeal hmM
  change (C.f c).asIdeal = M at h
  rw [← h, hbot]

include hdim in
/-- **`ArakelovComplexPointCentreDim` holds.** -/
theorem arakelovComplexPointCentreDim_holds : ArakelovComplexPointCentreDim C := by
  intro σ y hy
  set c := arakelovComplexPointCenter C σ y with hc
  have hlow : 1 ≤ ringKrullDim (C.X.presheaf.stalk c) := by
    have h := arakelovStalk_dim_add_one_le
      ((genericPoint_spec C.X).specializes (Set.mem_univ c)) (Ne.symm hy)
    have h0 : 0 ≤ ringKrullDim (C.X.presheaf.stalk (genericPoint C.X)) :=
      ringKrullDim_nonneg_of_nontrivial
    calc (1 : WithBot ℕ∞) = 0 + 1 := (zero_add 1).symm
      _ ≤ ringKrullDim (C.X.presheaf.stalk (genericPoint C.X)) + 1 := by gcongr
      _ ≤ _ := h
  obtain ⟨m, hcm, hmc⟩ := arakelovComplexPointCenter_exists_specialization C σ y
  have hup : ringKrullDim (C.X.presheaf.stalk c) + 1 ≤ 2 :=
    (arakelovStalk_dim_add_one_le hcm (Ne.symm hmc)).trans (hdim m)
  have hne : ringKrullDim (C.X.presheaf.stalk c) ≠ ⊥ :=
    (lt_of_lt_of_le (WithBot.bot_lt_coe 1) hlow).ne'
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hn] at hlow hup ⊢
  rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_one,
    ← WithBot.coe_add] at hup
  rw [← WithBot.coe_one] at hlow
  have hn2 : n + 1 ≤ 2 := WithBot.coe_le_coe.mp hup
  have hn1 : 1 ≤ n := WithBot.coe_le_coe.mp hlow
  have hntop : n ≠ ⊤ := by
    rintro rfl
    simp at hn2
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hntop
  have hk2 : k + 1 ≤ 2 := by exact_mod_cast hn2
  have hk1 : 1 ≤ k := by exact_mod_cast hn1
  have hk : k = 1 := by omega
  subst hk
  rfl

include hdim in
/-- **`ArakelovComplexPointCentres` holds.** -/
theorem arakelovComplexPointCentres_holds : ArakelovComplexPointCentres C hregular hdim :=
  arakelovComplexPointCentres_of_parts C hregular hdim (arakelovComplexPointCentreDim_holds C hdim)
    (arakelovHorizontalPrimePointsComplete C hregular hdim)

/-- **`ArakelovPrincipalLogAbsContinuous` holds for every `f`.** -/
theorem arakelovPrincipalLogAbsContinuous_holds (f : C.X.functionFieldˣ) :
    ArakelovPrincipalLogAbsContinuous C hregular hdim f :=
  arakelovPrincipalLogAbsContinuous_of_centres C hregular hdim
    (arakelovComplexPointCentres_holds C hregular hdim) f

end ArithCoh.Faltings.RR

/-! ### The finite product formula reduced to the finite norm formula, and M5b -/

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **Named Prop (finite half of item (c)).** Off the support of `div f`, the finite Cartier
lengths of `div f` along a horizontal prime `p` give
`Σ_q ord_q(f) (p,q)_fin = − log ∏_{v finite} ‖N_{K(p)/K}(f|_p)‖_v`. -/
def ArakelovPrincipalFiniteNormFormula (f : C.X.functionFieldˣ) : Prop :=
  ∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support),
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
    ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
        ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
          actualRRDistinctPrimeFiniteIntersection C hdim p q.1 (fun h => hpf (h ▸ q.2)) =
      -Real.log (ArithCoh.Faltings.Calculus.principalFiniteMass (Algebra.norm K
        (arakelovPrimeRestriction C (RR.horizontalCartier C hregular hdim p hp)
          (f : C.X.functionField))))

/-- **`ArakelovPrincipalFiniteProduct` from the finite norm formula** (the archimedean half is
`arakelovPrincipal_placePointLogSum_eq`). -/
theorem arakelovPrincipalFiniteProduct_of_normFormula (f : C.X.functionFieldˣ)
    (hN : ArakelovPrincipalFiniteNormFormula C hregular hdim f) :
    ArakelovPrincipalFiniteProduct C hregular hdim f := by
  intro p hp hpf
  exact (hN p hp hpf).trans (arakelovPrincipal_placePointLogSum_eq C hregular hdim f p hp hpf).symm

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovMeroDimTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovMeroDimMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **M5b** from Poincaré–Lelong for `f`, the finite norm formula and the in-support balance
(continuity of `log |f|_w` off `div f` is now proved). -/
theorem arakelovPrincipal_pair_eq_zero_of_current_normFormula
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hC : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f)
    (hN : ArakelovPrincipalFiniteNormFormula C hregular hdim f)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_current C hregular hdim hSmooth P A hConnected S f hC
    (arakelovPrincipalLogAbsContinuous_holds C hregular hdim f)
    (arakelovPrincipalFiniteProduct_of_normFormula C hregular hdim f hN) hS D

end ArithCoh.Faltings.RR
