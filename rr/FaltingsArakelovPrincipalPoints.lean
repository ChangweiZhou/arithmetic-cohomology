import FaltingsArakelovPrincipalGreen
import FaltingsRRActualRestrictionDegree

/-! # A02 (M5b), part (a): the complex points of horizontal primes

* `arakelovDivisor_isGenericPoint_of_over_bot`: a point of a horizontal divisor `E` (finite flat
  over `𝓞_K`, integral) lying over the generic point of `Spec 𝓞_K` is the generic point of `E`
  (incomparability for the integral extension `𝓞_K → Γ(E, O_E)`).
* `arakelovOriginalPoint_center`: every complex point of `E` over `σ` maps to the generic point
  of the closure of `E` in `C.X`; for a horizontal prime `p`, `arakelovPrimePoints_center`: the
  centre of every point of `p_w` is `p` itself.
* `arakelovPrincipal_points_disjoint` (`hdisj`): distinct horizontal primes have disjoint
  complex points; in particular the points of `p_w`, `p ∉ supp (div f)`, are not points of
  `div f` on `X_w`.
* `arakelovPrimePoints_length` (`hcount`): `#p_w = deg p`, from the public point-index
  equivalence `actualRRRestrictionUnitPointIndexEquiv` and the bridge
  `RR.primeGenericDegree_eq_unitRank`.
* `arakelovPrincipal_pair_eq_zero_of_localStructure`: M5b with these two inputs discharged.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.DRR.Divisor ArithCoh.Faltings
open ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

section Generic
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra coordinateFinite

/-- A point of `E.D` over the generic point of `Spec 𝓞_K` is a generic point of `E.D`. -/
theorem arakelovDivisor_isGenericPoint_of_over_bot (u : E.D)
    (hu : ((E.ι ≫ C.f).base u).asIdeal = ⊥) :
    IsGenericPoint u (⊤ : Set E.D) := by
  let f := E.ι ≫ C.f
  have hf : f = E.D.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hcomap : (E.D.toSpecΓ.base u).asIdeal.comap (algebraMap (𝓞 K) Γ(E.D, ⊤)) = ⊥ := by
    rw [← hu, show (E.ι ≫ C.f) = _ from hf]
    rfl
  haveI : Algebra.IsIntegral (𝓞 K) Γ(E.D, ⊤) := Algebra.IsIntegral.of_finite _ _
  have hbot : (E.D.toSpecΓ.base u).asIdeal = ⊥ := Ideal.eq_bot_of_comap_eq_bot hcomap
  haveI : IsAffine E.D := isAffine_of_isAffineHom f
  have hind : Topology.IsInducing E.D.toSpecΓ.base := E.D.toSpecΓ.isOpenEmbedding.isInducing
  rw [isGenericPoint_iff_specializes]
  intro v
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  rw [← hind.specializes_iff, ← PrimeSpectrum.le_iff_specializes,
    ← PrimeSpectrum.asIdeal_le_asIdeal, hbot]
  exact bot_le

omit [IsIntegral E.D] in
/-- A closed immersion sends a generic point to the generic point of its range. -/
theorem arakelovDivisor_image_generic (u : E.D) (hu : IsGenericPoint u (⊤ : Set E.D))
    (z : C.X) (hz : Set.range E.ι.base = closure {z}) : E.ι.base u = z := by
  have hcl : IsClosedMap E.ι.base := E.ι.isClosedEmbedding.isClosedMap
  have h1 : closure {E.ι.base u} = closure {z} := by
    rw [← hz, ← Set.image_singleton, hcl.closure_image_eq_of_continuous E.ι.continuous,
      hu.def, Set.top_eq_univ, Set.image_univ]
  have hg : IsGenericPoint (E.ι.base u) (closure {z}) := h1
  exact hg.eq isGenericPoint_closure

variable (σ : K →+* ℂ)

/-- Every complex point lies over the generic point of `Spec 𝓞_K`. -/
theorem arakelovComplexPointCenter_over_bot [IsIntegral C.X] (y : ComplexRationalPoint C σ) :
    ((C.f).base (arakelovComplexPointCenter C σ y)).asIdeal = ⊥ := by
  have h := ComplexRationalPoint.toArithmetic_over C σ y
  unfold arakelovComplexPointCenter
  rw [← Scheme.Hom.comp_apply, h]
  unfold complexArithmeticBaseMap complexEmbeddingMap genericBaseMap
  rw [← Spec.map_comp]
  change Ideal.comap _ _ = ⊥
  rw [show (IsLocalRing.closedPoint (CommRingCat.of ℂ)).asIdeal = ⊥ from
    (IsLocalRing.maximalIdeal_eq_bot (R := ℂ))]
  apply Ideal.comap_bot_of_injective
  change Function.Injective (σ.comp (algebraMap (𝓞 K) K))
  exact σ.injective.comp (RingOfIntegers.coe_injective)

local instance arakelovPointsGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance arakelovPointsGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance arakelovPointsGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- **The complex points of `E` lie over the generic point of `E`**: if `range E.ι = closure {z}`,
every original point of `E` over `σ` has centre `z`. -/
theorem arakelovOriginalPoint_center [IsIntegral C.X] (z : C.X)
    (hz : Set.range E.ι.base = closure {z}) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i) = z := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  let g := primeHorizontalComplexPoint K (primeHorizontalGenericField C E) i ≫
    (primeHorizontalOriginalComplexAffineIso C E σ).inv ≫
      pullback.snd (complexEmbeddingMap K σ) (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) ≫
        pullback.snd (genericBaseMap K) (E.ι ≫ C.f)
  have hy : ComplexRationalPoint.toArithmetic C σ (primeHorizontalOriginalPoint C E σ i) =
      g ≫ E.ι := by
    change (primeHorizontalComplexPoint K (primeHorizontalGenericField C E) i ≫
      (primeHorizontalOriginalComplexAffineIso C E σ).inv ≫
        primeHorizontalOriginalComplexInclusion C E σ) ≫ complexFibreι C σ = _
    simp only [Category.assoc, primeHorizontalOriginalComplexInclusion_arithmetic, g]
  let u := g.base (IsLocalRing.closedPoint (CommRingCat.of ℂ))
  have hc : arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i) = E.ι.base u := by
    unfold arakelovComplexPointCenter
    rw [hy]
    rfl
  have hu : ((E.ι ≫ C.f).base u).asIdeal = ⊥ := by
    have h := arakelovComplexPointCenter_over_bot C σ (primeHorizontalOriginalPoint C E σ i)
    rw [hc] at h
    exact h
  rw [hc]
  exact arakelovDivisor_image_generic C E u (arakelovDivisor_isGenericPoint_of_over_bot C E u hu)
    z hz

/-- `#E_σ(ℂ) = rank H⁰(E, O_E)`. -/
theorem arakelovOrderedPoints_length [IsIntegral C.X] :
    ((primeHorizontalOrderedPoints C E σ).length : ℝ) =
      ((originalSupportedUnitDetData C E).rank : ℝ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  have h := Fintype.card_congr (actualRRRestrictionUnitPointIndexEquiv C E σ)
  rw [Fintype.card_fin] at h
  unfold primeHorizontalOrderedPoints
  simp only [List.length_ofFn]
  exact_mod_cast h.symm


end Generic

/-! ### Horizontal primes -/

section Primes
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The points of `q_w` exist only for horizontal `q`, and each has centre `q`. -/
theorem arakelovPrimePoints_center (q : RR.Prime C) (w : InfinitePlace K)
    (y : ComplexRationalPoint C w.embedding)
    (hy : y ∈ arakelovPrimePoints C hregular hdim q w) :
    (C.f q.1).asIdeal = ⊥ ∧ arakelovComplexPointCenter C w.embedding y = q.1 := by
  unfold arakelovPrimePoints at hy
  split_ifs at hy with hq
  · refine ⟨hq, ?_⟩
    haveI : IsIntegral (RR.horizontalCartier C hregular hdim q hq).D :=
      RR.horizontalCartier_isIntegral C hregular hdim q hq
    letI : Algebra K ℂ := w.embedding.toAlgebra
    unfold primeHorizontalOrderedPoints at hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact arakelovOriginalPoint_center C (RR.horizontalCartier C hregular hdim q hq) w.embedding
      q.1 (RR.primeImmersion_range C q) _
  · simp at hy

/-- **`hdisj`.** Points of distinct primes are distinct. -/
theorem arakelovPrincipal_points_disjoint (f : C.X.functionFieldˣ) :
    ∀ (p : RR.Prime C), (C.f p.1).asIdeal = ⊥ →
      p ∉ (actualRRFiniteOrdDivisor C hregular f).support → ∀ (w : InfinitePlace K),
        ∀ y ∈ arakelovPrimePoints C hregular hdim p w,
          y ∉ arakelovPrincipalPointSet C hregular hdim f w := by
  intro p _ hpf w y hy hyZ
  obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp hyZ
  have h1 := (arakelovPrimePoints_center C hregular hdim p w y hy).2
  have h2 := (arakelovPrimePoints_center C hregular hdim q w y (List.mem_toFinset.mp hyq)).2
  have hpq : p = q := Subtype.ext (h1.symm.trans h2)
  exact hpf (hpq ▸ hq)

/-- **`hcount`.** `#p_w = deg p`. -/
theorem arakelovPrimePoints_length :
    ∀ (p : RR.Prime C), (C.f p.1).asIdeal = ⊥ → ∀ w : InfinitePlace K,
      ((arakelovPrimePoints C hregular hdim p w).length : ℝ) =
        RR.primeGenericDegree C hregular hdim p := by
  intro p hp w
  haveI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  unfold arakelovPrimePoints
  rw [dif_pos hp, arakelovOrderedPoints_length, RR.primeGenericDegree_eq_unitRank]

end Primes

section Final
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance arakelovPointsTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovPointsMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- `ArakelovPrincipalGreenExpansion` from the local Prop alone. -/
theorem arakelovPrincipal_greenExpansion_of_localStructure (f : C.X.functionFieldˣ)
    (hL : ArakelovPrincipalLocalStructure C hregular hdim hSmooth P A hConnected f) :
    ArakelovPrincipalGreenExpansion C hregular hdim hSmooth P A hConnected f :=
  arakelovPrincipal_greenExpansion_of_local C hregular hdim hSmooth P A hConnected f hL
    (arakelovPrimePoints_length C hregular hdim)
    (arakelovPrincipal_points_disjoint C hregular hdim f)

/-- **M5b** from the local Prop, the finite product formula and the in-support balance. -/
theorem arakelovPrincipal_pair_eq_zero_of_localStructure
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hL : ArakelovPrincipalLocalStructure C hregular hdim hSmooth P A hConnected f)
    (hF : ArakelovPrincipalFiniteProduct C hregular hdim f)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_parts S f
    (arakelovPrincipal_greenExpansion_of_localStructure C hregular hdim hSmooth P A hConnected f hL)
    hF hS D

end Final

end ArithCoh.Faltings.RR
