import FaltingsArakelovAlgebraicMeromorphicContinuity

/-! # M5b-close, algebraic ↔ meromorphic, part 3: complex points centred at a horizontal prime

* `arakelovSpecHom_ext`: two `ℂ`-points of a scheme with the same image point and the same germ
  values are equal.
* `arakelovStalkClosedPointTo_factor`: a local evaluation `O_{X,z} → ℂ` factors through every
  surjective local `ρ : O_{X,z} → L` (`L` a field).
* `arakelovPrimeStalkToField_surjective`: `ρ_E : O_{X, z_E} → L` is surjective
  (`L = K ⊗ Γ(E, O_E)` is a localisation of `Γ(E, O_E)`, and `E → X` is a closed immersion).
* `ComplexRationalPoint.ext_of_toArithmetic`: a complex point is determined by its arithmetic
  point.
* `arakelovComplexPoint_eq_originalPoint`: every complex point centred at `z_E` is one of the
  original points `x_i` (the evaluation factors as `τ ∘ ρ_E`, `τ` is a `K`-embedding by the
  structure map over `𝓞_K`, and `τ = τ_i` by `primeHorizontalEmbedding_bijective`).
* **`arakelovHorizontalPrimePointsComplete`**: the named Prop
  `ArakelovHorizontalPrimePointsComplete` holds.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.DRR.Divisor ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical TensorProduct nonZeroDivisors

namespace ArithCoh.Faltings.RR

section GenericSpec
variable {X : Scheme.{0}}

/-- Two `ℂ`-points with the same image point and the same germ values coincide. -/
theorem arakelovSpecHom_ext (φ ψ : Spec (CommRingCat.of ℂ) ⟶ X)
    (hpt : φ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) =
      ψ (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
    (hval : ∀ (U : X.Opens) (h1 : φ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U)
      (h2 : ψ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U) (t : Γ(X, U)),
      (Scheme.stalkClosedPointTo φ).hom (X.presheaf.germ U _ h1 t) =
        (Scheme.stalkClosedPointTo ψ).hom (X.presheaf.germ U _ h2 t)) :
    φ = ψ := by
  apply (SpecToEquivOfLocalRing X (CommRingCat.of ℂ)).injective
  refine SpecToEquivOfLocalRing_eq_iff.mpr ⟨hpt, ?_⟩
  change Scheme.stalkClosedPointTo φ = (X.presheaf.stalkCongr _).hom ≫ Scheme.stalkClosedPointTo ψ
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes_assoc]
  ext t
  exact hval U hU _ t

/-- A local evaluation factors through every surjective local map to a field. -/
theorem arakelovStalkClosedPointTo_factor (φ : Spec (CommRingCat.of ℂ) ⟶ X) {z : X}
    (hz : φ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = z)
    {L : Type} [Field L] (ρ : X.presheaf.stalk z ⟶ CommRingCat.of L)
    (hρ : Function.Surjective ρ.hom) :
    ∃ τ : L →+* ℂ, ∀ (U : X.Opens) (h1 : φ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U)
      (h2 : z ∈ U) (t : Γ(X, U)),
      (Scheme.stalkClosedPointTo φ).hom (X.presheaf.germ U _ h1 t) =
        τ (ρ.hom (X.presheaf.germ U z h2 t)) := by
  subst hz
  have hker : RingHom.ker ρ.hom ≤ RingHom.ker (Scheme.stalkClosedPointTo φ).hom := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    by_contra hne
    have hu : IsUnit a := isUnit_of_map_unit (Scheme.stalkClosedPointTo φ).hom a
      (isUnit_iff_ne_zero.mpr hne)
    exact (hu.map ρ.hom).ne_zero ha
  refine ⟨(RingHom.liftOfSurjective ρ.hom hρ) ⟨(Scheme.stalkClosedPointTo φ).hom, hker⟩, ?_⟩
  intro U h1 h2 t
  rw [RingHom.liftOfSurjective_comp_apply]

/-- Surjectivity of `stalkClosedPointTo` through a morphism surjective on stalks. -/
theorem arakelovStalkClosedPointTo_surjective_comp {R : CommRingCat} [IsLocalRing R]
    {Y : Scheme.{0}} (ψ : Spec R ⟶ X) (a : Spec R ⟶ Y) (b : Y ⟶ X) [SurjectiveOnStalks b]
    (h : ψ = a ≫ b) (ha : Function.Surjective (Scheme.stalkClosedPointTo a).hom) :
    Function.Surjective (Scheme.stalkClosedPointTo ψ).hom := by
  subst h
  rw [Scheme.stalkClosedPointTo_comp, CommRingCat.hom_comp]
  exact ha.comp (b.stalkMap_surjective _)

end GenericSpec

/-- A complex point is determined by its arithmetic point. -/
theorem ComplexRationalPoint.ext_of_toArithmetic {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (x y : ComplexRationalPoint C σ)
    (h : ComplexRationalPoint.toArithmetic C σ x = ComplexRationalPoint.toArithmetic C σ y) :
    x = y := by
  apply Subtype.ext
  have hx := x.2
  have hy := y.2
  unfold complexFibreMap at hx hy
  change x.1 = y.1
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc, ComplexRationalPoint.toArithmetic, complexFibreι,
        complexFibreToGeneric, genericFibreι] using h
    · change (x.1 ≫ pullback.fst _ _) ≫ genericFibreMap C =
        (y.1 ≫ pullback.fst _ _) ≫ genericFibreMap C
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        ← Category.assoc, hx, hy]
  · rw [hx, hy]

section PrimeDivisor
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra
local instance arakelovCentresGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance arakelovCentresGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance arakelovCentresGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

local notation "incR" => CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := 𝓞 K)
  (A := K) (B := Γ(E.D, ⊤))).toRingHom

/-- `Spec L → C.X` through the affine presentation of `E`. -/
theorem arakelovPrimeGenericMap_eq_spec :
    arakelovPrimeGenericMap C E = Spec.map incR ≫ E.D.isoSpec.inv ≫ E.ι := by
  have h := primeHorizontalGenericAffineIso_divisor C E
  have h2 : (primeHorizontalGenericAffineIso C E).inv ≫
      pullback.snd (genericBaseMap K) (E.ι ≫ C.f) = Spec.map incR ≫ E.D.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  unfold arakelovPrimeGenericMap
  rw [← Category.assoc, h2, Category.assoc]

set_option maxHeartbeats 1000000 in
/-- The evaluation `O_{Spec Γ, generic} → L` is surjective. -/
theorem arakelovSpecIncludeRight_surjective :
    Function.Surjective (Scheme.stalkClosedPointTo (Spec.map incR)).hom := by
  letI : Algebra Γ(E.D, ⊤) (primeHorizontalGenericField C E) :=
    Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰)
      (primeHorizontalGenericField C E) := inferInstance
  set ε := (Scheme.stalkClosedPointTo (Spec.map incR)).hom with hε
  have hgen : ∀ γ : Γ(E.D, ⊤), ∃ a, ε a =
      algebraMap Γ(E.D, ⊤) (primeHorizontalGenericField C E) γ := by
    intro γ
    refine ⟨(Spec (CommRingCat.of Γ(E.D, ⊤))).presheaf.germ ⊤ _ trivial
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(E.D, ⊤))).inv γ), ?_⟩
    have h := congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(E.D, ⊤))).inv γ))
      (Scheme.germ_stalkClosedPointTo_Spec incR)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [hε, h]
    have hh : (Scheme.ΓSpecIso (CommRingCat.of Γ(E.D, ⊤))).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(E.D, ⊤))).inv.hom γ) = γ :=
      Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of Γ(E.D, ⊤))) γ
    erw [hh]
    rfl
  intro x
  obtain ⟨⟨γ, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰) x
  obtain ⟨a1, ha1⟩ := hgen γ
  obtain ⟨a2, ha2⟩ := hgen s
  have hsu : IsUnit (algebraMap Γ(E.D, ⊤) (primeHorizontalGenericField C E) s) :=
    IsLocalization.map_units _ s
  have hau : IsUnit a2 := isUnit_of_map_unit ε a2 (by rw [ha2]; exact hsu)
  obtain ⟨b, hb⟩ := hau.exists_right_inv
  refine ⟨a1 * b, ?_⟩
  dsimp only
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← ha1, ← ha2, ← map_mul, mul_assoc, mul_comm b a2, hb,
    mul_one]

/-- **`ρ_E` is surjective.** -/
theorem arakelovPrimeStalkToField_surjective :
    Function.Surjective (arakelovPrimeStalkToField C E).hom :=
  arakelovStalkClosedPointTo_surjective_comp _ (Spec.map incR) (E.D.isoSpec.inv ≫ E.ι)
    (arakelovPrimeGenericMap_eq_spec C E) (arakelovSpecIncludeRight_surjective C E)

/-- The generic map of `E` lies over `Spec K → Spec 𝓞_K`. -/
theorem arakelovPrimeGenericMap_over :
    arakelovPrimeGenericMap C E ≫ C.f =
      Spec.map (CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E))) ≫
        genericBaseMap K := by
  have h := primeHorizontalGenericAffineIso_structure C E
  have h2 : (primeHorizontalGenericAffineIso C E).inv ≫
      pullback.fst (genericBaseMap K) (E.ι ≫ C.f) =
      Spec.map (CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E))) := by
    rw [Iso.inv_comp_eq, h]
  unfold arakelovPrimeGenericMap
  simp only [Category.assoc]
  have hc : pullback.snd (genericBaseMap K) (E.ι ≫ C.f) ≫ E.ι ≫ C.f =
      pullback.fst (genericBaseMap K) (E.ι ≫ C.f) ≫ genericBaseMap K :=
    pullback.condition.symm
  rw [hc, ← Category.assoc, h2]

variable [IsIntegral C.X] (σ : K →+* ℂ)

omit [IsIntegral C.X] in
/-- **Every complex point centred at `z_E` is an original point of `E`.** -/
theorem arakelovComplexPoint_eq_originalPoint (y : ComplexRationalPoint C σ)
    (hy : arakelovComplexPointCenter C σ y = arakelovPrimeGenericCenter C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∃ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      y = primeHorizontalOriginalPoint C E σ i := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨τ, hτ⟩ := arakelovStalkClosedPointTo_factor (ComplexRationalPoint.toArithmetic C σ y)
    hy (arakelovPrimeStalkToField C E) (arakelovPrimeStalkToField_surjective C E)
  have hptτ : (Spec.map (CommRingCat.ofHom τ) ≫ arakelovPrimeGenericMap C E)
      (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = arakelovPrimeGenericCenter C E := by
    rw [Scheme.Hom.comp_apply, Spec_closedPoint]; rfl
  have hspec : Spec.map (CommRingCat.ofHom τ) ≫ arakelovPrimeGenericMap C E =
      Spec.map (arakelovPrimeStalkToField C E ≫ CommRingCat.ofHom τ) ≫
        C.X.fromSpecStalk (arakelovPrimeGenericCenter C E) := by
    rw [Spec.map_comp, Category.assoc]
    congr 1
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (arakelovPrimeGenericMap C E)).symm
  have hφ : ComplexRationalPoint.toArithmetic C σ y =
      Spec.map (CommRingCat.ofHom τ) ≫ arakelovPrimeGenericMap C E := by
    apply arakelovSpecHom_ext _ _ (hy.trans hptτ.symm)
    intro U h1 h2 t
    have hz : arakelovPrimeGenericCenter C E ∈ U := hptτ ▸ h2
    rw [hτ U h1 hz t, arakelovStalkClosedPointTo_germ_of_eq _ (arakelovPrimeStalkToField C E) τ
      hspec U h2 hz t]
  -- `τ` is a `K`-embedding
  have hover := ComplexRationalPoint.toArithmetic_over C σ y
  rw [hφ, Category.assoc, arakelovPrimeGenericMap_over, ← Category.assoc, ← Spec.map_comp]
    at hover
  unfold complexArithmeticBaseMap complexEmbeddingMap genericBaseMap at hover
  rw [← Spec.map_comp, ← Spec.map_comp] at hover
  have hring := Spec.map_injective hover
  have hO : (τ.comp (algebraMap K (primeHorizontalGenericField C E))).comp
      (algebraMap (𝓞 K) K) = σ.comp (algebraMap (𝓞 K) K) := by
    ext r
    exact congrArg (fun g : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of ℂ => g.hom r) hring
  have hK : τ.comp (algebraMap K (primeHorizontalGenericField C E)) = σ :=
    IsLocalization.ringHom_ext (𝓞 K)⁰ hO
  let τA : primeHorizontalGenericField C E →ₐ[K] ℂ :=
    { τ with commutes' := fun k => congrArg (fun g : K →+* ℂ => g k) hK }
  obtain ⟨i, hi⟩ := (primeHorizontalEmbedding_bijective K (primeHorizontalGenericField C E) σ).2 τA
  refine ⟨i, ComplexRationalPoint.ext_of_toArithmetic C σ _ _ ?_⟩
  rw [hφ, arakelovOriginalPoint_toArithmetic C E σ i, hi]

end PrimeDivisor

section Primes
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] coordinateAlgebra

/-- **`ArakelovHorizontalPrimePointsComplete` holds.** -/
theorem arakelovHorizontalPrimePointsComplete :
    ArakelovHorizontalPrimePointsComplete C hregular hdim := by
  intro q w y hq hy
  letI : IsIntegral (RR.horizontalCartier C hregular hdim q hq).D :=
    RR.horizontalCartier_isIntegral C hregular hdim q hq
  letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim q hq)
  letI := primeHorizontalGenericField_finite C (RR.horizontalCartier C hregular hdim q hq)
  letI := primeHorizontalGenericField_separable C (RR.horizontalCartier C hregular hdim q hq)
  letI : Algebra K ℂ := w.embedding.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K
      (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim q hq))) :=
    Fintype.ofFinite _
  obtain ⟨i, rfl⟩ := arakelovComplexPoint_eq_originalPoint C _ w.embedding y
    (hy.trans (arakelovPrimeGenericCenter_horizontal C hregular hdim q hq).symm)
  unfold arakelovPrimePoints
  rw [dif_pos hq]
  unfold primeHorizontalOrderedPoints
  exact List.mem_ofFn.mpr ⟨Fintype.equivFin _ i, by simp⟩

end Primes

end ArithCoh.Faltings.RR
