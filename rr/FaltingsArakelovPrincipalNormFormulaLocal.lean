import FaltingsArakelovAlgebraicMeromorphicDim
import FaltingsRRPublicNamesUnfold
import FaltingsArakelovPrincipalNormFormulaStalk
import FaltingsArakelovPrincipalNormFormulaCoordinate
import RequestProject.Faltings.Calculus.ClosedImmersionAffineOpenStalkKernel
import RequestProject.Faltings.Calculus.RegularLocalHeightOneGenerator

/-! # M5b, finite norm formula: the local identity at a point of a horizontal prime

On the regular arithmetic surface (`hregular`, `hdim`), for a horizontal prime `p`
(`E = RR.horizontalCartier p`, `A = Γ(E, O_E)`, `L = K ⊗ A`) and `f ∈ K(X)ˣ` with
`p ∉ supp div f`:
* the localized prime ideals `I_q = RR.primeIdealAt C q x` of `O_{X,x}`
  (`normPrimeIdealAt_eq_comap`, `_isPrime`, `_height`, `_localization_equiv`
  (`(O_{X,x})_{I_q} ≅ O_{X,q}`), `_of_heightOne` (every height-one prime is an `I_q`),
  `_injective`), and **`normPrimeIdealAt_ord`**: `ord_q(f) = ord_{I_q}(α) − ord_{I_q}(β)` for
  `f = α/β`;
* the map `Φ_y : O_{E,y} → L` (`normStalkToField`), its values on `A`, injectivity, its
  compatibility with `ρ_E` (`normStalkToField_restriction`) and
  **`normRestriction_eq_div`**: `f|_E = Φ_y(α)/Φ_y(β)`;
* `normResidueCard` (`#(A/m_y) = #κ(ι y)`), `normStalkMap_ker` (`ker(O_{X,x} → O_{E,y}) = I_p`),
  `normPoint_isMaximal`;
* **`normFormula_local`**: for `f|_p = a/b` and a closed point `y` of `E`,
  `ℓ_y(A/(a)) − ℓ_y(A/(b)) = Σ_{q ∈ supp div f, x ∈ \bar q} ord_q(f) · ℓ(O_x/(I_p + I_q))`
  (FRR's R3 `length_quot_sup_span_sub_eq_sum_of_heightOne_principal` with the UFD step from
  `local_heightOne_principal_of_regular_dim_le_two`).

No private declaration of another module is named in this file (the private ingredients of the
finite intersection are reached through `rr/FaltingsRRPublicNamesUnfold.lean`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- `I_q` at `x` is the pull-back of the maximal ideal of `O_{X,q}`. -/
theorem normPrimeIdealAt_eq_comap (q : RR.Prime C) (x : C.X) (h : q.1 ⤳ x) :
    primeIdealAt C q x =
      (maximalIdeal (C.X.presheaf.stalk q.1)).comap (C.X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨U, hU, hx, he⟩ := primeIdealAt_spec C q x
  rw [he, primeImmersion_ker C q U hU (h.mem_open U.isOpen hx),
    normStalk_comap_maximalIdeal hU hx (h.mem_open U.isOpen hx) h]

theorem normPrimeIdealAt_isPrime (q : RR.Prime C) (x : C.X) (h : q.1 ⤳ x) :
    (primeIdealAt C q x).IsPrime := by
  rw [normPrimeIdealAt_eq_comap C q x h]
  infer_instance

/-- `(O_{X,x})_{I_q} ≅ O_{X,q}` compatibly with the specialization map. -/
theorem normPrimeIdealAt_localization_equiv (q : RR.Prime C) (x : C.X) (h : q.1 ⤳ x) :
    haveI := normPrimeIdealAt_isPrime C q x h
    ∃ e : Localization.AtPrime (primeIdealAt C q x) ≃+* C.X.presheaf.stalk q.1,
      ∀ s : C.X.presheaf.stalk x,
        e (algebraMap _ _ s) = (C.X.presheaf.stalkSpecializes h).hom s := by
  haveI := normPrimeIdealAt_isPrime C q x h
  exact normStalk_localization_equiv h _ (normPrimeIdealAt_eq_comap C q x h)

theorem normPrimeIdealAt_height (q : RR.Prime C) (x : C.X) (h : q.1 ⤳ x) :
    (primeIdealAt C q x).height = 1 := by
  haveI := normPrimeIdealAt_isPrime C q x h
  obtain ⟨e, -⟩ := normPrimeIdealAt_localization_equiv C q x h
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (primeIdealAt C q x)
    (Localization.AtPrime (primeIdealAt C q x))
  rw [ringKrullDim_eq_of_ringEquiv e, q.2] at h1
  exact_mod_cast h1.symm

variable [IsIntegral C.X]

/-- Every height-one prime of `O_{X,x}` is `I_q` for a prime `q ⤳ x`. -/
theorem normPrimeIdealAt_of_heightOne (x : C.X) (Q : Ideal (C.X.presheaf.stalk x)) [Q.IsPrime]
    (hQ : Q.height = 1) : ∃ (q : RR.Prime C) (_ : q.1 ⤳ x), primeIdealAt C q x = Q := by
  obtain ⟨y, h, hy, he⟩ := normStalk_heightOne_point Q hQ
  exact ⟨⟨y, hy⟩, h, (normPrimeIdealAt_eq_comap C ⟨y, hy⟩ x h).trans he⟩

/-- `q ↦ I_q` is injective on the generalizations of `x`. -/
theorem normPrimeIdealAt_injective (x : C.X) (q q' : RR.Prime C) (h : q.1 ⤳ x) (h' : q'.1 ⤳ x)
    (he : primeIdealAt C q x = primeIdealAt C q' x) : q = q' := by
  rw [normPrimeIdealAt_eq_comap C q x h, normPrimeIdealAt_eq_comap C q' x h'] at he
  exact Subtype.ext (normStalk_point_eq_of_comap_eq h h' he)

theorem normStalk_algebraMap_specializes {x y : C.X} (h : y ⤳ x)
    (s : C.X.presheaf.stalk x) :
    algebraMap (C.X.presheaf.stalk y) C.X.functionField ((C.X.presheaf.stalkSpecializes h).hom s) =
      algebraMap (C.X.presheaf.stalk x) C.X.functionField s := by
  change (C.X.presheaf.stalkSpecializes _).hom ((C.X.presheaf.stalkSpecializes h).hom s) =
    (C.X.presheaf.stalkSpecializes _).hom s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

variable (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))

/-- **`ord_q(f) = ord_{I_q}(α) − ord_{I_q}(β)`** for `f = α/β` in `O_{X,x}` and `q ⤳ x`. -/
theorem normPrimeIdealAt_ord (q : RR.Prime C) (x : C.X) (h : q.1 ⤳ x)
    (f : C.X.functionFieldˣ) {α β : C.X.presheaf.stalk x} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hf : (f : C.X.functionField) * algebraMap _ C.X.functionField β =
      algebraMap _ C.X.functionField α) :
    haveI := normPrimeIdealAt_isPrime C q x h
    ArithCoh.Faltings.CanonicalCartier.frrCanonicalOrdAt C hregular q.1 q.2 f =
      ((Ring.ord (Localization.AtPrime (primeIdealAt C q x))
          (algebraMap _ (Localization.AtPrime (primeIdealAt C q x)) α)).toNat : ℤ) -
        (Ring.ord (Localization.AtPrime (primeIdealAt C q x))
          (algebraMap _ (Localization.AtPrime (primeIdealAt C q x)) β)).toNat := by
  haveI := normPrimeIdealAt_isPrime C q x h
  obtain ⟨e, he⟩ := normPrimeIdealAt_localization_equiv C q x h
  haveI := ArithCoh.Faltings.CanonicalCartier.frrCanonical_stalk_dvr C hregular q.1 q.2
  have hne : ∀ s : C.X.presheaf.stalk x, s ≠ 0 → (C.X.presheaf.stalkSpecializes h).hom s ≠ 0 := by
    intro s hs h0
    have := normStalk_algebraMap_specializes C h s
    rw [h0, map_zero] at this
    exact hs (IsFractionRing.injective _ C.X.functionField (this.symm.trans (map_zero _).symm))
  unfold ArithCoh.Faltings.CanonicalCartier.frrCanonicalOrdAt
  rw [ArithCoh.Faltings.CanonicalCartier.frrCanonicalOrd_apply,
    normFormula_ordFun_eq_sub f (hne α hα) (hne β hβ) (by
      rw [normStalk_algebraMap_specializes, normStalk_algebraMap_specializes]; exact hf),
    ← he α, ← he β, ArithCoh.Deligne.FRR.ring_ord_ringEquiv,
    ArithCoh.Deligne.FRR.ring_ord_ringEquiv]

/-! ### The restriction map `ρ_E` on stalks of `E` -/

section Restriction
open CategoryTheory.Limits ArithCoh.DRR.Divisor ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

/-- Generic compatibility of `stalkClosedPointTo` with a factorization `φ = g ≫ ι`. -/
theorem normStalkClosedPointTo_specializes {X Z : Scheme.{0}} {R : CommRingCat.{0}}
    [IsLocalRing R] (ι : Z ⟶ X) (g : Spec R ⟶ Z) (φ : Spec R ⟶ X) (hφ : φ = g ≫ ι) {y : Z}
    (hy : g (IsLocalRing.closedPoint R) ⤳ y) (h1 : φ (IsLocalRing.closedPoint R) ⤳ ι y)
    (s : X.presheaf.stalk (ι y)) :
    (Scheme.stalkClosedPointTo φ).hom ((X.presheaf.stalkSpecializes h1).hom s) =
      (Scheme.stalkClosedPointTo g).hom ((Z.presheaf.stalkSpecializes hy).hom (ι.stalkMap y s)) := by
  subst hφ
  rw [Scheme.stalkClosedPointTo_comp, CommRingCat.comp_apply]
  congr 1
  exact Scheme.Hom.stalkSpecializes_stalkMap_apply ι _ _ hy s

/-- `germ_⊤ ≫ stalkClosedPointTo f = f.appTop ≫ ΓSpecIso`. -/
theorem normGerm_top_stalkClosedPointTo {X : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R]
    (f : Spec R ⟶ X) :
    X.presheaf.germ ⊤ (f (IsLocalRing.closedPoint R)) trivial ≫ Scheme.stalkClosedPointTo f =
      f.appTop ≫ (Scheme.ΓSpecIso R).hom := by
  rw [Scheme.germ_stalkClosedPointTo]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_refl]
  rfl

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra
local instance normGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E

/-- The map `Spec L → E`. -/
abbrev normGenericToDivisor :
    Spec (CommRingCat.of (primeHorizontalGenericField C E)) ⟶ E.D :=
  (primeHorizontalGenericAffineIso C E).inv ≫ pullback.snd (genericBaseMap K) (E.ι ≫ C.f)

theorem normGenericToDivisor_isoSpec :
    normGenericToDivisor C E ≫ E.D.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K)
        (B := Γ(E.D, ⊤))).toRingHom) := by
  rw [Category.assoc, ← primeHorizontalGenericAffineIso_divisor, Iso.inv_hom_id_assoc]

/-- `germ_⊤ ≫ (Spec L → E)^♯ = (A → L)`. -/
theorem normGenericToDivisor_germ_top :
    E.D.presheaf.germ ⊤ (normGenericToDivisor C E
        (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E)))) trivial ≫
      Scheme.stalkClosedPointTo (normGenericToDivisor C E) =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K)
        (B := Γ(E.D, ⊤))).toRingHom := by
  rw [normGerm_top_stalkClosedPointTo]
  have hg : normGenericToDivisor C E = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K) (B := Γ(E.D, ⊤))).toRingHom) ≫
        E.D.isoSpec.inv := by
    rw [← normGenericToDivisor_isoSpec, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinv : E.D.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(E.D, ⊤)).inv := by
    have h := Scheme.Hom.comp_appTop E.D.isoSpec.inv E.D.isoSpec.hom
    rw [Iso.inv_hom_id, Scheme.Hom.id_appTop] at h
    have hhom : E.D.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(E.D, ⊤)).hom :=
      Scheme.toSpecΓ_appTop E.D
    rw [hhom] at h
    exact ((Iso.hom_comp_eq_id _).mp h.symm)
  rw [hg, Scheme.Hom.comp_appTop, hinv, Category.assoc, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

/-- The ring map `Φ_y : O_{E,y} → L` (specialize to the generic point, then evaluate). -/
def normStalkToField (y : E.D)
    (hy : normGenericToDivisor C E
      (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E))) ⤳ y) :
    E.D.presheaf.stalk y →+* primeHorizontalGenericField C E :=
  (Scheme.stalkClosedPointTo (normGenericToDivisor C E)).hom.comp
    (E.D.presheaf.stalkSpecializes hy).hom

theorem normStalkToField_germ (y : E.D)
    (hy : normGenericToDivisor C E
      (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E))) ⤳ y)
    (a : Γ(E.D, ⊤)) :
    normStalkToField C E y hy (E.D.presheaf.germ ⊤ y trivial a) =
      Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := K) (B := Γ(E.D, ⊤)) a := by
  unfold normStalkToField
  rw [RingHom.comp_apply, normStalk_germ_spec (U := (⊤ : E.D.Opens))
    (show y ∈ (⊤ : E.D.Opens) from trivial) trivial hy, ← CommRingCat.comp_apply,
    normGenericToDivisor_germ_top]
  rfl

/-- `Φ_y` is injective. -/
theorem normStalkToField_injective (y : E.D)
    (hy : normGenericToDivisor C E
      (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E))) ⤳ y) :
    Function.Injective (normStalkToField C E y hy) := by
  letI := E.D.presheaf.algebra_section_stalk (⟨y, trivial⟩ : (⊤ : E.D.Opens))
  haveI := (isAffineOpen_top E.D).isLocalization_stalk (⟨y, trivial⟩ : (⊤ : E.D.Opens))
  letI := normCoordinateAlgebra C E
  have hinj : Function.Injective (algebraMap Γ(E.D, ⊤) (primeHorizontalGenericField C E)) :=
    IsLocalization.injective _ (primeHorizontalCoordinate_denominators C E)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((isAffineOpen_top E.D).primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl t
  have hspec := IsLocalization.mk'_spec (E.D.presheaf.stalk y) r s
  have h2 := congrArg (normStalkToField C E y hy) hspec
  rw [map_mul, ht, zero_mul] at h2
  have h3 : normStalkToField C E y hy (algebraMap Γ(E.D, ⊤) (E.D.presheaf.stalk y) r) =
      algebraMap Γ(E.D, ⊤) (primeHorizontalGenericField C E) r :=
    normStalkToField_germ C E y hy r
  rw [h3] at h2
  have hr : r = 0 := hinj (h2.symm.trans (map_zero _).symm)
  subst hr
  exact IsLocalization.mk'_zero _

/-- `ρ_E` on a germ specialized from `ι y` is `Φ_y` of its image in `O_{E,y}`. -/
theorem normStalkToField_restriction (y : E.D)
    (hy : normGenericToDivisor C E
      (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E))) ⤳ y)
    (hz : arakelovPrimeGenericCenter C E ⤳ E.ι y) (s : C.X.presheaf.stalk (E.ι y)) :
    (arakelovPrimeStalkToField C E).hom ((C.X.presheaf.stalkSpecializes hz).hom s) =
      normStalkToField C E y hy ((E.ι.stalkMap y).hom s) :=
  normStalkClosedPointTo_specializes E.ι (normGenericToDivisor C E) (arakelovPrimeGenericMap C E)
    (by unfold arakelovPrimeGenericMap; rw [Category.assoc]) hy hz s

/-- **The restriction of `g = α/β` (`β` nonzero on `E`) is `Φ_y(α)/Φ_y(β)`.** -/
theorem normRestriction_eq_div [IsIntegral C.X] (y : E.D)
    (hy : normGenericToDivisor C E
      (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E))) ⤳ y)
    (hz : arakelovPrimeGenericCenter C E ⤳ E.ι y) (g : C.X.functionField)
    (α β : C.X.presheaf.stalk (E.ι y)) (hβ : (E.ι.stalkMap y).hom β ≠ 0)
    (hg : g * algebraMap _ C.X.functionField β = algebraMap _ C.X.functionField α) :
    arakelovPrimeRestriction C E g =
      normStalkToField C E y hy ((E.ι.stalkMap y).hom α) /
        normStalkToField C E y hy ((E.ι.stalkMap y).hom β) := by
  set ψ := (C.X.presheaf.stalkSpecializes hz).hom
  have hρ := normStalkToField_restriction C E y hy hz
  have hΦβ : normStalkToField C E y hy ((E.ι.stalkMap y).hom β) ≠ 0 := by
    intro h0
    exact hβ (normStalkToField_injective C E y hy (h0.trans (map_zero _).symm))
  have hunit : IsUnit (ψ β) := by
    apply isUnit_of_map_unit (arakelovPrimeStalkToField C E).hom
    rw [hρ]
    exact hΦβ.isUnit
  have hβK : algebraMap _ C.X.functionField β ≠ 0 := by
    intro h0
    apply hβ
    have : β = 0 := IsFractionRing.injective _ C.X.functionField (h0.trans (map_zero _).symm)
    rw [this, map_zero]
  let s := ψ α * ((hunit.unit⁻¹ : (C.X.presheaf.stalk (arakelovPrimeGenericCenter C E))ˣ) :
    C.X.presheaf.stalk (arakelovPrimeGenericCenter C E))
  have hs : algebraMap _ C.X.functionField s = g := by
    simp only [s, map_mul, map_units_inv, IsUnit.unit_spec]
    rw [normStalk_algebraMap_specializes C hz, normStalk_algebraMap_specializes C hz, ← hg,
      mul_inv_cancel_right₀ hβK]
  have hex : ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
      algebraMap _ C.X.functionField s = g := ⟨s, hs⟩
  unfold arakelovPrimeRestriction
  rw [dif_pos hex, arakelovStalk_eq_of_algebraMap_eq _ s (hex.choose_spec.trans hs.symm)]
  simp only [s, map_mul, map_units_inv, IsUnit.unit_spec]
  rw [hρ, hρ, div_eq_mul_inv]

omit [IsIntegral E.D] in
/-- `#(A/m_y) = #κ(ι y)`. -/
theorem normResidueCard (y : E.D)
    [((isAffineOpen_top E.D).primeIdealOf ⟨y, trivial⟩).asIdeal.IsMaximal] :
    Nat.card (Γ(E.D, ⊤) ⧸ ((isAffineOpen_top E.D).primeIdealOf ⟨y, trivial⟩).asIdeal) =
      ArithCoh.Faltings.Calculus.surfacePointResidueCard C.X (E.ι y) := by
  letI := E.D.presheaf.algebra_section_stalk (⟨y, trivial⟩ : (⊤ : E.D.Opens))
  haveI := (isAffineOpen_top E.D).isLocalization_stalk (⟨y, trivial⟩ : (⊤ : E.D.Opens))
  have e1 := IsLocalization.AtPrime.equivQuotMaximalIdeal
    ((isAffineOpen_top E.D).primeIdealOf ⟨y, trivial⟩).asIdeal (E.D.presheaf.stalk y)
  have hφs : Function.Surjective (E.ι.stalkMap y).hom := E.ι.stalkMap_surjective y
  let ψ := (Ideal.Quotient.mk (maximalIdeal (E.D.presheaf.stalk y))).comp (E.ι.stalkMap y).hom
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφs
  have hker : RingHom.ker ψ = maximalIdeal (C.X.presheaf.stalk (E.ι y)) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact ((IsLocalRing.local_hom_TFAE (E.ι.stalkMap y).hom).out 0 4).mp (inferInstance : IsLocalHom (E.ι.stalkMap y).hom)
  have e2 := RingHom.quotientKerEquivOfSurjective hψ
  unfold ArithCoh.Faltings.Calculus.surfacePointResidueCard
  rw [Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv,
    Nat.card_congr (Ideal.quotEquivOfEq hker).toEquiv]

end Restriction

/-! ### Horizontal primes -/

section Horizontal
open CategoryTheory.Limits ArithCoh.DRR.Divisor ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] coordinateAlgebra

/-- Every point of `E_p` is a specialization of the image of `Spec L`. -/
theorem normGeneric_specializes (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (y : (RR.horizontalCartier C hregular hdim p hp).D) :
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
    normGenericToDivisor C (RR.horizontalCartier C hregular hdim p hp)
      (IsLocalRing.closedPoint (CommRingCat.of
        (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim p hp)))) ⤳ y := by
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
  have hz : (RR.horizontalCartier C hregular hdim p hp).ι (normGenericToDivisor C (RR.horizontalCartier C hregular hdim p hp) (IsLocalRing.closedPoint (CommRingCat.of
      (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim p hp))))) = p.1 :=
    arakelovPrimeGenericCenter_horizontal C hregular hdim p hp
  have hy : (RR.horizontalCartier C hregular hdim p hp).ι y ∈ closure ({p.1} : Set C.X) := by
    rw [← RR.primeImmersion_range C p]
    exact ⟨y, rfl⟩
  apply (RR.horizontalCartier C hregular hdim p hp).ι.isClosedEmbedding.isInducing.specializes_iff.mp
  rw [hz]
  exact specializes_iff_mem_closure.mpr hy

/-- The kernel of `O_{X,x} → O_{E_p,y}` is `I_p` at `x`. -/
theorem normStalkMap_ker (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (y : (RR.horizontalCartier C hregular hdim p hp).D) :
    RingHom.ker ((RR.horizontalCartier C hregular hdim p hp).ι.stalkMap y).hom =
      primeIdealAt C p ((RR.horizontalCartier C hregular hdim p hp).ι y) := by
  obtain ⟨U, hU, hx, he⟩ := primeIdealAt_spec C p ((RR.horizontalCartier C hregular hdim p hp).ι y)
  rw [he, closedImmersion_stalkMap_kernel_idealOn_affineOpen _ U hU y hx, Scheme.Hom.ker_apply]
  rfl

end Horizontal

/-! ### The local identity at a closed point of `E_p` -/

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

/-- **The local identity (R3 + R4 at one point).** At a closed point `y` of `E_p` (with
`x = ι y`), for `f|_p = a/b`:
`ℓ_y(A/(a)) − ℓ_y(A/(b)) = Σ_{q ∈ supp div f, x ∈ \bar q} ord_q(f) · ℓ(O_x/(I_p + I_q))`. -/
theorem normFormula_local (f : C.X.functionFieldˣ)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) (y : (Ep).D)
    (hm : ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal.IsMaximal)
    (a b : Γ((Ep).D, ⊤)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
      letI := primeHorizontalGenericField_field C (Ep)
      letI := normCoordinateAlgebra C (Ep)
      arakelovPrimeRestriction C (Ep) (f : C.X.functionField) =
        algebraMap _ (primeHorizontalGenericField C (Ep)) a /
          algebraMap _ (primeHorizontalGenericField C (Ep)) b) :
    ((localLength ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal
        (Γ((Ep).D, ⊤) ⧸ Ideal.span {a})).toNat : ℤ) -
      (localLength ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal
        (Γ((Ep).D, ⊤) ⧸ Ideal.span {b})).toNat =
    ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach.filter
        (fun q => (Ep).ι y ∈ closure ({q.1.1} : Set C.X)),
      (actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) *
        ((Module.length (C.X.presheaf.stalk ((Ep).ι y))
          (C.X.presheaf.stalk ((Ep).ι y) ⧸
            (primeIdealAt C p ((Ep).ι y) ⊔ primeIdealAt C q.1 ((Ep).ι y)))).toNat : ℤ) := by
  letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (Ep)
  letI := normCoordinateAlgebra C (Ep)
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI := ArithCoh.Faltings.CanonicalCartier.frrCanonical_stalk_uniqueFactorization C hregular hdim
    ((Ep).ι y)
  haveI := hm
  have hpx : p.1 ⤳ (Ep).ι y := specializes_iff_mem_closure.mpr (by
    rw [← RR.primeImmersion_range C p]; exact ⟨y, rfl⟩)
  haveI hPprime := normPrimeIdealAt_isPrime C p _ hpx
  have hPh := normPrimeIdealAt_height C p _ hpx
  have hP0 : primeIdealAt C p ((Ep).ι y) ≠ ⊥ := by
    intro h
    rw [h] at hPh
    simp at hPh
  have hprin : ∀ Q : Ideal (C.X.presheaf.stalk ((Ep).ι y)), Q.IsPrime → Q.height = 1 →
      Submodule.IsPrincipal Q :=
    fun Q _ hQ => local_heightOne_principal_of_regular_dim_le_two (hregular _) (hdim _) Q hQ
  -- a reduced fraction `f = α/β` in `O_{X,x}`
  obtain ⟨n, d, hd, hnd⟩ :=
    IsFractionRing.div_surjective (A := C.X.presheaf.stalk ((Ep).ι y)) (f : C.X.functionField)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  obtain ⟨α, β, c, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' n d hd0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hd0
  have hβ0 : β ≠ 0 := right_ne_zero_of_mul hd0
  have hcK : algebraMap _ C.X.functionField c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc0)
  have hβK : algebraMap _ C.X.functionField β ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hβ0)
  have hf : (f : C.X.functionField) * algebraMap _ C.X.functionField β =
      algebraMap _ C.X.functionField α := by
    rw [← hnd, map_mul, map_mul]
    field_simp
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hf
    exact f.ne_zero (hf.resolve_right hβK)
  have hord : ∀ (q : RR.Prime C) (h : q.1 ⤳ (Ep).ι y), _ :=
    fun q h => normPrimeIdealAt_ord C hregular q _ h f hα0 hβ0 hf
  have hαP : α ∉ primeIdealAt C p ((Ep).ι y) := by
    intro hαP
    have h1 := normFormula_ord_pos_of_mem _ hPh hα0 hrel hαP
    rw [← hord p hpx] at h1
    exact hpf (Finsupp.mem_support_iff.mpr (by rw [actualRRFiniteOrdDivisor_apply]; omega))
  have hβP : β ∉ primeIdealAt C p ((Ep).ι y) := by
    intro hβP
    have h1 := normFormula_ord_neg_of_mem _ hPh hβ0 hrel hβP
    rw [← hord p hpx] at h1
    exact hpf (Finsupp.mem_support_iff.mpr (by rw [actualRRFiniteOrdDivisor_apply]; omega))
  -- the finite set of height-one primes
  let F : RR.Prime C → HeightOnePrime (C.X.presheaf.stalk ((Ep).ι y)) := fun q =>
    if h : q.1 ⤳ (Ep).ι y then
      ⟨primeIdealAt C q ((Ep).ι y), normPrimeIdealAt_isPrime C q _ h, normPrimeIdealAt_height C q _ h⟩
    else ⟨primeIdealAt C p ((Ep).ι y), hPprime, hPh⟩
  set T := (actualRRFiniteOrdDivisor C hregular f).support.attach.filter
    (fun q => (Ep).ι y ∈ closure ({q.1.1} : Set C.X)) with hT
  have hTx : ∀ q ∈ T, q.1.1 ⤳ (Ep).ι y := fun q hq =>
    specializes_iff_mem_closure.mpr (Finset.mem_filter.mp hq).2
  have hFq : ∀ q ∈ T, (F q.1).1 = primeIdealAt C q.1 ((Ep).ι y) := fun q hq => by
    simp only [F, dif_pos (hTx q hq)]
  have hcover : ∀ (g : C.X.presheaf.stalk ((Ep).ι y)),
      (∀ (q : RR.Prime C) (h : q.1 ⤳ (Ep).ι y), g ∈ primeIdealAt C q ((Ep).ι y) →
        actualRRFiniteOrdDivisor C hregular f q ≠ 0) →
      ∀ Q : HeightOnePrime (C.X.presheaf.stalk ((Ep).ι y)), g ∈ Q.1 → Q ∈ T.image (fun q => F q.1) := by
    intro g hg Q hQ
    haveI := Q.2.1
    obtain ⟨q, hqx, hq⟩ := normPrimeIdealAt_of_heightOne C _ Q.1 Q.2.2
    have hsupp : q ∈ (actualRRFiniteOrdDivisor C hregular f).support :=
      Finsupp.mem_support_iff.mpr (hg q hqx (hq ▸ hQ))
    have hqT : (⟨q, hsupp⟩ : (actualRRFiniteOrdDivisor C hregular f).support) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, specializes_iff_mem_closure.mp hqx⟩
    refine Finset.mem_image.mpr ⟨⟨q, hsupp⟩, hqT, Subtype.ext ?_⟩
    rw [hFq _ hqT]
    exact hq
  have hSa := hcover α (fun q h hαq => by
    haveI := normPrimeIdealAt_isPrime C q _ h
    have h1 := normFormula_ord_pos_of_mem _ (normPrimeIdealAt_height C q _ h) hα0 hrel hαq
    rw [← hord q h] at h1
    rw [actualRRFiniteOrdDivisor_apply]
    omega)
  have hSb := hcover β (fun q h hβq => by
    haveI := normPrimeIdealAt_isPrime C q _ h
    have h1 := normFormula_ord_neg_of_mem _ (normPrimeIdealAt_height C q _ h) hβ0 hrel hβq
    rw [← hord q h] at h1
    rw [actualRRFiniteOrdDivisor_apply]
    omega)
  have hR3 := length_quot_sup_span_sub_eq_sum_of_heightOne_principal hprin (hdim _) _ hP0 hα0 hβ0
    hαP hβP _ hSa hSb
  have hinj : Set.InjOn (fun q : (actualRRFiniteOrdDivisor C hregular f).support => F q.1) T := by
    intro q hq q' hq' he
    have h1 := congrArg Subtype.val he
    simp only at h1
    rw [hFq q hq, hFq q' hq'] at h1
    exact Subtype.ext (normPrimeIdealAt_injective C _ q.1 q'.1 (hTx q hq) (hTx q' hq') h1)
  rw [Finset.sum_image hinj] at hR3
  have hR3' : ((Module.length (C.X.presheaf.stalk ((Ep).ι y))
      (C.X.presheaf.stalk ((Ep).ι y) ⧸ (primeIdealAt C p ((Ep).ι y) ⊔ Ideal.span {α}))).toNat : ℤ) -
      ((Module.length (C.X.presheaf.stalk ((Ep).ι y))
      (C.X.presheaf.stalk ((Ep).ι y) ⧸ (primeIdealAt C p ((Ep).ι y) ⊔ Ideal.span {β}))).toNat : ℤ) =
    ∑ q ∈ T, (actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) *
        ((Module.length (C.X.presheaf.stalk ((Ep).ι y))
          (C.X.presheaf.stalk ((Ep).ι y) ⧸
            (primeIdealAt C p ((Ep).ι y) ⊔ primeIdealAt C q.1 ((Ep).ι y)))).toNat : ℤ) := by
    rw [hR3]
    apply Finset.sum_congr rfl
    intro q hq
    have hqx := hTx q hq
    have hFq' := hFq q hq
    generalize F q.1 = G at hFq' ⊢
    obtain ⟨G1, hG1, hG2⟩ := G
    simp only at hFq'
    subst hFq'
    rw [actualRRFiniteOrdDivisor_apply, hord q.1 hqx]
  -- the left side, on the stalk `O_{E,y}`
  letI := (Ep).D.presheaf.algebra_section_stalk (⟨y, trivial⟩ : (⊤ : (Ep).D.Opens))
  haveI := (isAffineOpen_top (Ep).D).isLocalization_stalk (⟨y, trivial⟩ : (⊤ : (Ep).D.Opens))
  rw [normFormula_localLength_eq_ord _ ((Ep).D.presheaf.stalk y) a,
    normFormula_localLength_eq_ord _ ((Ep).D.presheaf.stalk y) b, ← hR3']
  have hφs : Function.Surjective ((Ep).ι.stalkMap y).hom := (Ep).ι.stalkMap_surjective y
  have hker := normStalkMap_ker C hregular hdim p hp y
  have hy := normGeneric_specializes C hregular hdim p hp y
  have hz : arakelovPrimeGenericCenter C (Ep) ⤳ (Ep).ι y := (Ep).ι.base.hom.map_specializes hy
  have hφβ : ((Ep).ι.stalkMap y).hom β ≠ 0 := fun h0 => hβP (hker ▸ RingHom.mem_ker.mpr h0)
  have hres := normRestriction_eq_div C (Ep) y hy hz _ α β hφβ hf
  have hΦinj := normStalkToField_injective C (Ep) y hy
  have hinjA : Function.Injective
      (algebraMap Γ((Ep).D, ⊤) (primeHorizontalGenericField C (Ep))) :=
    IsLocalization.injective _ (primeHorizontalCoordinate_denominators C (Ep))
  have hΦa : ∀ c : Γ((Ep).D, ⊤), normStalkToField C (Ep) y hy
      (algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) c) =
        algebraMap Γ((Ep).D, ⊤) (primeHorizontalGenericField C (Ep)) c :=
    fun c => normStalkToField_germ C (Ep) y hy c
  have hΦb0 : normStalkToField C (Ep) y hy
      (algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) b) ≠ 0 := by
    rw [hΦa]
    exact fun h0 => hb (hinjA (h0.trans (map_zero _).symm))
  have hΦβ0 : normStalkToField C (Ep) y hy (((Ep).ι.stalkMap y).hom β) ≠ 0 :=
    fun h0 => hφβ (hΦinj (h0.trans (map_zero _).symm))
  have hcross : algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) a *
      ((Ep).ι.stalkMap y).hom β =
      algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) b * ((Ep).ι.stalkMap y).hom α :=
    normFormula_cross_of_div (normStalkToField C (Ep) y hy) hΦinj hΦb0 hΦβ0
      (by rw [hΦa, hΦa, ← hab, hres])
  have hfinA : ∀ c : Γ((Ep).D, ⊤), c ≠ 0 →
      Ring.ord ((Ep).D.presheaf.stalk y) (algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) c)
        ≠ ⊤ := by
    intro c hc
    rw [← normFormula_localLength_eq_ord
      ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal ((Ep).D.presheaf.stalk y) c]
    haveI := normCoordinate_finite_int C (Ep)
    haveI := normCoordinate_free_int C (Ep)
    haveI : Finite (Γ((Ep).D, ⊤) ⧸ Ideal.span {c}) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by rwa [Ne, Ideal.span_singleton_eq_bot])
    exact localLength_ne_top _ _ (isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨inferInstance, isArtinian_of_finite⟩)
  have hlen : ∀ g : C.X.presheaf.stalk ((Ep).ι y),
      Module.length (C.X.presheaf.stalk ((Ep).ι y))
        (C.X.presheaf.stalk ((Ep).ι y) ⧸ (primeIdealAt C p ((Ep).ι y) ⊔ Ideal.span {g})) =
      Ring.ord ((Ep).D.presheaf.stalk y) (((Ep).ι.stalkMap y).hom g) := by
    intro g
    rw [← hker]
    exact normFormula_length_quot_sup_span_eq_ord _ hφs g
  have hfin : ∀ g : C.X.presheaf.stalk ((Ep).ι y), g ∉ primeIdealAt C p ((Ep).ι y) →
      Ring.ord ((Ep).D.presheaf.stalk y) (((Ep).ι.stalkMap y).hom g) ≠ ⊤ := by
    intro g hg
    rw [← hlen]
    exact length_quot_sup_span_ne_top (hdim _) _ hP0 hg
  have hb' : algebraMap Γ((Ep).D, ⊤) ((Ep).D.presheaf.stalk y) b ≠ 0 :=
    fun h0 => hΦb0 (by rw [h0, map_zero])
  rw [normFormula_ord_sub_eq_of_cross hb' hφβ hcross (hfinA a ha) (hfinA b hb)
    (hfin α hαP) (hfin β hβP), hlen, hlen]

/-- A point of `E_p` lying on the closure of another prime is closed (its prime is maximal). -/
theorem normPoint_isMaximal (y : (Ep).D) (q : RR.Prime C) (hqp : q ≠ p)
    (hq : q.1 ⤳ (Ep).ι y) :
    letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
    ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal.IsMaximal := by
  letI : IsIntegral (Ep).D := RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (Ep)
  letI := coordinateFinite C (Ep)
  have hP0 : ((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal ≠ ⊥ := by
    intro h
    have hz : (Ep).ι (normGenericToDivisor C (Ep) (IsLocalRing.closedPoint (CommRingCat.of
        (primeHorizontalGenericField C (Ep))))) = p.1 :=
      arakelovPrimeGenericCenter_horizontal C hregular hdim p hp
    have hyz : y ⤳ normGenericToDivisor C (Ep) (IsLocalRing.closedPoint (CommRingCat.of
        (primeHorizontalGenericField C (Ep)))) := by
      rw [ArithCoh.Faltings.CanonicalCartier.frrCanonical_specializes_iff
        (isAffineOpen_top (Ep).D) trivial trivial, h]
      exact bot_le
    have h1 := hq.trans ((Ep).ι.base.hom.map_specializes hyz)
    change q.1 ⤳ (Ep).ι _ at h1
    rw [hz] at h1
    exact hqp (Subtype.ext
      (ArithCoh.Faltings.CanonicalCartier.frrCanonical_codimOne_specializes_eq q.2 p.2 h1))
  haveI : Algebra.IsIntegral (𝓞 K) Γ((Ep).D, ⊤) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hc : (((isAffineOpen_top (Ep).D).primeIdealOf ⟨y, trivial⟩).asIdeal.comap
      (algebraMap (𝓞 K) Γ((Ep).D, ⊤))) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hr0 hrP (Algebra.IsIntegral.isIntegral r)
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (Ideal.IsPrime.isMaximal inferInstance hc)


end Local

end ArithCoh.Faltings.RR
