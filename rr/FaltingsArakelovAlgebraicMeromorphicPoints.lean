import FaltingsArakelovPrincipalArch
import FaltingsArakelovPrincipalPoints

/-! # M5b-close, algebraic ↔ meromorphic, part 1: point values of rational functions

* Generic stalk lemmas: germs of one section at two points have the same image in the function
  field (`arakelovStalk_algebraMap_germ_eq`); evaluation of a germ through a point
  `Spec ℂ → Spec L → X` is `τ ∘ ρ` (`arakelovStalkClosedPointTo_germ_of_eq`); evaluation of a
  germ through a point of an open `V` of `Y → X` is `sectionEvaluation` of the pulled-back
  section (`arakelovStalkClosedPointTo_germ_eq_sectionEvaluation`).
* **The `+1` link** `arakelovComplexPointValue_germ_eq_sectionEvaluation`:
  `arakelovComplexPointValue x (germ_U t) = sectionEvaluation q (ι^* t)` for every affine-scheme
  point `q` of an open `V ≤ ι⁻¹ U` of the complex fibre representing `x`.
* **Continuity where `f` is a unit**: `arakelovLogAbs_continuousAt_of_isUnit`.
* **The archimedean point-value link (item (c))**: for a prime horizontal divisor `E` with
  generic field `L = K ⊗ Γ(E, O_E)`, the generic point map `Spec L → C.X`
  (`arakelovPrimeGenericMap`), the ring map `ρ_E : O_{X, z_E} → L`
  (`arakelovPrimeStalkToField`), the restriction `f|_E ∈ L` (`arakelovPrimeRestriction`), and
  `arakelovLogAbs_originalPoint`: `log |f(x_i)| = log ‖τ_i (f|_E)‖`. Summed with
  `arakelovEmbedding_placeSum_eq_neg_finite`: `arakelovPrincipal_placePointLogSum_eq`
  (`Σ_w ε_w Σ_{y ∈ p_w} log |f|_w(y) = − log ∏_{v finite} ‖N_{L/K}(f|_p)‖_v`) for every
  horizontal prime `p` outside the support of `div f`.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.DRR.Divisor ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical

namespace ArithCoh.Faltings.RR

/-! ### Generic stalk lemmas -/

section GenericStalk
variable {X : Scheme.{0}}

/-- Germs of one section at two points of its domain have the same rational function. -/
theorem arakelovStalk_algebraMap_germ_eq [IsIntegral X] (U : X.Opens) (x y : X) (hx : x ∈ U)
    (hy : y ∈ U) (t : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx t) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy t) := by
  change (X.presheaf.germ U x hx ≫ X.presheaf.stalkSpecializes _).hom t =
    (X.presheaf.germ U y hy ≫ X.presheaf.stalkSpecializes _).hom t
  rw [TopCat.Presheaf.germ_stalkSpecializes, TopCat.Presheaf.germ_stalkSpecializes]

/-- Stalks of an integral scheme inject into the function field. -/
theorem arakelovStalk_eq_of_algebraMap_eq [IsIntegral X] {x : X} (s s' : X.presheaf.stalk x)
    (h : algebraMap _ X.functionField s = algebraMap _ X.functionField s') : s = s' :=
  IsFractionRing.injective (X.presheaf.stalk x) X.functionField h

/-- Transport of "regular at `x`" along an equality of points. -/
theorem arakelovStalk_exists_iff_of_eq [IsIntegral X] {x y : X} (hxy : x = y)
    (g : X.functionField) :
    (∃ s : X.presheaf.stalk x, algebraMap _ X.functionField s = g) ↔
      ∃ s : X.presheaf.stalk y, algebraMap _ X.functionField s = g := by
  subst hxy; rfl

/-- Transport of "a unit at `x`" along an equality of points. -/
theorem arakelovStalk_exists_unit_iff_of_eq [IsIntegral X] {x y : X} (hxy : x = y)
    (g : X.functionField) :
    (∃ s : X.presheaf.stalk x, IsUnit s ∧ algebraMap _ X.functionField s = g) ↔
      ∃ s : X.presheaf.stalk y, IsUnit s ∧ algebraMap _ X.functionField s = g := by
  subst hxy; rfl

/-- Every nonzero rational function is a unit of the stalk at the generic point. -/
theorem arakelovStalk_generic_isUnit [IsIntegral X] {x : X} (hx : x = genericPoint X)
    (g : X.functionFieldˣ) :
    ∃ s : X.presheaf.stalk x, IsUnit s ∧
      algebraMap _ X.functionField s = (g : X.functionField) := by
  subst hx
  refine ⟨(g : X.functionField), ?_, ?_⟩
  swap
  · change (X.presheaf.stalkSpecializes (specializes_refl (genericPoint X))).hom
      (g : X.functionField) = (g : X.functionField)
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  exact ⟨⟨(g : X.functionField), ((g⁻¹ : X.functionFieldˣ) : X.functionField), g.mul_inv,
    g.inv_mul⟩, rfl⟩

/-- Evaluation of a germ at a point factoring as `Spec ℂ → Spec L → X`. -/
theorem arakelovStalkClosedPointTo_germ_of_eq (φ : Spec (CommRingCat.of ℂ) ⟶ X) {z : X}
    {L : Type} [Field L] (ρ : X.presheaf.stalk z ⟶ CommRingCat.of L) [IsLocalHom ρ.hom]
    (τ : L →+* ℂ) (h : φ = Spec.map (ρ ≫ CommRingCat.ofHom τ) ≫ X.fromSpecStalk z)
    (U : X.Opens) (hU : φ (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U) (hz : z ∈ U)
    (t : Γ(X, U)) :
    (Scheme.stalkClosedPointTo φ).hom (X.presheaf.germ U _ hU t) =
      τ (ρ.hom (X.presheaf.germ U z hz t)) := by
  subst h
  haveI : IsLocalHom (ρ ≫ CommRingCat.ofHom τ).hom := by
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact RingHom.isLocalHom_comp _ _
  have h2 := congrArg (fun g => g.hom t)
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (ρ ≫ CommRingCat.ofHom τ) U hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
  exact h2

/-- `sectionEvaluation` as an `appLE`. -/
theorem arakelovSectionEvaluation_appLE {Z : Scheme.{0}}
    (f : Z ⟶ Spec (CommRingCat.of ℂ)) {U : Z.Opens}
    (Q : AffineSchemePoint f U) :
    U.topIso.inv ≫ Q.val.appTop =
      (Q.val ≫ U.ι).appLE U ⊤ (by
        intro x _
        exact (Q.val x).property) := by
  have hU : U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE] <;> rfl
  have hQ : Q.val.appTop = Q.val.appLE ⊤ ⊤ le_rfl :=
    Scheme.Hom.app_eq_appLE Q.val
  rw [hU, hQ, Scheme.Hom.appLE_comp_appLE]

/-- Evaluation of a germ at a point of an open `V` of `Y → X` is `sectionEvaluation` of the
pulled-back section. -/
theorem arakelovStalkClosedPointTo_germ_eq_sectionEvaluation {Y : Scheme.{0}} (ι : Y ⟶ X)
    (π : Y ⟶ Spec (CommRingCat.of ℂ)) (V : Y.Opens) (q : AffineSchemePoint π V)
    (U : X.Opens) (hV : V ≤ ι ⁻¹ᵁ U)
    (hU : ((q.val ≫ V.ι) ≫ ι) (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U)
    (t : Γ(X, U)) :
    (Scheme.stalkClosedPointTo ((q.val ≫ V.ι) ≫ ι)).hom (X.presheaf.germ U _ hU t) =
      AffineSchemePoint.sectionEvaluation π q (ι.appLE U V hV t) := by
  have key : X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo ((q.val ≫ V.ι) ≫ ι) =
      ι.appLE U V hV ≫ V.topIso.inv ≫ q.val.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.germ_stalkClosedPointTo, ← Category.assoc V.topIso.inv,
      arakelovSectionEvaluation_appLE, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
    simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      Category.assoc]
    rfl
  exact congrArg (fun g => g.hom t) key

end GenericStalk

/-! ### Germ values on the complex fibre -/

section Fibre
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ)

local instance arakelovMeroTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- **The `+1` link.** The value of a germ at a complex point is the evaluation, at any affine
representative of the point, of the section pulled back to the complex fibre. -/
theorem arakelovComplexPointValue_germ_eq_sectionEvaluation (x : ComplexRationalPoint C σ)
    (U : C.X.Opens) (hU : arakelovComplexPointCenter C σ x ∈ U) (t : Γ(C.X, U))
    (V : (complexFibre C σ).Opens) (hV : V ≤ complexFibreι C σ ⁻¹ᵁ U)
    (q : ComplexFibreAffinePoint C σ V)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ V q = x) :
    arakelovComplexPointValue C σ x (C.X.presheaf.germ U _ hU t) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q
        ((complexFibreι C σ).appLE U V hV t) := by
  subst hq
  exact arakelovStalkClosedPointTo_germ_eq_sectionEvaluation (complexFibreι C σ)
    (complexFibreMap C σ) V q U hV hU t

/-- The centre of a complex point is the image of its underlying point. -/
theorem arakelovComplexPointCenter_eq (x : ComplexRationalPoint C σ) :
    arakelovComplexPointCenter C σ x = complexFibreι C σ (x.val default) := by
  unfold arakelovComplexPointCenter ComplexRationalPoint.toArithmetic
  rw [Scheme.Hom.comp_apply]
  congr 2
  exact Subsingleton.elim _ _

variable [IsIntegral C.X]

/-- `log |g(x)|` through any regular germ of `g` at the centre of `x`. -/
theorem arakelovLogAbs_eq_of_germ (g : C.X.functionField) (x : ComplexRationalPoint C σ)
    (s : C.X.presheaf.stalk (arakelovComplexPointCenter C σ x))
    (hs : algebraMap _ C.X.functionField s = g) :
    arakelovLogAbs C σ g x = Real.log ‖arakelovComplexPointValue C σ x s‖ := by
  have h : ∃ s : C.X.presheaf.stalk (arakelovComplexPointCenter C σ x),
      algebraMap _ C.X.functionField s = g := ⟨s, hs⟩
  unfold arakelovLogAbs
  rw [dif_pos h, arakelovStalk_eq_of_algebraMap_eq _ s (h.choose_spec.trans hs.symm)]

/-- **Continuity of `log |g|` at a point where `g` is a unit.** -/
theorem arakelovLogAbs_continuousAt_of_isUnit (g : C.X.functionField)
    (x : ComplexRationalPoint C σ) (s : C.X.presheaf.stalk (arakelovComplexPointCenter C σ x))
    (hs : IsUnit s) (hsg : algebraMap _ C.X.functionField s = g) :
    ContinuousAt (arakelovLogAbs C σ g) x := by
  obtain ⟨U, hxU, t, rfl⟩ := C.X.presheaf.germ_exist _ s
  set U' := C.X.basicOpen t with hU'def
  have hxU' : arakelovComplexPointCenter C σ x ∈ U' :=
    (Scheme.mem_basicOpen C.X t _ hxU).mpr hs
  let t' : Γ(C.X, U') := C.X.presheaf.map (homOfLE (C.X.basicOpen_le t)).op t
  have ht'u : IsUnit t' := C.X.toRingedSpace.isUnit_res_basicOpen t
  have hgerm : ∀ (y : C.X) (hy : y ∈ U'),
      algebraMap _ C.X.functionField (C.X.presheaf.germ U' y hy t') = g := by
    intro y hy
    rw [← hsg]
    have hres : C.X.presheaf.germ U' y hy t' = C.X.presheaf.germ U y (C.X.basicOpen_le t hy) t :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hres]
    exact arakelovStalk_algebraMap_germ_eq U y _ _ hxU t
  let W : (complexFibre C σ).Opens := complexFibreι C σ ⁻¹ᵁ U'
  have hxW : x.val default ∈ W := by
    change complexFibreι C σ (x.val default) ∈ U'
    rw [← arakelovComplexPointCenter_eq]; exact hxU'
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVW⟩ :=
    (complexFibre C σ).isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  let V' : (complexFibre C σ).Opens := V
  have hVW' : V' ≤ W := hVW
  have hVaff' : IsAffineOpen V' := hVaff
  let q0 := complexRationalPointLift C σ V' x hxV
  have hq0 : ComplexFibreAffinePoint.toComplexRationalPoint C σ V' q0 = x :=
    complexRationalPointLift_inclusion C σ V' x hxV
  have hemb := ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ V' hVaff'
  let T := (complexFibreι C σ).appLE U' V' hVW' t'
  have hTu : IsUnit T := ht'u.map _
  have hcenter : ∀ q : ComplexFibreAffinePoint C σ V',
      arakelovComplexPointCenter C σ
        (ComplexFibreAffinePoint.toComplexRationalPoint C σ V' q) ∈ U' := by
    intro q
    rw [arakelovComplexPointCenter_eq]
    exact hVW' ((q.val default).property)
  have hfun : (arakelovLogAbs C σ g ∘ ComplexFibreAffinePoint.toComplexRationalPoint C σ V') =
      fun q => Real.log ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q T‖ := by
    funext q
    rw [Function.comp_apply, arakelovLogAbs_eq_of_germ C σ g _ _ (hgerm _ (hcenter q)),
      arakelovComplexPointValue_germ_eq_sectionEvaluation C σ _ U' _ t' V' hVW' q rfl]
  have hne : ∀ q : ComplexFibreAffinePoint C σ V',
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q T ≠ 0 := by
    intro q
    unfold AffineSchemePoint.sectionEvaluation
    exact (hTu.map _).ne_zero
  have hcont : Continuous
      (fun q => Real.log ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q T‖) :=
    ((AffineSchemePoint.continuous_sectionEvaluation (complexFibreMap C σ) T).norm).log
      (fun q => norm_ne_zero_iff.mpr (hne q))
  rw [← hq0]
  apply hemb.continuousAt_iff.mp
  rw [hfun]
  exact hcont.continuousAt

end Fibre

/-! ### The archimedean point-value link along a prime horizontal divisor -/

section PrimeDivisor
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra
local instance arakelovMeroGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance arakelovMeroGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance arakelovMeroGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- The generic point of `E` as a morphism `Spec L → C.X`, `L = K ⊗ Γ(E, O_E)`. -/
def arakelovPrimeGenericMap :
    Spec (CommRingCat.of (primeHorizontalGenericField C E)) ⟶ C.X :=
  (primeHorizontalGenericAffineIso C E).inv ≫
    pullback.snd (genericBaseMap K) (E.ι ≫ C.f) ≫ E.ι

/-- Its image point `z_E`. -/
def arakelovPrimeGenericCenter : C.X :=
  arakelovPrimeGenericMap C E
    (IsLocalRing.closedPoint (CommRingCat.of (primeHorizontalGenericField C E)))

/-- The ring map `ρ_E : O_{X, z_E} → L`. -/
def arakelovPrimeStalkToField :
    C.X.presheaf.stalk (arakelovPrimeGenericCenter C E) ⟶
      CommRingCat.of (primeHorizontalGenericField C E) :=
  Scheme.stalkClosedPointTo (arakelovPrimeGenericMap C E)

instance arakelovPrimeStalkToField_isLocalHom :
    IsLocalHom (arakelovPrimeStalkToField C E).hom :=
  Scheme.isLocalHom_stalkClosedPointTo _

variable [IsIntegral C.X]

/-- The restriction `f|_E ∈ L` of a rational function (`ρ_E` of a regular germ of `f`, or the
inverse of `ρ_E` of a regular germ of `f⁻¹`, or `0`). -/
def arakelovPrimeRestriction (g : C.X.functionField) : primeHorizontalGenericField C E :=
  if h : ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
      algebraMap _ C.X.functionField s = g then
    (arakelovPrimeStalkToField C E).hom h.choose
  else if h' : ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
      algebraMap _ C.X.functionField s = g⁻¹ then
    ((arakelovPrimeStalkToField C E).hom h'.choose)⁻¹
  else 0

variable (σ : K →+* ℂ)

omit [IsIntegral C.X] in
/-- Every original complex point of `E` factors as `Spec ℂ → Spec L → C.X` through `τ_i`. -/
theorem arakelovOriginalPoint_toArithmetic :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      ComplexRationalPoint.toArithmetic C σ (primeHorizontalOriginalPoint C E σ i) =
        Spec.map (CommRingCat.ofHom (primeHorizontalEmbedding K
          (primeHorizontalGenericField C E) i).toRingHom) ≫ arakelovPrimeGenericMap C E := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  have hkey : (primeHorizontalOriginalComplexAffineIso C E σ).inv ≫
      pullback.snd (complexEmbeddingMap K σ) (pullback.fst (genericBaseMap K) (E.ι ≫ C.f)) =
      pullback.snd _ _ ≫ (primeHorizontalGenericAffineIso C E).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    erw [primeHorizontalOriginalComplexAffineIso_snd C E σ]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (primeHorizontalComplexPoint K (primeHorizontalGenericField C E) i ≫
    (primeHorizontalOriginalComplexAffineIso C E σ).inv ≫
      primeHorizontalOriginalComplexInclusion C E σ) ≫ complexFibreι C σ = _
  simp only [Category.assoc, primeHorizontalOriginalComplexInclusion_arithmetic]
  rw [reassoc_of% hkey, primeHorizontalComplexPoint_snd_assoc]
  rfl

omit [IsIntegral C.X] in
/-- The centre of every original complex point of `E` is `z_E`. -/
theorem arakelovOriginalPoint_center_eq_generic :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i) =
        arakelovPrimeGenericCenter C E := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i
  unfold arakelovComplexPointCenter arakelovPrimeGenericCenter
  rw [arakelovOriginalPoint_toArithmetic C E σ i, Scheme.Hom.comp_apply, Spec_closedPoint]

omit [IsIntegral C.X] in
/-- **Germ values at the original points**: `value_{x_i}(germ_U t) = τ_i (ρ_E (germ_U t))`. -/
theorem arakelovComplexPointValue_originalPoint_germ :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E)) (U : C.X.Opens)
      (hU : arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i) ∈ U)
      (hz : arakelovPrimeGenericCenter C E ∈ U) (t : Γ(C.X, U)),
      arakelovComplexPointValue C σ (primeHorizontalOriginalPoint C E σ i)
          (C.X.presheaf.germ U _ hU t) =
        primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
          ((arakelovPrimeStalkToField C E).hom (C.X.presheaf.germ U _ hz t)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i U hU hz t
  have h : ComplexRationalPoint.toArithmetic C σ (primeHorizontalOriginalPoint C E σ i) =
      Spec.map (arakelovPrimeStalkToField C E ≫ CommRingCat.ofHom
        (primeHorizontalEmbedding K (primeHorizontalGenericField C E) i).toRingHom) ≫
        C.X.fromSpecStalk (arakelovPrimeGenericCenter C E) := by
    rw [arakelovOriginalPoint_toArithmetic C E σ i, Spec.map_comp, Category.assoc]
    congr 1
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (arakelovPrimeGenericMap C E)).symm
  exact arakelovStalkClosedPointTo_germ_of_eq _ (arakelovPrimeStalkToField C E)
    (primeHorizontalEmbedding K (primeHorizontalGenericField C E) i).toRingHom h U hU hz t

/-- The value at `x_i` of any germ at its centre is `τ_i ∘ ρ_E` of the germ at `z_E` with the
same rational function. -/
theorem arakelovComplexPointValue_originalPoint :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E))
      (s : C.X.presheaf.stalk
        (arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i)))
      (s' : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E)),
      algebraMap _ C.X.functionField s = algebraMap _ C.X.functionField s' →
      arakelovComplexPointValue C σ (primeHorizontalOriginalPoint C E σ i) s =
        primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
          ((arakelovPrimeStalkToField C E).hom s') := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i s s' hss'
  have hc := arakelovOriginalPoint_center_eq_generic C E σ i
  obtain ⟨U, hxU, t, rfl⟩ := C.X.presheaf.germ_exist _ s
  have hz : arakelovPrimeGenericCenter C E ∈ U := hc ▸ hxU
  rw [arakelovComplexPointValue_originalPoint_germ C E σ i U hxU hz t]
  congr 2
  apply arakelovStalk_eq_of_algebraMap_eq
  rw [← hss']
  exact arakelovStalk_algebraMap_germ_eq U _ _ hz hxU t

/-- Transfer of a germ from the centre of `x_i` to `z_E`. -/
theorem arakelovOriginalPoint_exists_transfer :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E)) (g : C.X.functionField),
      (∃ s : C.X.presheaf.stalk
          (arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i)),
          algebraMap _ C.X.functionField s = g) ↔
        ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
          algebraMap _ C.X.functionField s = g := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i g
  exact arakelovStalk_exists_iff_of_eq (arakelovOriginalPoint_center_eq_generic C E σ i) g

/-- **The archimedean point-value link**: `log |g(x_i)| = log ‖τ_i (g|_E)‖`. -/
theorem arakelovLogAbs_originalPoint :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E)) (g : C.X.functionField),
      arakelovLogAbs C σ g (primeHorizontalOriginalPoint C E σ i) =
        Real.log ‖primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
          (arakelovPrimeRestriction C E g)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i g
  unfold arakelovLogAbs arakelovPrimeRestriction
  by_cases h1 : ∃ s : C.X.presheaf.stalk
      (arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i)),
      algebraMap _ C.X.functionField s = g
  · have h1' := (arakelovOriginalPoint_exists_transfer C E σ i g).mp h1
    rw [dif_pos h1, dif_pos h1', arakelovComplexPointValue_originalPoint C E σ i _ _
      (h1.choose_spec.trans h1'.choose_spec.symm)]
  · have h1' : ¬ ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
        algebraMap _ C.X.functionField s = g :=
      fun h => h1 ((arakelovOriginalPoint_exists_transfer C E σ i g).mpr h)
    rw [dif_neg h1, dif_neg h1']
    by_cases h2 : ∃ s : C.X.presheaf.stalk
        (arakelovComplexPointCenter C σ (primeHorizontalOriginalPoint C E σ i)),
        algebraMap _ C.X.functionField s = g⁻¹
    · have h2' := (arakelovOriginalPoint_exists_transfer C E σ i g⁻¹).mp h2
      rw [dif_pos h2, dif_pos h2', arakelovComplexPointValue_originalPoint C E σ i _ _
        (h2.choose_spec.trans h2'.choose_spec.symm), map_inv₀, norm_inv, Real.log_inv]
    · have h2' : ¬ ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
          algebraMap _ C.X.functionField s = g⁻¹ :=
        fun h => h2 ((arakelovOriginalPoint_exists_transfer C E σ i g⁻¹).mpr h)
      rw [dif_neg h2, dif_neg h2', map_zero, norm_zero, Real.log_zero]

/-- The restriction of a function that is a unit at `z_E` is nonzero. -/
theorem arakelovPrimeRestriction_ne_zero_of_isUnit (g : C.X.functionField)
    (s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E)) (hs : IsUnit s)
    (hsg : algebraMap _ C.X.functionField s = g) :
    arakelovPrimeRestriction C E g ≠ 0 := by
  have h : ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
      algebraMap _ C.X.functionField s = g := ⟨s, hsg⟩
  unfold arakelovPrimeRestriction
  rw [dif_pos h, arakelovStalk_eq_of_algebraMap_eq _ s (h.choose_spec.trans hsg.symm)]
  exact (hs.map _).ne_zero

/-- `Σ_{y ∈ E_σ} log |g(y)| = Σ_i log ‖τ_i (g|_E)‖`. -/
theorem arakelovOrderedPoints_logSum (g : C.X.functionField) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
      Fintype.ofFinite _
    ((primeHorizontalOrderedPoints C E σ).map fun y => arakelovLogAbs C σ g y).sum =
      ∑ i : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
        Real.log ‖primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
          (arakelovPrimeRestriction C E g)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  unfold primeHorizontalOrderedPoints
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, arakelovLogAbs_originalPoint C E σ]
  exact Equiv.sum_comp (Fintype.equivFin _).symm
    (fun i => Real.log ‖primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
      (arakelovPrimeRestriction C E g)‖)

omit [IsIntegral C.X] in
/-- There is at least one original point. -/
theorem arakelovPrimePointIndex_nonempty :
    letI : Algebra K ℂ := σ.toAlgebra
    Nonempty (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  rw [← Fintype.card_pos_iff, primeHorizontalPointIndex_card K _ σ]
  exact Module.finrank_pos

include σ in
/-- If `range E.ι = closure {z}`, then `z_E = z`. -/
theorem arakelovPrimeGenericCenter_eq (z : C.X) (hz : Set.range E.ι.base = closure {z}) :
    arakelovPrimeGenericCenter C E = z := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨i⟩ := arakelovPrimePointIndex_nonempty C E σ
  rw [← arakelovOriginalPoint_center_eq_generic C E σ i]
  exact arakelovOriginalPoint_center C E σ z hz i

end PrimeDivisor

/-! ### Horizontal primes: the archimedean half of item (c) -/

section Primes
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] coordinateAlgebra

/-- The generic point of `horizontalCartier p` is `p`. -/
theorem arakelovPrimeGenericCenter_horizontal (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    arakelovPrimeGenericCenter C (RR.horizontalCartier C hregular hdim p hp) = p.1 := by
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact arakelovPrimeGenericCenter_eq C _ w.embedding p.1 (RR.primeImmersion_range C p)

/-- Off the support of `div f`, the restriction `f|_p` is nonzero. -/
theorem arakelovPrimeRestriction_ne_zero (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
    arakelovPrimeRestriction C (RR.horizontalCartier C hregular hdim p hp)
      (f : C.X.functionField) ≠ 0 := by
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
  have h0 : actualRRFiniteOrdDivisor C hregular f p = 0 := Finsupp.notMem_support_iff.mp hpf
  rw [actualRRFiniteOrdDivisor_apply] at h0
  obtain ⟨u, hu⟩ := (frrCanonicalOrdAt_eq_zero_iff p.2 f).mp h0
  have hunit : ∃ s : C.X.presheaf.stalk p.1, IsUnit s ∧
      algebraMap _ C.X.functionField s = (f : C.X.functionField) := ⟨u, u.isUnit, hu.symm⟩
  obtain ⟨s, hs, hsf⟩ := (arakelovStalk_exists_unit_iff_of_eq
    (arakelovPrimeGenericCenter_horizontal C hregular hdim p hp).symm _).mp hunit
  exact arakelovPrimeRestriction_ne_zero_of_isUnit C _ _ s hs hsf

/-- `Σ_{y ∈ p_w} log |f|_w(y) = Σ_i log ‖τ_i (f|_p)‖`. -/
theorem arakelovPrincipalPointLogSum_eq_embeddings (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) (w : InfinitePlace K) :
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
    letI := primeHorizontalGenericField_finite C (RR.horizontalCartier C hregular hdim p hp)
    letI := primeHorizontalGenericField_separable C (RR.horizontalCartier C hregular hdim p hp)
    letI : Algebra K ℂ := w.embedding.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K
      (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim p hp))) :=
      Fintype.ofFinite _
    arakelovPrincipalPointLogSum C hregular hdim f p hp w =
      ∑ i : primeHorizontalPointIndex K
          (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim p hp)),
        Real.log ‖primeHorizontalEmbedding K
          (primeHorizontalGenericField C (RR.horizontalCartier C hregular hdim p hp)) i
            (arakelovPrimeRestriction C (RR.horizontalCartier C hregular hdim p hp)
              (f : C.X.functionField))‖ := by
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  exact arakelovOrderedPoints_logSum C _ w.embedding _

/-- **The archimedean half of `ArakelovPrincipalFiniteProduct`**: off the support of `div f`,
`Σ_w ε_w Σ_{y ∈ p_w} log |f|_w(y) = − log ∏_{v finite} ‖N_{K(p)/K}(f|_p)‖_v`. -/
theorem arakelovPrincipal_placePointLogSum_eq (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C hregular hdim p hp
    letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
    ∑ w : InfinitePlace K, (w.mult : ℝ) * arakelovPrincipalPointLogSum C hregular hdim f p hp w =
      -Real.log (ArithCoh.Faltings.Calculus.principalFiniteMass (Algebra.norm K
        (arakelovPrimeRestriction C (RR.horizontalCartier C hregular hdim p hp)
          (f : C.X.functionField)))) := by
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  letI := primeHorizontalGenericField_field C (RR.horizontalCartier C hregular hdim p hp)
  letI := primeHorizontalGenericField_finite C (RR.horizontalCartier C hregular hdim p hp)
  letI := primeHorizontalGenericField_separable C (RR.horizontalCartier C hregular hdim p hp)
  rw [← arakelovEmbedding_placeSum_eq_neg_finite _ _
    (arakelovPrimeRestriction_ne_zero C hregular hdim f p hp hpf)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [arakelovPrincipalPointLogSum_eq_embeddings C hregular hdim f p hp w]

end Primes

end ArithCoh.Faltings.RR
