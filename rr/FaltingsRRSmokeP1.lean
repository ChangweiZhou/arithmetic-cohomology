import FaltingsRRFinalTheorem
import RequestProject.Projective.KrullDimCover

/-! # Smoke test (roadmap M1): `faltingsRiemannRoch` on ℙ¹ over 𝓞 K

This file instantiates the hypotheses of
`ArithCoh.Faltings.RiemannRochConstruction.faltingsRiemannRoch` for the projective line
`ℙ¹_{𝓞 K} = Proj 𝓞K[X₀,X₁]` and applies the theorem.

Instantiated here (no `sorry`, no new axiom):
* `C := curve K`: ℙ¹ with the identity embedding and the empty regular-equation atlas. This
  is the data of `ArithCoh.SerreLambda.p1SerreLCICurve`; that module and its import
  `RequestProject.Projective.P1Structure` (source commit 51a6c85c6) do not build on the
  current Mathlib (missing `RingHom.Flat`/`RingHom.FiniteType` imports), so the needed
  declarations of `P1Structure`, `P1Fiber` and `P1SerreGeometricSetup` are ported below
  under `ArithCoh.Faltings.RR.P1` (proofs unchanged up to the `p1Struct ↦ struct` rename).
* `IsIntegral C.X` (`p1_isIntegral`), `hregular` (`p1_regular`), `hdim` (`p1_dim_le_two`),
  over any Dedekind domain, via the stalks `R[X]_Q` and Krull's height theorem.
* `hSmooth` (`curve_genericSmooth`): `R[X]` is standard smooth of relative dimension one.
* `P`, `A`: the constructed finite frame partitions and smooth area densities.
* `ν0`: the ℓ¹ norm in a chosen basis (`basisL1Norm`), positive and homogeneous.
* `omega_rel := -2·[∞]`, with `∞ = [0:1]` the generic point of the ∞-section `X₀ = 0`.
* `σ`: an arbitrary complex embedding.
* `hGI` (`curve_geometricallyIrreducible`): both charts base change to `𝔸¹_L`, and they meet.
* `O(-1) ⊗ O(-1) ≅ O(-2)` (`p1TwistTensorIso`), from the existing `chartTensorIso`.

Left open, as the single explicit hypothesis of `faltingsRiemannRoch_P1_of_infinityIdeal`:
* `InfinityIdealObstruction K := O(-[∞]) ≅ O(-1)` (ideal sheaf of the closure of `∞` vs. the
  glued twist). `eOmega` is built from it, `p1TwistTensorIso` and `omegaAdjIso`.
`faltingsRiemannRoch_P1_of_eOmega` takes `eOmega` itself as its only hypothesis.
-/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField HomogeneousLocalization Topology
open ArithCoh.P1Geom ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction

local macro "frLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR.P1

section Ring
open MvPolynomial
universe u
variable (R : Type u) [CommRing R]

/-- `R ≃+* (R[X₀,X₁])₀`. -/
def constZeroEquiv : R ≃+* P1Grading R 0 :=
  RingEquiv.ofBijective (constZero (R := R))
    ⟨fun _ _ h => C_injective _ _ (congrArg Subtype.val h), fun b =>
      ⟨coeff 0 b.1, Subtype.ext ((mem_grading_zero_iff b.1).1 b.2).symm⟩⟩

/-- The structure morphism `ℙ¹_R ⟶ Spec R`. -/
def struct : P1Proj R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (P1Grading R) ≫ Spec.map (CommRingCat.ofHom (constZero (R := R)))


instance : IsIso (Spec.map (CommRingCat.ofHom (constZero (R := R)))) := by
  have : IsIso (CommRingCat.ofHom (constZero (R := R))) :=
    (constZeroEquiv R).toCommRingCatIso.isIso_hom
  infer_instance

lemma iSup_U_eq_top :
    (⨆ i : Fin 2, Proj.basicOpen (P1Grading R) (Xc i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (P1Grading R) (Xc (R := R)) (fun i => ⟨1, Xc_mem i⟩)
    adjoin_Xc_eq_top

lemma flat_cst {i j : Fin 2} (hij : i ≠ j) : (cst (R := R) (Xc i)).Flat := by
  have h : cst (R := R) (Xc i) =
      (chartEquiv (R := R) i j hij).symm.toRingHom.comp Polynomial.C := by
    refine RingHom.ext fun r => ?_
    apply (chartEquiv (R := R) i j hij).injective
    simp
  rw [h]
  refine RingHom.Flat.comp ?_ ?_
  · change (algebraMap R (Polynomial R)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  · exact RingHom.Flat.of_bijective (chartEquiv (R := R) i j hij).symm.bijective

instance struct_flat : Flat (struct R) := by
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Flat) _ (iSup_U_eq_top R)]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat)
    (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).inv, struct,
    ← Category.assoc, ← Category.assoc, ← Proj.awayι, Proj.awayι_toSpecZero, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @Flat)]
  change (cst (R := R) (Xc i)).Flat
  fin_cases i
  · exact flat_cst R zero_ne_one_fin2
  · exact flat_cst R one_ne_zero_fin2

lemma basicOpen_ι_struct (i : Fin 2) :
    (Proj.basicOpen (P1Grading R) (Xc i)).ι ≫ struct R =
      Proj.basicOpenToSpec (P1Grading R) (Xc i) ≫
        Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i))) := by
  have h : (Proj.basicOpen (P1Grading R) (Xc i)).ι =
      (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom ≫
        Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [h, struct, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    Proj.basicOpenIsoSpec_hom]
  rfl

/-- The fibre of `Spec R[t] → Spec R` over any prime has Krull dimension one. -/
theorem polyFiber_dim (p : PrimeSpectrum R) :
    topologicalKrullDim (PrimeSpectrum.comap (algebraMap R (Polynomial R)) ⁻¹' {p}) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
      (PrimeSpectrum.preimageHomeomorphFiber R (Polynomial R) p).isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← ringKrullDim_eq_of_ringEquiv (polyEquivTensor R p.asIdeal.ResidueField).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

variable {R}

abbrev chartPt {i j : Fin 2} (hij : i ≠ j) (q : PrimeSpectrum (Polynomial R)) :
    PrimeSpectrum (Away (P1Grading R) (Xc i)) :=
  PrimeSpectrum.comap (chartEquiv (R := R) i j hij).toRingHom q

abbrev chartPt' {i j : Fin 2} (hij : i ≠ j) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    PrimeSpectrum (Polynomial R) :=
  PrimeSpectrum.comap (chartEquiv (R := R) i j hij).symm.toRingHom P

lemma cst_eq_comp {i j : Fin 2} (hij : i ≠ j) :
    cst (R := R) (Xc i) = (chartEquiv (R := R) i j hij).symm.toRingHom.comp Polynomial.C := by
  refine RingHom.ext fun r => ?_
  apply (chartEquiv (R := R) i j hij).injective
  simp

lemma comap_C_chartPt' {i j : Fin 2} (hij : i ≠ j) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    PrimeSpectrum.comap (algebraMap R (Polynomial R)) (chartPt' hij P) =
      PrimeSpectrum.comap (cst (R := R) (Xc i)) P := by
  rw [cst_eq_comp hij]
  rfl

lemma comap_cst_chartPt {i j : Fin 2} (hij : i ≠ j) (q : PrimeSpectrum (Polynomial R)) :
    PrimeSpectrum.comap (cst (R := R) (Xc i)) (chartPt hij q) =
      PrimeSpectrum.comap (algebraMap R (Polynomial R)) q := by
  rw [cst_eq_comp hij]
  ext1
  change Ideal.comap _ (Ideal.comap _ _) = _
  rw [Ideal.comap_comap]
  congr 1
  refine RingHom.ext fun r => ?_
  simp

lemma struct_basicOpenIsoSpec (i : Fin 2) (x : Proj.basicOpen (P1Grading R) (Xc i)) :
    Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i)))
        ((Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom x) =
      struct R x.1 := by
  have h := basicOpen_ι_struct R i
  rw [← Proj.basicOpenIsoSpec_hom (P1Grading R) (Xc i) (Xc_mem i) one_pos] at h
  have := congrArg (fun g => g x) h
  simpa only [Scheme.Hom.comp_apply] using this.symm

lemma struct_awayι (i : Fin 2) (P : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    struct R (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos P) =
      PrimeSpectrum.comap (cst (R := R) (Xc i)) P := by
  have h := Proj.awayι_toSpecZero (P1Grading R) (Xc i) (Xc_mem i) one_pos
  have := congrArg (fun g => (g ≫ Spec.map (CommRingCat.ofHom (constZero (R := R)))) P) h
  simpa only [Scheme.Hom.comp_apply, ← Spec.map_comp] using this

/-- The fibres of `ℙ¹_R → Spec R` have topological Krull dimension one. -/
theorem struct_fiber_dim (s : Spec (CommRingCat.of R)) :
    topologicalKrullDim ((struct R).fiber s) = 1 := by
  set f := struct R
  rw [IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo s).isHomeomorph]
  set F : Set (P1Proj R) := f ⁻¹' {s}
  set V : Fin 2 → Set F := fun i => {x | x.1 ∈ Proj.basicOpen (P1Grading R) (Xc i)}
  have hVopen : ∀ i, IsOpen (V i) := fun i =>
    (Proj.basicOpen (P1Grading R) (Xc i)).isOpen.preimage continuous_subtype_val
  have hVcov : ∀ x : F, ∃ i, x ∈ V i := by
    intro x
    have hx : x.1 ∈ (⊤ : (P1Proj R).Opens) := trivial
    rw [← iSup_U_eq_top R] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨i, hi⟩
  set G : Set (PrimeSpectrum (Polynomial R)) :=
    PrimeSpectrum.comap (algebraMap R (Polynomial R)) ⁻¹' {s}
  have hV : ∀ (i j : Fin 2) (hij : i ≠ j), topologicalKrullDim (V i) ≤ 1 := by
    intro i j hij
    let U := Proj.basicOpen (P1Grading R) (Xc i)
    let β := (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).hom
    let m : V i → U.toScheme := fun x => ⟨x.1.1, x.2⟩
    have hm : IsInducing m := by
      rw [← IsInducing.of_comp_iff (g := (Subtype.val : U → P1Proj R)) IsInducing.subtypeVal]
      exact (IsInducing.subtypeVal.comp IsInducing.subtypeVal :
        IsInducing ((Subtype.val : F → P1Proj R) ∘ (Subtype.val : V i → F)))
    let g : V i → PrimeSpectrum (Polynomial R) := fun x => chartPt' hij (β (m x))
    have hg : IsInducing g :=
      (PrimeSpectrum.homeomorphOfRingEquiv (chartEquiv (R := R) i j hij)).isInducing.comp
        (β.isOpenEmbedding.isInducing.comp hm)
    have hgG : ∀ x, g x ∈ G := by
      intro x
      change PrimeSpectrum.comap _ (chartPt' hij (β (m x))) = s
      rw [comap_C_chartPt']
      exact (struct_basicOpenIsoSpec i (m x)).trans x.1.2
    have := _root_.IsInducing.topologicalKrullDim_le (hg.codRestrict hgG)
    rw [← polyFiber_dim R s]
    exact this
  have hlow : 1 ≤ topologicalKrullDim F := by
    let ι0 := Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos
    let g : G → P1Proj R := fun q => ι0 (chartPt zero_ne_one_fin2 q.1)
    have hg : IsInducing g :=
      ι0.isOpenEmbedding.isInducing.comp
        ((PrimeSpectrum.homeomorphOfRingEquiv
          (chartEquiv (R := R) 0 1 zero_ne_one_fin2).symm).isInducing.comp
          IsInducing.subtypeVal)
    have hgF : ∀ q, g q ∈ F := by
      intro q
      change struct R (ι0 _) = s
      rw [struct_awayι, comap_cst_chartPt]
      exact q.2
    have := _root_.IsInducing.topologicalKrullDim_le (hg.codRestrict hgF)
    rw [← polyFiber_dim R s]
    exact this
  refine le_antisymm ?_ hlow
  refine (ArithCoh.Projective.topologicalKrullDim_le_iSup_of_open_cover V hVopen hVcov).trans ?_
  refine iSup_le fun i => ?_
  fin_cases i
  · exact hV 0 1 zero_ne_one_fin2
  · exact hV 1 0 one_ne_zero_fin2

end Ring

section Curve
variable (K : Type) [Field K] [NumberField K]

/-- The actual projective line over `𝓞 K` as an LCI projective flat relative curve, with
the identity projective embedding and the empty regular-equation atlas. Same data as
`ArithCoh.SerreLambda.p1SerreLCICurve` (whose module does not build on this Mathlib). -/
def curve : LCIProjectiveFlatRelativeCurve K where
  X := P1Proj (𝓞 K)
  f := struct (𝓞 K)
  dimension := 1
  embedding := 𝟙 _
  closed := inferInstance
  overBase := by rw [Category.id_comp]; rfl
  flat := inferInstance
  relDimOne := struct_fiber_dim
  codimension := 0
  codimension_add_one := rfl
  regularImmersion := identityRegularImmersionAtlas _

/-- The empty conormal frame has determinant one. -/
def normalDeterminantIso :
    arithmeticNormalDeterminant (curve K) ≅
      SheafOfModules.unit (P1Proj (𝓞 K)).ringCatSheaf :=
  chartOneIso (conormalCover (curve K))
    (normalDeterminantCocycle (conormalCover (curve K))
      (conormalCoordinates (curve K)))
    (fun _ _ => by
      letI : IsEmpty (Fin (curve K).codimension) := by
        change IsEmpty (Fin 0)
        infer_instance
      exact Matrix.det_isEmpty)
    (curve K).regularImmersion.cover

/-- Identity pullback of the standard ambient canonical twist. -/
def ambientCanonicalIso :
    arithmeticAmbientCanonical (curve K) ≅ P1Twist (𝓞 K) (-2) :=
  (Scheme.Modules.pullbackId _).app (omegaPN (𝓞 K) 1) ≪≫ omegaPN_p1_iso (𝓞 K)

/-- `omegaAdj` of the ℙ¹ curve is `O(-2)`. -/
def omegaAdjIso : omegaAdj (curve K) ≅ P1Twist (𝓞 K) (-2) :=
  sheafTensorIso (normalDeterminantIso K) (ambientCanonicalIso K) ≪≫
    sheafTensorLeftUnitIso _

end Curve


section Smooth
universe v
variable (R : Type v) [CommRing R]

/-- `R[X]` is standard smooth of relative dimension one over `R`: one variable, no
relation, empty Jacobian. -/
theorem polynomial_isStandardSmoothOfRelativeDimension_one :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) := by
  let v : PEmpty.{1} → MvPolynomial PUnit.{1} R := PEmpty.elim
  let P0 : Algebra.PreSubmersivePresentation R
      (MvPolynomial PUnit.{1} R ⧸ Ideal.span (Set.range v)) PUnit.{1} PEmpty.{1} :=
    Algebra.PreSubmersivePresentation.naive (v := v) PEmpty.elim (fun a => a.elim)
  have hjac : IsUnit P0.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one
  let P : Algebra.SubmersivePresentation R
      (MvPolynomial PUnit.{1} R ⧸ Ideal.span (Set.range v)) PUnit.{1} PEmpty.{1} :=
    { P0 with jacobian_isUnit := hjac }
  have hspan : Ideal.span (Set.range v) = ⊥ := by
    rw [Set.range_eq_empty, Ideal.span_empty]
  let e : (MvPolynomial PUnit.{1} R ⧸ Ideal.span (Set.range v)) ≃ₐ[R] Polynomial R :=
    (Ideal.quotientEquivAlgOfEq R hspan).trans
      ((AlgEquiv.quotientBot R (MvPolynomial PUnit.{1} R)).trans (MvPolynomial.pUnitAlgEquiv R))
  refine (P.ofAlgEquiv e).isStandardSmoothOfRelativeDimension ?_
  change Nat.card PUnit.{1} - Nat.card PEmpty.{1} = 1
  simp

lemma cst_isStandardSmoothOfRelativeDimension_one {i j : Fin 2} (hij : i ≠ j) :
    (cst (R := R) (Xc i)).IsStandardSmoothOfRelativeDimension 1 := by
  rw [cst_eq_comp hij]
  have h1 : (Polynomial.C : R →+* Polynomial R).IsStandardSmoothOfRelativeDimension 1 := by
    change (algebraMap R (Polynomial R)).IsStandardSmoothOfRelativeDimension 1
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact polynomial_isStandardSmoothOfRelativeDimension_one R
  have h0 := RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (chartEquiv (R := R) i j hij).symm
  simpa using RingHom.IsStandardSmoothOfRelativeDimension.comp h0 h1

/-- `ℙ¹_R → Spec R` is smooth of relative dimension one. -/
instance struct_smooth : SmoothOfRelativeDimension 1 (struct R) := by
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_U_eq_top R)]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    (Proj.basicOpenIsoSpec (P1Grading R) (Xc i) (Xc_mem i) one_pos).inv, struct,
    ← Category.assoc, ← Category.assoc, ← Proj.awayι, Proj.awayι_toSpecZero, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change (cst (R := R) (Xc i)).IsStandardSmoothOfRelativeDimension 1
  fin_cases i
  · exact cst_isStandardSmoothOfRelativeDimension_one R zero_ne_one_fin2
  · exact cst_isStandardSmoothOfRelativeDimension_one R one_ne_zero_fin2

end Smooth

section CurveSmooth
variable (K : Type) [Field K] [NumberField K]

/-- `hSmooth` for the ℙ¹ curve: base change of `struct_smooth`. -/
theorem curve_genericSmooth :
    SmoothOfRelativeDimension 1
      (ArithCoh.Archimedean.genericFibreMap (curve K).toProjectiveFlatRelativeCurve) := by
  haveI : SmoothOfRelativeDimension 1 (curve K).f := struct_smooth (𝓞 K)
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ ‹_›

end CurveSmooth

section Norm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The ℓ¹ norm of the coordinates in a chosen basis: a positive homogeneous norm on any
complex vector space. -/
def basisL1Norm (x : V) : ℝ :=
  ((Module.Basis.ofVectorSpace ℂ V).repr x).sum fun _ a => ‖a‖

theorem basisL1Norm_smul (c : ℂ) (x : V) : basisL1Norm (c • x) = ‖c‖ * basisL1Norm x := by
  unfold basisL1Norm
  rw [map_smul, Finsupp.sum_smul_index' (fun _ => norm_zero), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => norm_smul c _

theorem basisL1Norm_pos {x : V} (hx : x ≠ 0) : 0 < basisL1Norm x := by
  unfold basisL1Norm
  set f := (Module.Basis.ofVectorSpace ℂ V).repr x
  have hf : f ≠ 0 := by
    intro h
    exact hx ((Module.Basis.ofVectorSpace ℂ V).repr.map_eq_zero_iff.mp h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hf
  have hi' : i ∈ f.support := Finsupp.mem_support_iff.mpr hi
  exact Finset.sum_pos' (fun j _ => norm_nonneg _) ⟨i, hi', norm_pos_iff.mpr hi⟩

end Norm


section Integral
open MvPolynomial
universe u
variable (R : Type u) [CommRing R] [IsDomain R]

/-- The generic point of `ℙ¹_R`: the zero homogeneous ideal. -/
def genericPt : ProjectiveSpectrum (P1Grading R) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    have hX : (Xc (R := R) 0) ∈ HomogeneousIdeal.irrelevant (P1Grading R) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (P1Grading R) one_pos (Xc_mem 0)
    have h0 : Xc (R := R) 0 ∈ (⊥ : HomogeneousIdeal (P1Grading R)).toIdeal := h hX
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
    exact MvPolynomial.X_ne_zero 0 h0

instance p1_irreducibleSpace : IrreducibleSpace (P1Proj R) := by
  rw [irreducibleSpace_def]
  have hcl : closure ({genericPt R} : Set (ProjectiveSpectrum (P1Grading R))) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rw [← ProjectiveSpectrum.le_iff_mem_closure]
    change (⊥ : HomogeneousIdeal (P1Grading R)) ≤ y.asHomogeneousIdeal
    exact bot_le
  have h := (isIrreducible_singleton (x := genericPt R)).closure
  rw [hcl] at h
  exact h

instance p1_stalk_isReduced (x : P1Proj R) : _root_.IsReduced ((P1Proj R).presheaf.stalk x) := by
  let e := Proj.stalkIso' (P1Grading R) x
  have hinj : Function.Injective
      ((algebraMap (HomogeneousLocalization.AtPrime (P1Grading R)
        x.asHomogeneousIdeal.toIdeal) (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)).comp
        e.toRingHom) := by
    intro a b hab
    apply e.injective
    apply HomogeneousLocalization.val_injective
    simpa only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply] using hab
  haveI : IsDomain (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) :=
    IsLocalization.isDomain_localization x.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors
  exact isReduced_of_injective _ hinj

instance p1_isIntegral : IsIntegral (P1Proj R) := by
  haveI : IsReduced (P1Proj R) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Integral


section RegularAlgebra
open Polynomial IsLocalRing

section Regular
variable {R : Type*} [CommRing R] [IsDedekindDomain R]


/-- Krull's height theorem squeeze: an upper bound on the number of generators of the
maximal ideal and a matching lower bound on the height give regularity. -/
theorem regular_of_bounds (Q : Ideal R[X]) [Q.IsPrime] (k : ℕ)
    (hspan : (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤ k)
    (hht : (k : ℕ∞) ≤ Q.height) :
    ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime Q) ∧
      ringKrullDim (Localization.AtPrime Q) = k := by
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)
  have hm := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Localization.AtPrime Q)
  have hkr := Ideal.height_le_spanFinrank (maximalIdeal (Localization.AtPrime Q))
    Ideal.IsPrime.ne_top'
  rw [hdim] at hm ⊢
  have hm' : (maximalIdeal (Localization.AtPrime Q)).height = Q.height := by exact_mod_cast hm
  have h1 : Q.height ≤ k := hm' ▸ hkr.trans (by exact_mod_cast hspan)
  have h2 : Q.height = k := le_antisymm h1 hht
  have h3 : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : ℕ∞) = k :=
    le_antisymm (by exact_mod_cast hspan) (h2 ▸ hm' ▸ hkr)
  refine ⟨?_, by rw [h2]; rfl⟩
  rw [h2]
  exact_mod_cast h3

theorem one_le_height (Q : Ideal R[X]) [Q.IsPrime] (hQ : Q ≠ ⊥) : (1 : ℕ∞) ≤ Q.height := by
  haveI : (⊥ : Ideal R[X]).IsPrime := Ideal.isPrime_bot
  have h := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hQ)
  rw [Ideal.height_eq_primeHeight]
  exact le_trans (le_add_self) h

theorem maximalIdeal_ne_bot (Q : Ideal R[X]) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    maximalIdeal (Localization.AtPrime Q) ≠ ⊥ := by
  intro h
  apply hQ
  have := IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime Q) Q
  rw [h, Ideal.comap_bot_of_injective] at this
  · exact this.symm
  · exact IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors

/-- The height-one case: the local ring is a DVR, so its maximal ideal is principal. -/
theorem spanFinrank_le_one_of_height_le_one (Q : Ideal R[X]) [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hh : Q.height ≤ 1) :
    (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤ 1 := by
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  haveI : IsDomain (Localization.AtPrime Q) :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have hm0 := maximalIdeal_ne_bot Q hQ
  have hnf : ¬IsField (Localization.AtPrime Q) := fun h =>
    hm0 ((isField_iff_maximalIdeal_eq).mp h)
  have hic : IsIntegrallyClosed (Localization.AtPrime Q) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime Q) Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)
  have hmh : (maximalIdeal (Localization.AtPrime Q)).primeHeight = Q.height := by
    have := IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim (R := Localization.AtPrime Q)
    rw [hdim] at this
    exact_mod_cast this
  have huniq : ∃! P : Ideal (Localization.AtPrime Q), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨maximalIdeal _, ⟨hm0, inferInstance⟩, fun P hP => ?_⟩
    obtain ⟨hP0, hPp⟩ := hP
    by_contra hne
    have hlt : P < maximalIdeal _ := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) hne
    haveI : (⊥ : Ideal (Localization.AtPrime Q)).IsPrime := Ideal.isPrime_bot
    have h1 := Ideal.primeHeight_add_one_le_of_lt hlt
    have h2 := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hP0)
    have : (2 : ℕ∞) ≤ Q.height := by
      rw [← hmh]
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal (Localization.AtPrime Q)).primeHeight + 1 + 1 := by gcongr; exact zero_le _
        _ ≤ P.primeHeight + 1 := by gcongr
        _ ≤ _ := h1
    have := this.trans hh
    norm_num at this
  have key := (IsDiscreteValuationRing.TFAE (Localization.AtPrime Q) hnf).out 3 4
  have hprin : (maximalIdeal (Localization.AtPrime Q)).IsPrincipal :=
    key.mp (And.intro hic huniq)
  rw [← hprin.span_singleton_generator]
  calc _ ≤ ({hprin.generator} : Set _).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

theorem height_le_one_of_comap_eq_bot (Q : Ideal R[X]) [Q.IsPrime]
    (hQ : Q.comap (C : R →+* R[X]) = ⊥) : Q.height ≤ 1 := by
  letI : Algebra R[X] (FractionRing R)[X] := Polynomial.algebra R (FractionRing R)
  haveI := Polynomial.isLocalization (nonZeroDivisors R) (FractionRing R)
  have hdisj : Disjoint ((Submonoid.map (C : R →+* R[X]) (nonZeroDivisors R) : Submonoid R[X]) :
      Set R[X]) Q := by
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨d, hd, rfl⟩ ha
    have : d ∈ Q.comap (C : R →+* R[X]) := ha
    rw [hQ, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hd this
  rw [← IsLocalization.height_map_of_disjoint (Submonoid.map (C : R →+* R[X]) (nonZeroDivisors R))
    (S := (FractionRing R)[X]) Q hdisj]
  have hp := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.map (C : R →+* R[X]) (nonZeroDivisors R)) (FractionRing R)[X] Q inferInstance hdisj
  have := Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField (FractionRing R))] at this
  exact_mod_cast this

theorem ringKrullDim_le_one_of_dedekind : ringKrullDim R ≤ 1 := by
  have : Ring.KrullDimLE 1 R := Ring.KrullDimLE.mk₁' fun I hI hp => hp.isMaximal hI
  exact_mod_cast Ring.krullDimLE_iff.mp this

theorem height_map_C_le_one (p : Ideal R) [p.IsMaximal] :
    (p.map (C : R →+* R[X])).height ≤ 1 := by
  rw [Polynomial.height_map_C]
  have := (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := p))).trans
    (ringKrullDim_le_one_of_dedekind (R := R))
  exact_mod_cast this

/-- At a maximal ideal of a Dedekind domain one element generates the ideal locally. -/
theorem exists_local_generator (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) :
    ∃ a ∈ p, ∀ x ∈ p, ∃ t ∉ p, ∃ b : R, t * x = a * b := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp0 _
  have hprin : (maximalIdeal (Localization.AtPrime p)).IsPrincipal :=
    IsPrincipalIdealRing.principal _
  set g := hprin.generator
  have hg : maximalIdeal (Localization.AtPrime p) = Ideal.span {g} :=
    hprin.span_singleton_generator.symm
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective p.primeCompl g
  change IsLocalization.mk' (Localization.AtPrime p) a s = g at hs
  have hcomap := IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime p) p
  have hgm : g ∈ maximalIdeal (Localization.AtPrime p) := by
    rw [hg]; exact Ideal.mem_span_singleton_self g
  have hspec := IsLocalization.mk'_spec (Localization.AtPrime p) a s
  have hap : a ∈ p := by
    rw [← hcomap, Ideal.mem_comap, ← hspec]
    exact Ideal.mul_mem_right _ _ (by rw [hs]; exact hgm)
  refine ⟨a, hap, fun x hx => ?_⟩
  have hxm : algebraMap R (Localization.AtPrime p) x ∈ maximalIdeal (Localization.AtPrime p) := by
    rw [← hcomap] at hx; exact hx
  rw [hg, Ideal.mem_span_singleton'] at hxm
  obtain ⟨y, hy⟩ := hxm
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.mk'_surjective p.primeCompl y
  change IsLocalization.mk' (Localization.AtPrime p) b t = y at ht
  rw [← ht, ← hs, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).mp hy
  refine ⟨c * (t * s), ?_, c * b, ?_⟩
  · exact (p.primeCompl.mul_mem c.2 (p.primeCompl.mul_mem t.2 s.2))
  · simp only [Submonoid.coe_mul] at hc ⊢
    linear_combination -hc

/-- A closed point over a nonzero prime: two local generators. -/
theorem spanFinrank_le_two (Q : Ideal R[X]) [Q.IsPrime] (p : Ideal R) [p.IsMaximal]
    (hp0 : p ≠ ⊥) (hpQ : Q.comap (C : R →+* R[X]) = p) :
    (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤ 2 := by
  classical
  obtain ⟨a, hap, ha⟩ := exists_local_generator p hp0
  set J := p.map (C : R →+* R[X]) with hJ
  have hJQ : J ≤ Q := Ideal.map_le_iff_le_comap.mpr hpQ.ge
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  let e : (R[X] ⧸ J) ≃+* (R ⧸ p)[X] := (Ideal.polynomialQuotientEquivQuotientPolynomial p).symm
  haveI : IsPrincipalIdealRing (R[X] ⧸ J) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  have hprin : (Q.map (Ideal.Quotient.mk J)).IsPrincipal := IsPrincipalIdealRing.principal _
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective hprin.generator
  have hQg : Q.map (Ideal.Quotient.mk J) = Ideal.span {Ideal.Quotient.mk J g} := by
    rw [hg]; exact hprin.span_singleton_generator.symm
  have hgQ : g ∈ Q := by
    have : Ideal.Quotient.mk J g ∈ Q.map (Ideal.Quotient.mk J) := by
      rw [hQg]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
    obtain ⟨q, hq, hqg⟩ := this
    rw [Ideal.Quotient.eq] at hqg
    have := Q.sub_mem hq (hJQ hqg)
    simpa using this
  have hQle : Q ≤ J ⊔ Ideal.span {g} := by
    intro q hq
    have hmem : Ideal.Quotient.mk J q ∈ Q.map (Ideal.Quotient.mk J) := Ideal.mem_map_of_mem _ hq
    rw [hQg, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, Ideal.Quotient.eq] at hr
    have hq' : q = -(r * g - q) + r * g := by ring
    rw [hq']
    exact Ideal.add_mem _ (Ideal.mem_sup_left (J.neg_mem hr))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)))
  let f := algebraMap R[X] (Localization.AtPrime Q)
  have hmemQ : ∀ z ∈ Q, f z ∈ maximalIdeal (Localization.AtPrime Q) := by
    intro z hz
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hz
  have hm : maximalIdeal (Localization.AtPrime Q) ≤ Ideal.span {f (C a), f g} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine (Ideal.map_mono hQle).trans ?_
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    refine sup_le ?_ (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
    rw [hJ, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨t, ht, b, htx⟩ := ha x hx
    have htQ : C t ∈ Q.primeCompl := by
      intro h
      apply ht
      rw [← hpQ]
      exact h
    have hunit : IsUnit (f (C t)) := IsLocalization.map_units _ (⟨C t, htQ⟩ : Q.primeCompl)
    rw [Ideal.mem_comap, RingHom.comp_apply]
    have hx' : f (C x) = f (C a) * f (C b) * ↑hunit.unit⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, mul_comm x t, htx]
    rw [hx', mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hge : Ideal.span {f (C a), f g} ≤ maximalIdeal (Localization.AtPrime Q) := by
    rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact hmemQ _ (hJQ (Ideal.mem_map_of_mem _ hap))
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hmemQ _ hgQ
  rw [le_antisymm hm hge]
  calc _ ≤ ({f (C a), f g} : Set (Localization.AtPrime Q)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
    _ ≤ ({f g} : Set (Localization.AtPrime Q)).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

theorem two_le_height (Q : Ideal R[X]) [Q.IsPrime] (p : Ideal R) [hpm : p.IsMaximal]
    (hp0 : p ≠ ⊥) (hpQ : Q.comap (C : R →+* R[X]) = p) (hne : p.map (C : R →+* R[X]) ≠ Q) :
    (2 : ℕ∞) ≤ Q.height := by
  haveI : (⊥ : Ideal R[X]).IsPrime := Ideal.isPrime_bot
  haveI hJp : (p.map (C : R →+* R[X])).IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hJQ : p.map (C : R →+* R[X]) ≤ Q := Ideal.map_le_iff_le_comap.mpr hpQ.ge
  have hJ0 : p.map (C : R →+* R[X]) ≠ ⊥ := by
    intro h
    apply hp0
    rw [eq_bot_iff]
    intro x hx
    have : C x ∈ p.map (C : R →+* R[X]) := Ideal.mem_map_of_mem _ hx
    rw [h, Ideal.mem_bot, C_eq_zero] at this
    rw [this]; exact Ideal.zero_mem _
  have h1 := Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne hJQ hne)
  have h2 := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hJ0)
  rw [Ideal.height_eq_primeHeight]
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal R[X]).primeHeight + 1 + 1 := by gcongr; exact zero_le _
    _ ≤ (p.map (C : R →+* R[X])).primeHeight + 1 := by gcongr
    _ ≤ _ := h1

/-- **Regularity of `R[X]` at every prime** (`R` Dedekind): the maximal ideal of each local
ring needs exactly `dim` generators, and `dim ≤ 2`. -/
theorem localization_regular (Q : Ideal R[X]) [Q.IsPrime] :
    ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (Localization.AtPrime Q) ∧
      ringKrullDim (Localization.AtPrime Q) ≤ 2 := by
  by_cases hQ : Q = ⊥
  · have h0 : (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤ 0 := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      subst hQ
      rw [Ideal.map_bot, Submodule.spanFinrank_bot]
    obtain ⟨h1, h2⟩ := regular_of_bounds Q 0 h0 (zero_le _)
    exact ⟨h1, h2 ▸ by norm_num⟩
  by_cases hh : Q.height ≤ 1
  · obtain ⟨h1, h2⟩ := regular_of_bounds Q 1 (spanFinrank_le_one_of_height_le_one Q hQ hh)
      (one_le_height Q hQ)
    exact ⟨h1, h2 ▸ by norm_num⟩
  · set p := Q.comap (C : R →+* R[X]) with hp
    have hp0 : p ≠ ⊥ := fun h => hh (height_le_one_of_comap_eq_bot Q h)
    haveI hpm : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp0
    have hne : p.map (C : R →+* R[X]) ≠ Q := fun h => hh (h ▸ height_map_C_le_one p)
    obtain ⟨h1, h2⟩ := regular_of_bounds Q 2 (spanFinrank_le_two Q p hp0 rfl)
      (two_le_height Q p hp0 rfl hne)
    exact ⟨h1, h2 ▸ le_rfl⟩

end Regular


section Stalks

theorem localRing_eq_of_ringEquiv {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S]
    [IsLocalRing T] [IsNoetherianRing T] (e : S ≃+* T) :
    (maximalIdeal S).spanFinrank = (maximalIdeal T).spanFinrank ∧
      ringKrullDim S = ringKrullDim T := by
  haveI : IsNoetherianRing S := isNoetherianRing_of_ringEquiv T e.symm
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv e⟩
  have h1 : (maximalIdeal S).map e = maximalIdeal T :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  have h2 : (maximalIdeal T).map e.symm = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e.symm)
  apply le_antisymm
  · conv_lhs => rw [← h2]
    exact Ideal.spanFinrank_map_le_of_fg (e.symm : T →+* S) (IsNoetherian.noetherian _)
  · conv_lhs => rw [← h1]
    exact Ideal.spanFinrank_map_le_of_fg (e : S →+* T) (IsNoetherian.noetherian _)

variable {R : Type} [CommRing R]

lemma iSup_U_eq_top' :
    (⨆ i : Fin 2, Proj.basicOpen (P1Grading R) (Xc i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (P1Grading R) (Xc (R := R)) (fun i => ⟨1, Xc_mem i⟩)
    adjoin_Xc_eq_top

/-- The stalk of `ℙ¹_R` at a point of the standard chart `D₊(Xᵢ)` is the localization of `R[X]`
at the corresponding prime. -/
def stalkRingEquiv (i j : Fin 2) (hij : i ≠ j) (z : PrimeSpectrum (Away (P1Grading R) (Xc i))) :
    (P1Proj R).presheaf.stalk (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos z) ≃+*
      Localization.AtPrime (z.asIdeal.comap (chartEquiv (R := R) i j hij).symm.toRingHom) :=
  have H : z.asIdeal.primeCompl.map (chartEquiv (R := R) i j hij).toMonoidHom =
      (z.asIdeal.comap (chartEquiv (R := R) i j hij).symm.toRingHom).primeCompl := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change (chartEquiv (R := R) i j hij).symm ((chartEquiv (R := R) i j hij) a) ∉ z.asIdeal
      rw [RingEquiv.symm_apply_apply]
      exact ha
    · intro hx
      refine ⟨(chartEquiv (R := R) i j hij).symm x, hx, ?_⟩
      change (chartEquiv (R := R) i j hij) ((chartEquiv (R := R) i j hij).symm x) = x
      exact RingEquiv.apply_symm_apply _ x
  (asIso ((Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos).stalkMap z)).commRingCatIsoToRingEquiv.trans
    ((Spec.stalkIso (CommRingCat.of (Away (P1Grading R) (Xc i))) z).commRingCatIsoToRingEquiv.trans
      (IsLocalization.ringEquivOfRingEquiv _ _ (chartEquiv (R := R) i j hij) H))

/-- Every stalk of `ℙ¹_R` is a localization of `R[X]` at a prime (through a standard chart). -/
theorem exists_stalk_ringEquiv (y : P1Proj R) :
    ∃ (Q : Ideal R[X]) (_ : Q.IsPrime),
      Nonempty ((P1Proj R).presheaf.stalk y ≃+* Localization.AtPrime Q) := by
  have hy : y ∈ (⊤ : (P1Proj R).Opens) := trivial
  rw [← iSup_U_eq_top'] at hy
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  have hr : y ∈ (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos).opensRange := by
    rw [Proj.opensRange_awayι]; exact hi
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
  exact ⟨_, inferInstance, ⟨stalkRingEquiv i j hij z⟩⟩

variable [IsDedekindDomain R]

/-- **`hregular` for `ℙ¹` over a Dedekind domain.** -/
theorem p1_regular (y : P1Proj R) :
    ((maximalIdeal ((P1Proj R).presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim ((P1Proj R).presheaf.stalk y) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_stalk_ringEquiv y
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  obtain ⟨h1, h2⟩ := localRing_eq_of_ringEquiv e
  rw [h1, h2]
  exact (localization_regular Q).1

/-- **`hdim` for `ℙ¹` over a Dedekind domain.** -/
theorem p1_dim_le_two (y : P1Proj R) : ringKrullDim ((P1Proj R).presheaf.stalk y) ≤ 2 := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_stalk_ringEquiv y
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  rw [(localRing_eq_of_ringEquiv e).2]
  exact (localization_regular Q).2

end Stalks

section Infinity
variable (R : Type) [CommRing R] [IsDedekindDomain R]

instance spanX_isPrime : (Ideal.span {(X : R[X])}).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

/-- The prime `(y)` of the chart `D₊(X₁)`, where `y = X₀/X₁ ↦ X` under `chartEquiv 1 0`:
the generic point of the ∞-section `X₀ = 0`. -/
def infinityChartPrime : PrimeSpectrum (Away (P1Grading R) (Xc 1)) :=
  ⟨(Ideal.span {(X : R[X])}).comap (chartEquiv (R := R) 1 0 one_ne_zero_fin2).toRingHom,
    inferInstance⟩

/-- The point `∞ = [0 : 1]` of `ℙ¹_R`, i.e. the generic point of the ∞-section. -/
def infinityPt : P1Proj R :=
  Proj.awayι (P1Grading R) (Xc 1) (Xc_mem 1) one_pos (infinityChartPrime R)

theorem height_spanX : (Ideal.span {(X : R[X])}).height = 1 := by
  refine le_antisymm ?_ (one_le_height _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero))
  refine (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top').trans ?_
  have := Submodule.spanFinrank_span_le_ncard_of_finite (R := R[X])
    (Set.finite_singleton (X : R[X]))
  rw [Set.ncard_singleton] at this
  exact_mod_cast this

/-- The stalk at `∞` has Krull dimension one: `∞` is a prime divisor. -/
theorem infinityPt_stalk_dim : ringKrullDim ((P1Proj R).presheaf.stalk (infinityPt R)) = 1 := by
  change ringKrullDim ((P1Proj R).presheaf.stalk
    (Proj.awayι (P1Grading R) (Xc 1) (Xc_mem 1) one_pos (infinityChartPrime R))) = 1
  rw [ringKrullDim_eq_of_ringEquiv (stalkRingEquiv 1 0 one_ne_zero_fin2 (infinityChartPrime R)),
    IsLocalization.AtPrime.ringKrullDim_eq_height ((infinityChartPrime R).asIdeal.comap
      (chartEquiv (R := R) 1 0 one_ne_zero_fin2).symm.toRingHom) (Localization.AtPrime _)]
  have hQ : ((infinityChartPrime R).asIdeal.comap
      (chartEquiv (R := R) 1 0 one_ne_zero_fin2).symm.toRingHom) = Ideal.span {(X : R[X])} := by
    ext x
    change (chartEquiv (R := R) 1 0 one_ne_zero_fin2)
      ((chartEquiv (R := R) 1 0 one_ne_zero_fin2).symm x) ∈ Ideal.span {(X : R[X])} ↔ _
    rw [RingEquiv.apply_symm_apply]
  rw [hQ, height_spanX]
  rfl

end Infinity

end RegularAlgebra

section GeomIrred
open CategoryTheory.Limits TensorProduct

/-- Two open irreducible sets that cover and meet give an irreducible space. -/
theorem irreducibleSpace_of_open_pair {Z : Type*} [TopologicalSpace Z] (O₀ O₁ : Set Z)
    (h₀ : IsIrreducible O₀) (h₁ : IsIrreducible O₁) (ho₀ : IsOpen O₀)
    (hcov : O₀ ∪ O₁ = Set.univ) (hint : (O₀ ∩ O₁).Nonempty) : IrreducibleSpace Z := by
  rw [irreducibleSpace_def]
  have hsub : O₁ ⊆ closure O₀ := by
    have h := subset_closure_inter_of_isPreirreducible_of_isOpen h₁.2 ho₀
      (by rw [Set.inter_comm]; exact hint)
    exact h.trans (closure_mono Set.inter_subset_right)
  have huniv : closure O₀ = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcov]
    exact Set.union_subset subset_closure hsub
  have := h₀.closure
  rwa [huniv] at this

variable {R : Type} [CommRing R]

/-- Each standard chart of `ℙ¹_R`, base changed to a field, is irreducible (it is `𝔸¹_K`). -/
theorem chart_pullback_irreducible {K : Type} [Field K] (i j : Fin 2) (hij : i ≠ j)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    IrreducibleSpace (Limits.pullback (C := Scheme)
      (Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i)))) y) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = y := ⟨Spec.preimage y, Spec.map_preimage y⟩
  letI : Algebra R (Away (P1Grading R) (Xc i)) := (cst (R := R) (Xc i)).toAlgebra
  letI : Algebra R K := ψ.hom.toAlgebra
  let e1 : Away (P1Grading R) (Xc i) ≃ₐ[R] Polynomial R :=
    AlgEquiv.ofRingEquiv (f := chartEquiv (R := R) i j hij) (fun r => by
      change chartEquiv (R := R) i j hij (cst (R := R) (Xc i) r) = Polynomial.C r
      rw [cst_eq_comp hij]
      exact RingEquiv.apply_symm_apply _ _)
  let e2 : Away (P1Grading R) (Xc i) ⊗[R] K ≃ₐ[R] Polynomial R ⊗[R] K :=
    Algebra.TensorProduct.congr e1 AlgEquiv.refl
  let e3 : Polynomial R ⊗[R] K ≃ₐ[R] K ⊗[R] Polynomial R := Algebra.TensorProduct.comm R _ K
  let e4 : K ⊗[R] Polynomial R ≃+* Polynomial K := (polyEquivTensor R K).symm.toRingEquiv
  let e : Away (P1Grading R) (Xc i) ⊗[R] K ≃+* Polynomial K :=
    (e2.toRingEquiv.trans e3.toRingEquiv).trans e4
  haveI : IsDomain (Away (P1Grading R) (Xc i) ⊗[R] K) := e.toMulEquiv.isDomain _
  haveI : IrreducibleSpace (Spec (CommRingCat.of (Away (P1Grading R) (Xc i) ⊗[R] K))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Away (P1Grading R) (Xc i) ⊗[R] K)))
  exact (pullbackSpecIso R (Away (P1Grading R) (Xc i)) K).hom.homeomorph.irreducibleSpace_iff.mpr
    inferInstance

theorem awayι_struct (i : Fin 2) :
    Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos ≫ struct R =
      Spec.map (CommRingCat.ofHom (cst (R := R) (Xc i))) := by
  rw [struct, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

theorem comap_C_map_C (p : Ideal R) :
    (p.map (Polynomial.C : R →+* Polynomial R)).comap Polynomial.C = p := by
  ext r
  rw [Ideal.mem_comap, Ideal.mem_map_C_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h n
    rw [Polynomial.coeff_C]
    split_ifs
    · exact h
    · exact p.zero_mem

theorem X_not_mem_map_C (p : Ideal R) (hp : p ≠ ⊤) :
    (Polynomial.X : Polynomial R) ∉ p.map (Polynomial.C : R →+* Polynomial R) := by
  intro h
  rw [Ideal.mem_map_C_iff] at h
  have := h 1
  rw [Polynomial.coeff_X_one] at this
  exact hp ((Ideal.eq_top_iff_one p).mpr this)

/-- The base change of `ℙ¹_R → Spec R` to any field is irreducible. -/
theorem struct_pullback_irreducible {K : Type} [Field K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    IrreducibleSpace (Limits.pullback (C := Scheme) (struct R) y) := by
  let F := Limits.pullback.fst (C := Scheme) (struct R) y
  -- the two chart pieces
  have hirr : ∀ (i j : Fin 2) (_ : i ≠ j),
      IsIrreducible (Set.range (Limits.pullback.snd (C := Scheme)
        (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos) F)) := by
    intro i j hij
    haveI : IrreducibleSpace (Limits.pullback (C := Scheme)
        (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos) F) := by
      have e := pullbackRightPullbackFstIso (struct R) y
        (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos) ≪≫
          pullback.congrHom (awayι_struct i) rfl
      haveI := chart_pullback_irreducible (R := R) i j hij y
      exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (Limits.pullback.snd (C := Scheme) _ F).continuous.continuousOn
  have hrange : ∀ i : Fin 2, Set.range (Limits.pullback.snd (C := Scheme)
      (Proj.awayι (P1Grading R) (Xc i) (Xc_mem i) one_pos) F) =
        F ⁻¹' (Proj.basicOpen (P1Grading R) (Xc i) : Set (P1Proj R)) := by
    intro i
    rw [IsOpenImmersion.range_pullbackSnd, Proj.opensRange_awayι]
    rfl
  refine irreducibleSpace_of_open_pair _ _ (hirr 0 1 zero_ne_one_fin2)
    (hirr 1 0 one_ne_zero_fin2)
    (Limits.pullback.snd (C := Scheme) _ F).isOpenEmbedding.isOpen_range ?_ ?_
  · rw [hrange, hrange, ← Set.preimage_union, Set.eq_univ_iff_forall]
    intro z
    have hz : F z ∈ (⊤ : (P1Proj R).Opens) := trivial
    rw [← iSup_U_eq_top R] at hz
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · obtain ⟨t⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    let s : PrimeSpectrum R := y t
    haveI : (s.asIdeal.map (Polynomial.C : R →+* Polynomial R)).IsPrime :=
      Ideal.isPrime_map_C_of_isPrime
    let q : PrimeSpectrum (Polynomial R) := ⟨s.asIdeal.map Polynomial.C, inferInstance⟩
    let x : P1Proj R := Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos
      (chartPt zero_ne_one_fin2 q)
    have hx : struct R x = y t := by
      change struct R (Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos
        (chartPt zero_ne_one_fin2 q)) = s
      rw [struct_awayι, comap_cst_chartPt]
      apply PrimeSpectrum.ext
      exact comap_C_map_C s.asIdeal
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x t hx
    refine ⟨z, ?_, ?_⟩
    · rw [hrange]
      change F z ∈ Proj.basicOpen (P1Grading R) (Xc 0)
      rw [hz, ← Proj.opensRange_awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos]
      exact ⟨_, rfl⟩
    · rw [hrange]
      change F z ∈ Proj.basicOpen (P1Grading R) (Xc 1)
      rw [hz]
      change chartPt zero_ne_one_fin2 q ∈ Proj.awayι (P1Grading R) (Xc 0) (Xc_mem 0) one_pos ⁻¹ᵁ
        Proj.basicOpen (P1Grading R) (Xc 1)
      rw [Proj.awayι_preimage_basicOpen (P1Grading R) (Xc_mem 0) one_pos (Xc_mem 1) one_pos]
      change Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1) ∉
        (q.asIdeal.comap (chartEquiv (R := R) 0 1 zero_ne_one_fin2).toRingHom)
      rw [Ideal.mem_comap]
      change chartEquiv (R := R) 0 1 zero_ne_one_fin2
        (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1)) ∉ q.asIdeal
      rw [chartEquiv_isLocalizationElem]
      exact X_not_mem_map_C s.asIdeal s.isPrime.ne_top

/-- **`ℙ¹_R → Spec R` is geometrically irreducible.** -/
instance struct_geometricallyIrreducible : GeometricallyIrreducible (struct R) :=
  ⟨(geometrically_iff_of_isClosedUnderIsomorphisms).mpr fun _ _ y =>
    struct_pullback_irreducible y⟩

end GeomIrred

section CurveGeomIrred
variable (K : Type) [Field K] [NumberField K]

/-- `hGI` for the ℙ¹ curve: base change of `struct_geometricallyIrreducible`. -/
theorem curve_geometricallyIrreducible :
    GeometricallyIrreducible (genericFibreMap (curve K).toProjectiveFlatRelativeCurve) := by
  haveI : GeometricallyIrreducible (curve K).f := struct_geometricallyIrreducible (R := 𝓞 K)
  exact MorphismProperty.pullback_snd (P := @GeometricallyIrreducible) _ _ ‹_›

end CurveGeomIrred


section Tensor

/-- `O(a) ⊗ O(b) ≅ O(c)`, `c = a + b`, on `ℙᴺ` for the sheaf tensor product (existing
`chartTensorIso`). -/
def pnTwistTensorIso (R : Type) [CommRing R] (N : ℕ) (a b c : ℤ) (hc : a + b = c) :
    sheafTensor (PNTwist R N a) (PNTwist R N b) ≅ PNTwist R N c :=
  chartTensorIso (g := coordinatePowerCocycle R N a) (g' := coordinatePowerCocycle R N b)
    (g'' := coordinatePowerCocycle R N c)
    (fun i j => by
      simp only [coordinatePowerCocycle]
      rw [← hc, zpow_add, Units.val_mul])
    (standardOpen_covers R N)

/-- `hTensor`: `O(-1) ⊗ O(-1) ≅ O(-2)` on ℙ¹ for the sheaf tensor product. -/
def p1TwistTensorIso (R : Type) [CommRing R] :
    sheafTensor (P1Twist R (-1)) (P1Twist R (-1)) ≅ P1Twist R (-2) :=
  (sheafTensorIso (X := space R 1) (PNTwist_p1_iso R (-1)).symm (PNTwist_p1_iso R (-1)).symm ≪≫
    pnTwistTensorIso R 1 (-1) (-1) (-2) (by norm_num)) ≪≫ PNTwist_p1_iso R (-2)

end Tensor

section Final
variable (K : Type) [Field K] [NumberField K]

local notation "C₀" => (curve K).toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- `IsIntegral C.X` for the ℙ¹ curve. -/
instance curve_isIntegral : IsIntegral (curve K).X := p1_isIntegral (𝓞 K)

/-- `hregular` for the ℙ¹ curve. -/
theorem curve_regular (y : (curve K).X) :
    ((IsLocalRing.maximalIdeal ((curve K).X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim ((curve K).X.presheaf.stalk y) :=
  p1_regular (R := 𝓞 K) y

/-- `hdim` for the ℙ¹ curve. -/
theorem curve_dim (y : (curve K).X) : ringKrullDim ((curve K).X.presheaf.stalk y) ≤ 2 :=
  p1_dim_le_two (R := 𝓞 K) y

theorem unit_locallyRankOne :
    LocallyRankOne (SheafOfModules.unit (curve K).X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : (curve K).X.Opens).ι⟩⟩

/-- `P`: the constructed finite frame partition at every infinite place. -/
def partition (w : InfinitePlace K) :
    ComplexFibreFiniteFramePartition C₀ w.embedding (curve_genericSmooth K)
      (SheafOfModules.unit (curve K).X.ringCatSheaf) :=
  complexFibreFiniteFramePartition C₀ w.embedding (curve_genericSmooth K) _
    (unit_locallyRankOne K)

/-- `A`: the constructed smooth area density at every infinite place. -/
def areaDensity (w : InfinitePlace K) :
    ComplexFibreSmoothAreaDensity C₀ w.embedding (curve_genericSmooth K)
      (SheafOfModules.unit (curve K).X.ringCatSheaf) :=
  complexFibreSmoothAreaDensity C₀ w.embedding (curve_genericSmooth K) _
    (unit_locallyRankOne K)

/-- `ν0`: the ℓ¹ norm in a chosen basis of the point λ-line of `O`. -/
def nu0 (w : InfinitePlace K) :
    pointLambda C₀ w.embedding (complexLine C₀ w.embedding
      (SheafOfModules.unit (curve K).X.ringCatSheaf)) → ℝ :=
  basisL1Norm

theorem nu0_hom (w : InfinitePlace K) (c : ℂ)
    (x : pointLambda C₀ w.embedding (complexLine C₀ w.embedding
      (SheafOfModules.unit (curve K).X.ringCatSheaf))) :
    nu0 K w (c • x) = ‖c‖ * nu0 K w x :=
  basisL1Norm_smul c x

theorem nu0_pos (w : InfinitePlace K)
    (x : pointLambda C₀ w.embedding (complexLine C₀ w.embedding
      (SheafOfModules.unit (curve K).X.ringCatSheaf))) (hx : x ≠ 0) :
    0 < nu0 K w x :=
  basisL1Norm_pos hx

/-- `σ`: some complex embedding. -/
def sigma : K →+* ℂ := (Classical.arbitrary (InfinitePlace K)).embedding

/-- `∞` as a prime divisor of the arithmetic surface. -/
def infinityPrime : (frLines% actualRRPrime) C₀ :=
  ⟨infinityPt (𝓞 K), infinityPt_stalk_dim (𝓞 K)⟩

/-- `omega_rel := -2·[∞]` (no archimedean part). -/
def omegaRel : (frLines% actualRRDivisor) C₀ :=
  (Finsupp.single (infinityPrime K) (-2), 0)

/-- `O(-[∞])`: the ideal sheaf of the closure of `∞`. -/
abbrev infinityIdeal : (curve K).X.Modules :=
  immersionIdealSheaf ((frLines% actualRRPrimeImmersion) C₀ (infinityPrime K))

/-- The divisor sheaf of `omega_rel` is literally `(O(-[∞]) ⊗ (O(-[∞]) ⊗ O)) ⊗ O`. -/
theorem omegaRel_sheaf_eq :
    (frLines% actualRRDivisorSheaf) C₀ (curve_regular K) (curve_dim K) (omegaRel K) =
      sheafTensor (sheafTensor (infinityIdeal K) (sheafTensor (infinityIdeal K)
        (SheafOfModules.unit (curve K).X.ringCatSheaf)))
        (SheafOfModules.unit (curve K).X.ringCatSheaf) := by
  have hsupp : (omegaRel K).1.support = {infinityPrime K} :=
    Finsupp.support_single_ne_zero _ (by norm_num)
  change (frLines% actualRRFiniteSheafList) C₀ (curve_regular K) (curve_dim K) (omegaRel K).1
    (omegaRel K).1.support.toList = _
  rw [hsupp, Finset.toList_singleton]
  change sheafTensor ((frLines% actualRRIntegerPrimeSheaf) C₀ (curve_regular K) (curve_dim K)
    (infinityPrime K) ((omegaRel K).1 (infinityPrime K))) _ = _
  rw [show (omegaRel K).1 (infinityPrime K) = -2 from Finsupp.single_eq_same]
  rfl

/-- **The open M1 obstruction**, as a named statement: an isomorphism between `O(-[∞])`,
the ideal sheaf of the closure of `∞` (the kernel of `O → i_* O_{closure ∞}`), and the glued
twist `O(-1)`. Inhabiting this type completes the ℙ¹ instance of `faltingsRiemannRoch`
(`faltingsRiemannRoch_P1_of_infinityIdeal`). -/
abbrev InfinityIdealObstruction : Type :=
  infinityIdeal K ≅ P1Twist (𝓞 K) (-1)

/-- `eOmega`, built from `O(-[∞]) ≅ O(-1)`, the proved `O(-1) ⊗ O(-1) ≅ O(-2)`
(`p1TwistTensorIso`) and the proved `omegaAdj ≅ O(-2)` (`omegaAdjIso`). -/
def eOmega (hIdeal : InfinityIdealObstruction K) :
    (frLines% actualRRDivisorSheaf) C₀ (curve_regular K) (curve_dim K) (omegaRel K) ≅
      omegaAdj (curve K) :=
  eqToIso (omegaRel_sheaf_eq K) ≪≫ sheafTensorRightUnitIso _ ≪≫
    sheafTensorIso hIdeal (sheafTensorRightUnitIso _ ≪≫ hIdeal) ≪≫ p1TwistTensorIso (𝓞 K) ≪≫
      (omegaAdjIso K).symm

/-- The connectedness input of `faltingsRiemannRoch`, from `hSmooth` and `hGI`. -/
theorem curve_connected (w : InfinitePlace K) :
    PreconnectedSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPoint_preconnected C₀ w.embedding (curve_genericSmooth K)
    (curve_geometricallyIrreducible K)

/-- **Partial instantiation of `faltingsRiemannRoch` on ℙ¹ over `𝓞 K`.** Every hypothesis of
`faltingsRiemannRoch` is instantiated (`IsIntegral`, `hregular`, `hdim`, `hSmooth`, `P`, `A`,
`ν0`, `hν0Hom`, `hν0Pos`, `omega_rel := -2·[∞]`, `σ`, `hGI`); `eOmega` is built from the single
explicit hypothesis `hIdeal : InfinityIdealObstruction K`, i.e. `O(-[∞]) ≅ O(-1)`, together
with the proved `O(-1) ⊗ O(-1) ≅ O(-2)` and `omegaAdj ≅ O(-2)`. -/
theorem faltingsRiemannRoch_P1_of_infinityIdeal (hIdeal : InfinityIdealObstruction K)
    (D : (frLines% actualRRDivisor) C₀) :
    actualRRGreenHaarChi C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
        (partition K) (areaDensity K) (curve_connected K)
        (nu0 K) (nu0_hom K) (nu0_pos K) D =
      ((actualRRIntersection C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
          (partition K) (areaDensity K) (curve_connected K)).pair D D -
        actualRRLineBundleCanonicalPairing (curve K) (curve_regular K) (curve_dim K)
          (curve_genericSmooth K) (partition K) (areaDensity K) (curve_connected K)
          (omegaRel K) (eOmega K hIdeal) D) / 2 +
      actualRRGreenHaarChi C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
        (partition K) (areaDensity K) (curve_connected K)
        (nu0 K) (nu0_hom K) (nu0_pos K) 0 :=
  faltingsRiemannRoch (curve K) (curve_regular K) (curve_dim K) (curve_genericSmooth K)
    (partition K) (areaDensity K) (nu0 K) (nu0_hom K) (nu0_pos K) (omegaRel K)
    (eOmega K hIdeal) (sigma K) (curve_geometricallyIrreducible K) D

/-- **Joint satisfiability of the hypotheses of `faltingsRiemannRoch`, up to `eOmega`**:
for ℙ¹ over `𝓞 K` every hypothesis except `eOmega` has an inhabitant, and any
`eOmega : O(-2·[∞]) ≅ omegaAdj` (e.g. `eOmega K hIdeal`) completes the instance. -/
theorem faltingsRiemannRoch_P1_of_eOmega
    (eOm : (frLines% actualRRDivisorSheaf) C₀ (curve_regular K) (curve_dim K) (omegaRel K) ≅
      omegaAdj (curve K))
    (D : (frLines% actualRRDivisor) C₀) :
    actualRRGreenHaarChi C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
        (partition K) (areaDensity K) (curve_connected K)
        (nu0 K) (nu0_hom K) (nu0_pos K) D =
      ((actualRRIntersection C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
          (partition K) (areaDensity K) (curve_connected K)).pair D D -
        actualRRLineBundleCanonicalPairing (curve K) (curve_regular K) (curve_dim K)
          (curve_genericSmooth K) (partition K) (areaDensity K) (curve_connected K)
          (omegaRel K) eOm D) / 2 +
      actualRRGreenHaarChi C₀ (curve_regular K) (curve_dim K) (curve_genericSmooth K)
        (partition K) (areaDensity K) (curve_connected K)
        (nu0 K) (nu0_hom K) (nu0_pos K) 0 :=
  faltingsRiemannRoch (curve K) (curve_regular K) (curve_dim K) (curve_genericSmooth K)
    (partition K) (areaDensity K) (nu0 K) (nu0_hom K) (nu0_pos K) (omegaRel K)
    eOm (sigma K) (curve_geometricallyIrreducible K) D

end Final

end ArithCoh.Faltings.RR.P1
