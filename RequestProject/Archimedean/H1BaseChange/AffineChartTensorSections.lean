import RequestProject.Archimedean.AffineBaseChangeChartTensor

/-!
# Actual section rings of an affine base-change chart

The section-ring equivalence is induced by the already constructed scheme
isomorphism. Its left and right inclusions are the original second-projection
scalar map and first-projection section map. Restriction uses the original
presheaf maps; no scalar action or compatibility equation is supplied.

Proof provenance: the three private helpers and the two inclusion arguments
are generalized from the checked ComplexFibreChartSections.lean source,
SHA256 d65f53046cd18299c051797146d50861af6c7f017932d2819e440c2134132eb1,
in ACTUAL_ORDERED_DETERMINANT_SECTION_CHECKED_MANIFEST.json. The projection
proofs follow the checked ComplexFibreChartTensor.lean source,
SHA256 9734491d8fcb4629704c1a0c3c526de535972b561648dc6ce16e99606b640791.
Only the qualified generic affine-chart owner is imported here.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace ArithCoh.Archimedean.H1BaseChange

private theorem gammaSpec_inv_pullback {R S : CommRingCat} {X : Scheme}
    (f : R ⟶ S) (g : X ⟶ Spec S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ g.appTop =
      (Scheme.ΓSpecIso R).inv ≫ (g ≫ Spec.map f).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun h => h ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality f)

private theorem open_ι_appTop_topIso {X : Scheme} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

private theorem restrict_appTop_topIso {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_naturality f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.Opens.toSpecΓ_appTop] at h
  have h' := congrArg (fun g =>
    (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ g ≫ (f ⁻¹ᵁ U).topIso.hom) h
  simpa only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (U : X.Opens)

/-- The tensor's left inclusion is the actual base-change scalar projection. -/
@[reassoc] theorem affineChartTensorIso_hom_left (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    (affineBaseChangeChartTensorIso f σ U hU).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] Γ(X, U))) =
      (affineBaseChangeChartOpen f σ U).ι ≫
        pullback.snd f (Spec.map (CommRingCat.ofHom σ)) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  simp only [affineBaseChangeChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

/-- The tensor's right inclusion is the actual restricted first projection. -/
@[reassoc] theorem affineChartTensorIso_hom_right (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    (affineBaseChangeChartTensorIso f σ U hU).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom :
            Γ(X, U) →+* S ⊗[R] Γ(X, U))) =
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ)) ∣_ U) ≫ hU.isoSpec.hom := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  change (affineBaseChangeChartTensorIso f σ U hU).hom ≫
      Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(X, U) →ₐ[R] S ⊗[R] Γ(X, U)))) = _
  simp only [affineBaseChangeChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

/-- The actual spectrum chart induces its section-ring equivalence. -/
def affineChartTensorSectionRingEquiv (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    S ⊗[R] Γ(X, U) ≃+*
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  exact ((Scheme.ΓSpecIso (CommRingCat.of (S ⊗[R] Γ(X, U)))).symm ≪≫
    Scheme.Γ.mapIso (affineBaseChangeChartTensorIso f σ U hU).op ≪≫
    (affineBaseChangeChartOpen f σ U).topIso).commRingCatIsoToRingEquiv

/-- The equivalence is literally the global-section map of the constructed chart. -/
theorem affineChartTensorSectionRingEquiv_apply (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    ∀ t : S ⊗[R] Γ(X, U),
      affineChartTensorSectionRingEquiv f σ U hU t =
        ((Scheme.ΓSpecIso (CommRingCat.of (S ⊗[R] Γ(X, U)))).inv ≫
          (affineBaseChangeChartTensorIso f σ U hU).hom.appTop ≫
          (affineBaseChangeChartOpen f σ U).topIso.hom).hom t := by
  intros
  rfl

/-- The left inclusion is the literal section scalar map of the second projection. -/
theorem affineChartTensorSectionRingEquiv_includeLeft (hU : IsAffineOpen U) (s : S) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    affineChartTensorSectionRingEquiv f σ U hU (s ⊗ₜ[R] (1 : Γ(X, U))) =
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).appLE ⊤
          (affineBaseChangeChartOpen f σ U) le_top).hom s := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  have h := gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := S) (B := Γ(X, U))))
    (affineBaseChangeChartTensorIso f σ U hU).hom
  rw [affineChartTensorIso_hom_left, Scheme.Hom.comp_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (affineBaseChangeChartOpen f σ U).topIso.hom).hom s) h
  simpa only [Category.assoc, open_ι_appTop_topIso,
    affineChartTensorSectionRingEquiv_apply, Scheme.Hom.appLE,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Algebra.TensorProduct.includeLeftRingHom_apply] using h'

/-- The right inclusion is the literal section pullback of the first projection. -/
theorem affineChartTensorSectionRingEquiv_includeRight (hU : IsAffineOpen U)
    (b : Γ(X, U)) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    affineChartTensorSectionRingEquiv f σ U hU ((1 : S) ⊗ₜ[R] b) =
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U b := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  have h := gammaSpec_inv_pullback
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := R) (A := S) (B := Γ(X, U))).toRingHom)
    (affineBaseChangeChartTensorIso f σ U hU).hom
  rw [affineChartTensorIso_hom_right, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop] at h
  have h' := congrArg (fun g =>
    (g ≫ (affineBaseChangeChartOpen f σ U).topIso.hom).hom b) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc,
    affineBaseChangeChartOpen, restrict_appTop_topIso,
    affineChartTensorSectionRingEquiv_apply, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.includeRight_apply] using h'

/-- Every pure tensor maps to the product of the two actual projection maps. -/
theorem affineChartTensorSectionRingEquiv_tmul (hU : IsAffineOpen U)
    (s : S) (b : Γ(X, U)) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    affineChartTensorSectionRingEquiv f σ U hU (s ⊗ₜ[R] b) =
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).appLE ⊤
          (affineBaseChangeChartOpen f σ U) le_top).hom s *
      (show Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) from
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U b) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  have ht : s ⊗ₜ[R] b = (s ⊗ₜ[R] (1 : Γ(X, U))) * ((1 : S) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ht, map_mul, affineChartTensorSectionRingEquiv_includeLeft,
    affineChartTensorSectionRingEquiv_includeRight]

/-- The same map respects the pre-existing second-projection scalar action. -/
def affineChartTensorSectionAlgEquiv (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      (affineBaseChangeChartOpen f σ U)
    S ⊗[R] Γ(X, U) ≃ₐ[S]
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (affineBaseChangeChartOpen f σ U)
  refine { affineChartTensorSectionRingEquiv f σ U hU with commutes' := ?_ }
  intro s
  exact affineChartTensorSectionRingEquiv_includeLeft f σ U hU s

/-- Restriction is an algebra map for the original structure-morphism actions. -/
def affineSectionRestrictionAlgHom {V U : X.Opens} (hVU : V ≤ U) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    Γ(X, U) →ₐ[R] Γ(X, V) := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  refine { (X.presheaf.map (homOfLE hVU).op).hom with commutes' := ?_ }
  intro r
  have h := congrArg (fun φ => φ.hom r)
    (f.constToPresheaf.naturality (homOfLE hVU).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp] at h
  exact h.symm

/-- The tensor restriction uses the identity on new scalars and original section restriction. -/
def affineChartTensorRestriction {V U : X.Opens} (hVU : V ≤ U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    S ⊗[R] Γ(X, U) →ₐ[S] S ⊗[R] Γ(X, V) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  exact Algebra.TensorProduct.map (AlgHom.id S S) (affineSectionRestrictionAlgHom f hVU)

/-- The tensor restriction is literal on every pure tensor. -/
theorem affineChartTensorRestriction_tmul {V U : X.Opens} (hVU : V ≤ U)
    (s : S) (b : Γ(X, U)) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    affineChartTensorRestriction f σ hVU (s ⊗ₜ[R] b) =
      s ⊗ₜ[R] (X.presheaf.map (homOfLE hVU).op).hom b := by
  intros
  rfl

/-- Restriction of actual base-change sections agrees on all tensors with
base change of the original restriction map. -/
theorem affineChartTensorSectionRingEquiv_restrict {V U : X.Opens}
    (hVU : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    ∀ t : S ⊗[R] Γ(X, U),
      ((pullback f (Spec.map (CommRingCat.ofHom σ))).presheaf.map
        (homOfLE ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).preimage_mono hVU)).op).hom
          (affineChartTensorSectionRingEquiv f σ U hU t) =
        affineChartTensorSectionRingEquiv f σ V hV (affineChartTensorRestriction f σ hVU t) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s b =>
      rw [affineChartTensorSectionRingEquiv_tmul, map_mul,
        affineChartTensorRestriction_tmul, affineChartTensorSectionRingEquiv_tmul]
      congr 1
      · have h := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).appLE_map
          (U := ⊤) (V := affineBaseChangeChartOpen f σ U) le_top
          (homOfLE ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).preimage_mono hVU)).op
        exact congrArg (fun k => ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ k).hom s) h
      · exact (congrArg (fun k => k.hom b)
          ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).naturality
            (homOfLE hVU).op)).symm
  | add a b ha hb => simp only [map_add, ha, hb]

end ArithCoh.Archimedean.H1BaseChange
