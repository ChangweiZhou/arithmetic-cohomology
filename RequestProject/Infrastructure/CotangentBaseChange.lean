import RequestProject.Infrastructure.CotangentNaturality

/-!
# Naturality of the cotangent determinant under change of rings (base change)

General infrastructure. Let `(R → S) → (R' → S')` be a morphism of ring maps, for example a base
change `R → R'` with `S' = R' ⊗[R] S`. A morphism of presentations `φ : P → Q` (with `P` over
`R → S` and `Q` over `R' → S'`) induces a map of naive cotangent complexes over `S → S'`. When
this map has a complement over `S → S'` (`HasComplementBC`), `bcIso φ` is the induced
isomorphism `S' ⊗ det(P) ≃ det(Q)` (`DetLineBC.lean`).

For base change along a flat `R → R'`, with `Q` the base-changed presentation, the conormal module
base-changes and the complement has `m = 0`. That is the condition `HasComplementBC` of the
statement.

* `bcIso_incl`: change of rings commutes with inclusions of presentations.
* **`bcIso_canonicalIso`** (base change of `canonicalIso`): for `φ₁ : P₁ → Q₁` and
  `φ₂ : P₂ → Q₂`, with `jointHom φ₁ φ₂ : joint P₁ P₂ → joint Q₁ Q₂`,

    `bcIso φ₂ ∘ (S' ⊗ canonicalIso P₁ P₂) = canonicalIso Q₁ Q₂ ∘ bcIso φ₁`.

  The hypotheses are that the three maps `φ₁`, `φ₂` and `jointHom φ₁ φ₂` have complements.
-/

noncomputable section

open Module MvPolynomial Algebra TensorProduct

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace ArithCoh.Infrastructure

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing R'] [CommRing S']
  [Algebra R' S'] [Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S']
  [IsScalarTower R S S'] [Nontrivial S] [Nontrivial S']

/-- `I/I² → I'/I'²` along a morphism of presentations over a change of rings. -/
abbrev bcU {ι κ : Type*} {P : Generators R S ι} {Q : Generators R' S' κ} (φ : P.Hom Q) :=
  Extension.Cotangent.map φ.toExtensionHom

/-- `Ω_P ⊗ S → Ω_Q ⊗ S'` along a morphism of presentations over a change of rings. -/
abbrev bcV {ι κ : Type*} {P : Generators R S ι} {Q : Generators R' S' κ} (φ : P.Hom Q) :=
  Extension.CotangentSpace.map φ.toExtensionHom

lemma bc_comm {ι κ : Type*} {P : Generators R S ι} {Q : Generators R' S' κ} (φ : P.Hom Q)
    (x : P.toExtension.Cotangent) :
    Q.toExtension.cotangentComplex (bcU φ x) = bcV φ (P.toExtension.cotangentComplex x) :=
  (Extension.CotangentSpace.map_cotangentComplex _ x).symm

/-- **The change-of-rings isomorphism** `S' ⊗ det(P) ≃ det(Q)` of a morphism of presentations
having a complement. -/
def bcIso {ι κ : Type*} [Finite ι] {P : Generators R S ι} {Q : Generators R' S' κ} (φ : P.Hom Q)
    [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
    (h : HasComplementBC (bcU φ) (bcV φ) Q.toExtension.cotangentComplex) :
    S' ⊗[S] cotangentDetLine P ≃ₗ[S'] cotangentDetLine Q :=
  iotaBCEquiv h

section Incl

variable {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
  {P : Generators R S ι} {Q : Generators R S κ} {P' : Generators R' S' ι'}
  {Q' : Generators R' S' κ'} {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i)
  (he : Function.Injective e) {e' : ι' → κ'} (hval' : ∀ i, Q'.val (e' i) = P'.val i)
  (he' : Function.Injective e') (φ : P.Hom P') (ψ : Q.Hom Q')
  (hcomm : (inclHom P' Q' hval').comp φ = ψ.comp (inclHom P Q hval))
  [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
  [Module.Free S Q.toExtension.Cotangent] [Module.Finite S Q.toExtension.Cotangent]
  [Module.Free S' P'.toExtension.Cotangent] [Module.Finite S' P'.toExtension.Cotangent]
  (hφ : HasComplementBC (bcU φ) (bcV φ) P'.toExtension.cotangentComplex)
  (hψ : HasComplementBC (bcU ψ) (bcV ψ) Q'.toExtension.cotangentComplex)

include hcomm in
lemma bc_incl_u : (inclU P' Q' hval').restrictScalars S ∘ₗ bcU φ = bcU ψ ∘ₗ inclU P Q hval := by
  rw [show bcU ψ ∘ₗ inclU P Q hval = (bcU ψ).restrictScalars S ∘ₗ inclU P Q hval from rfl]
  rw [inclU, inclU, bcU, bcU, ← Extension.Cotangent.map_comp, ← Extension.Cotangent.map_comp,
    ← Generators.Hom.toExtensionHom_comp, ← Generators.Hom.toExtensionHom_comp, hcomm]

include hcomm in
lemma bc_incl_v : (inclV P' Q' hval').restrictScalars S ∘ₗ bcV φ = bcV ψ ∘ₗ inclV P Q hval := by
  rw [show bcV ψ ∘ₗ inclV P Q hval = (bcV ψ).restrictScalars S ∘ₗ inclV P Q hval from rfl]
  rw [inclV, inclV, bcV, bcV, ← Extension.CotangentSpace.map_comp,
    ← Extension.CotangentSpace.map_comp, ← Generators.Hom.toExtensionHom_comp,
    ← Generators.Hom.toExtensionHom_comp, hcomm]

include he he' hcomm in
/-- **Change of rings commutes with inclusions of presentations.** -/
theorem bcIso_incl (x : cotangentDetLine P) :
    inclIso P' Q' hval' he' (bcIso φ hφ (1 ⊗ₜ x)) = bcIso ψ hψ (1 ⊗ₜ inclIso P Q hval he x) := by
  rw [bcIso, bcIso, iotaBCEquiv_tmul', iotaBCEquiv_tmul', inclIso, inclIso, iotaEquiv_apply,
    iotaEquiv_apply]
  set eb := Module.finBasis S P.toExtension.Cotangent
  set fb := Module.finBasis S P.toExtension.CotangentSpace
  rw [eq_smul_gen eb fb x]
  simp only [LinearMap.map_smulₛₗ, LinearMap.map_smul]
  congr 1
  have hA := hasComplement_incl P' Q' hval' he'
  have hPQ := hasComplement_incl P Q hval he
  obtain ⟨_, ⟨Cφ⟩⟩ := id hφ
  obtain ⟨_, ⟨Cψ⟩⟩ := id hψ
  obtain ⟨_, ⟨CA⟩⟩ := id hA
  obtain ⟨_, ⟨CPQ⟩⟩ := id hPQ
  have cA : ∀ y, Q'.toExtension.cotangentComplex (inclU P' Q' hval' y) =
      inclV P' Q' hval' (P'.toExtension.cotangentComplex y) := inclV_comm _ _ hval'
  have cψ : ∀ y, Q'.toExtension.cotangentComplex (bcU ψ y) =
      bcV ψ (Q.toExtension.cotangentComplex y) := bc_comm ψ
  have hL : HasComplementBC ((inclU P' Q' hval').restrictScalars S ∘ₗ bcU φ)
      ((inclV P' Q' hval').restrictScalars S ∘ₗ bcV φ) Q'.toExtension.cotangentComplex :=
    ⟨_, ⟨Cφ.compRight CA cA (Module.finBasis S _) (Module.finBasis S _)⟩⟩
  have hR : HasComplementBC (bcU ψ ∘ₗ inclU P Q hval) (bcV ψ ∘ₗ inclV P Q hval)
      Q'.toExtension.cotangentComplex :=
    ⟨_, ⟨CPQ.compBC Cψ cψ (Module.finBasis S _) (Module.finBasis S _)⟩⟩
  rw [← iotaBC_compRight hφ hA cA hL eb fb, ← iotaBC_compLeft hPQ hψ cψ hR eb fb]
  exact iotaBC_congr (bc_incl_u hval hval' φ ψ hcomm) (bc_incl_v hval hval' φ ψ hcomm) hL hR _

end Incl

section Square

variable {ι₁ ι₂ κ₁ κ₂ : Type*} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂]
  {P₁ : Generators R S ι₁} {P₂ : Generators R S ι₂} {Q₁ : Generators R' S' κ₁}
  {Q₂ : Generators R' S' κ₂} (φ₁ : P₁.Hom Q₁) (φ₂ : P₂.Hom Q₂)

/-- The morphism of joint presentations induced by `φ₁` and `φ₂`. -/
def jointHom : (joint P₁ P₂).Hom (joint Q₁ Q₂) where
  val
    | Sum.inl i => rename Sum.inl (φ₁.val i)
    | Sum.inr i => rename Sum.inr (φ₂.val i)
  aeval_val x := by
    rcases x with i | i
    · simp only [aeval_rename]
      rw [show ((joint Q₁ Q₂).val ∘ Sum.inl) = Q₁.val from rfl, φ₁.aeval_val]
      rfl
    · simp only [aeval_rename]
      rw [show ((joint Q₁ Q₂).val ∘ Sum.inr) = Q₂.val from rfl, φ₂.aeval_val]
      rfl

lemma jointHom_inl : (inclHom Q₁ (joint Q₁ Q₂) (e := Sum.inl) (fun _ => rfl)).comp φ₁ =
    (jointHom φ₁ φ₂).comp (inclHom P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl)) := by
  ext i
  simp only [Generators.Hom.comp_val, inclHom, aeval_X, jointHom]
  rw [← inclHom_toAlgHom_eq_rename Q₁ (joint Q₁ Q₂) (f := Sum.inl) (fun _ => rfl)]
  rfl

lemma jointHom_inr : (inclHom Q₂ (joint Q₁ Q₂) (e := Sum.inr) (fun _ => rfl)).comp φ₂ =
    (jointHom φ₁ φ₂).comp (inclHom P₂ (joint P₁ P₂) (e := Sum.inr) (fun _ => rfl)) := by
  ext i
  simp only [Generators.Hom.comp_val, inclHom, aeval_X, jointHom]
  rw [← inclHom_toAlgHom_eq_rename Q₂ (joint Q₁ Q₂) (f := Sum.inr) (fun _ => rfl)]
  rfl

variable [Module.Free S P₁.toExtension.Cotangent] [Module.Finite S P₁.toExtension.Cotangent]
  [Module.Free S P₂.toExtension.Cotangent] [Module.Finite S P₂.toExtension.Cotangent]
  [Module.Free S' Q₁.toExtension.Cotangent] [Module.Finite S' Q₁.toExtension.Cotangent]
  [Module.Free S' Q₂.toExtension.Cotangent] [Module.Finite S' Q₂.toExtension.Cotangent]
  (h₁ : HasComplementBC (bcU φ₁) (bcV φ₁) Q₁.toExtension.cotangentComplex)
  (h₂ : HasComplementBC (bcU φ₂) (bcV φ₂) Q₂.toExtension.cotangentComplex)

/-- **Base change of `canonicalIso`.** -/
theorem bcIso_canonicalIso
    [Module.Free S (joint P₁ P₂).toExtension.Cotangent]
    [Module.Finite S (joint P₁ P₂).toExtension.Cotangent]
    (hJ : HasComplementBC (bcU (jointHom φ₁ φ₂)) (bcV (jointHom φ₁ φ₂))
      (joint Q₁ Q₂).toExtension.cotangentComplex)
    (x : S' ⊗[S] cotangentDetLine P₁) :
    bcIso φ₂ h₂ (LinearEquiv.baseChange S S' _ _ (canonicalIso P₁ P₂) x) =
      canonicalIso Q₁ Q₂ (bcIso φ₁ h₁ x) := by
  have hJ' := cotangent_free_of_incl Q₁ (joint Q₁ Q₂) (e := Sum.inl) (fun _ => rfl)
    Sum.inl_injective
  haveI := hJ'.1; haveI := hJ'.2
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t ψ =>
    rw [show t ⊗ₜ[S] ψ = t • ((1 : S') ⊗ₜ[S] ψ) by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one], LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul,
      LinearEquiv.map_smul, LinearEquiv.baseChange_tmul]
    congr 1
    apply (inclIso Q₂ (joint Q₁ Q₂) (e := Sum.inr) (fun _ => rfl) Sum.inr_injective).injective
    have key1 := bcIso_incl (P := P₁) (Q := joint P₁ P₂) (P' := Q₁) (Q' := joint Q₁ Q₂)
      (e := Sum.inl) (fun _ => rfl) Sum.inl_injective (e' := Sum.inl) (fun _ => rfl)
      Sum.inl_injective φ₁ (jointHom φ₁ φ₂) (jointHom_inl φ₁ φ₂) h₁ hJ ψ
    have key2 := bcIso_incl (P := P₂) (Q := joint P₁ P₂) (P' := Q₂) (Q' := joint Q₁ Q₂)
      (e := Sum.inr) (fun _ => rfl) Sum.inr_injective (e' := Sum.inr) (fun _ => rfl)
      Sum.inr_injective φ₂ (jointHom φ₁ φ₂) (jointHom_inr φ₁ φ₂) h₂ hJ (canonicalIso P₁ P₂ ψ)
    have hc : inclIso P₂ (joint P₁ P₂) (e := Sum.inr) (fun _ => rfl) Sum.inr_injective
        (canonicalIso P₁ P₂ ψ) =
        inclIso P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl) Sum.inl_injective ψ := by
      rw [canonicalIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hc] at key2
    rw [key2, ← key1, canonicalIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end Square

end ArithCoh.Infrastructure
