import RequestProject.Infrastructure.DetLineBCComp
import RequestProject.Infrastructure.CotangentLocalization
import RequestProject.Infrastructure.InclAut

/-!
# Naturality of the cotangent determinant under localisation

General infrastructure. `R → S` is a map of commutative rings, `T = S[1/g]`, and `P₁`, `P₂` are
presentations of `S` over `R` whose conormal modules `I/I²` are finite free.

**`locIso_canonicalIso`** (the localisation naturality square):

  `locIso P₂ ∘ (T ⊗ canonicalIso P₁ P₂) = canonicalIso (locPres P₁) (locPres P₂) ∘ locIso P₁`.

So the presentation-independent determinant of the cotangent complex commutes with localisation.

The proof:
* `locIso_incl`: localisation commutes with inclusions of presentations. Both sides are
  `iotaBC` of a composite complement (`Complement.compBC`, `ComplementBC.compRight`). The two
  composite maps of cotangent complexes are equal, because they come from equal morphisms of
  presentations.
* Apply this to `P_i ⊆ joint P₁ P₂`, and to the embedding of `locPres (joint P₁ P₂)` into the joint
  presentation of `locPres P₁` and `locPres P₂`. The two `Y`-variables both go to the one `Y`.
-/

noncomputable section

open Module MvPolynomial Algebra TensorProduct

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ArithCoh.Infrastructure

/-! ### Two general facts about `iotaBC` -/

section General

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] [Nontrivial B] [Nontrivial B']
variable {E F : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
variable {E' F' : Type*} [AddCommGroup E'] [Module B' E'] [AddCommGroup F'] [Module B' F']
  [Module B E'] [IsScalarTower B B' E'] [Module B F'] [IsScalarTower B B' F']
  [Module.Free B E] [Module.Finite B E] [Module.Free B F] [Module.Finite B F]

theorem iotaBC_congr {u u' : E →ₗ[B] E'} {v v' : F →ₗ[B] F'} {d : E' →ₗ[B'] F'} (hu : u = u')
    (hv : v = v') (h : HasComplementBC u v d) (h' : HasComplementBC u' v' d) (φ : DetLine B E F) :
    iotaBC h φ = iotaBC h' φ := by
  subst hu hv; rfl

theorem iotaBCEquiv_tmul' {u : E →ₗ[B] E'} {v : F →ₗ[B] F'} {d : E' →ₗ[B'] F'}
    (h : HasComplementBC u v d) (φ : DetLine B E F) : iotaBCEquiv h (1 ⊗ₜ φ) = iotaBC h φ := by
  obtain ⟨m, ⟨C⟩⟩ := id h
  set eb := Module.finBasis B E
  set fb := Module.finBasis B F
  rw [eq_smul_gen eb fb φ, TensorProduct.tmul_smul, ← algebraMap_smul B', LinearEquiv.map_smul,
    iotaBCEquiv_tmul h C, LinearMap.map_smulₛₗ, iotaBC_gen h C]

end General

lemma inclHom_toAlgHom_eq_rename {R S σ₁ σ₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P₁ : Generators R S σ₁) (P₂ : Generators R S σ₂) {f : σ₁ → σ₂}
    (hf : ∀ i, P₂.val (f i) = P₁.val i) : (inclHom P₁ P₂ hf).toAlgHom = rename f := by
  apply MvPolynomial.algHom_ext; intro i; simp [inclHom]

/-! ### Localisation commutes with inclusions -/

section Localization

variable {R S : Type*} (T : Type*) [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
  [Algebra R T] [Algebra S T] [IsScalarTower R S T] (g : S) [IsLocalization.Away g T]
  [Nontrivial S] [Nontrivial T]

instance locPres_free {ι : Type*} [Finite ι] (P : Generators R S ι)
    [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent] :
    Module.Free T (locPres T g P).toExtension.Cotangent :=
  .of_basis ((locComplement T g P (P.σ g) (P.aeval_val_σ g)).sE.basis
    (Module.finBasis S P.toExtension.Cotangent))

instance locPres_finite {ι : Type*} [Finite ι] (P : Generators R S ι)
    [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent] :
    Module.Finite T (locPres T g P).toExtension.Cotangent :=
  .of_basis ((locComplement T g P (P.σ g) (P.aeval_val_σ g)).sE.basis
    (Module.finBasis S P.toExtension.Cotangent))

lemma hasComplementBC_loc {ι : Type*} [Finite ι] (P : Generators R S ι) :
    HasComplementBC (locU T g P) (locV T g P) (locPres T g P).toExtension.cotangentComplex :=
  ⟨1, ⟨locComplement T g P (P.σ g) (P.aeval_val_σ g)⟩⟩

lemma locIso_tmul' {ι : Type*} [Finite ι] (P : Generators R S ι)
    [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
    (ψ : cotangentDetLine P) :
    locIso T g P (1 ⊗ₜ ψ) = iotaBC (hasComplementBC_loc T g P) ψ :=
  iotaBCEquiv_tmul' _ ψ

variable {ι κ τ : Type*} [Finite ι] [Finite κ] [Finite τ] [DecidableEq κ] [DecidableEq τ]
  (P : Generators R S ι) (Q : Generators R S κ) {e : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i)
  (he : Function.Injective e) (J : Generators R T τ)
  {a : Unit ⊕ ι → τ} (ha : ∀ x, J.val (a x) = (locPres T g P).val x) (hai : Function.Injective a)
  {b : Unit ⊕ κ → τ} (hb : ∀ x, J.val (b x) = (locPres T g Q).val x) (hbi : Function.Injective b)
  (hab : ∀ x, a x = b (Sum.map id e x))
  [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
  [Module.Free S Q.toExtension.Cotangent] [Module.Finite S Q.toExtension.Cotangent]

include hab in
lemma loc_incl_u :
    (inclU (locPres T g P) J ha).restrictScalars S ∘ₗ locU T g P =
      (inclU (locPres T g Q) J hb).restrictScalars S ∘ₗ (locU T g Q ∘ₗ inclU P Q hval) := by
  ext x
  obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    Extension.Cotangent.map_mk]
  congr 2
  apply Subtype.ext
  change (inclHom (locPres T g P) J ha).toAlgHom (rename Sum.inr x.1) =
    (inclHom (locPres T g Q) J hb).toAlgHom (rename Sum.inr ((inclHom P Q hval).toAlgHom x.1))
  rw [inclHom_toAlgHom_eq_rename, inclHom_toAlgHom_eq_rename, inclHom_toAlgHom_eq_rename,
    rename_rename, rename_rename, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  rw [hab]
  rfl

include hab in
lemma loc_incl_v :
    (inclV (locPres T g P) J ha).restrictScalars S ∘ₗ locV T g P =
      (inclV (locPres T g Q) J hb).restrictScalars S ∘ₗ (locV T g Q ∘ₗ inclV P Q hval) := by
  classical
  refine P.cotangentSpaceBasis.ext fun i => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    locV_basis, inclV_basis]
  rw [hab]
  rfl

include he hai hbi hab in
/-- **Localisation commutes with inclusions of presentations.** -/
theorem locIso_incl (ψ : cotangentDetLine P) :
    inclIso (locPres T g P) J ha hai (locIso T g P (1 ⊗ₜ ψ)) =
      inclIso (locPres T g Q) J hb hbi (locIso T g Q (1 ⊗ₜ inclIso P Q hval he ψ)) := by
  rw [locIso_tmul', locIso_tmul', inclIso, inclIso, inclIso, iotaEquiv_apply, iotaEquiv_apply,
    iotaEquiv_apply]
  set eb := Module.finBasis S P.toExtension.Cotangent
  set fb := Module.finBasis S P.toExtension.CotangentSpace
  rw [eq_smul_gen eb fb ψ]
  simp only [LinearMap.map_smul, LinearMap.map_smulₛₗ]
  congr 1
  -- the generator
  have hP := hasComplementBC_loc T g P
  have hQ := hasComplementBC_loc T g Q
  have hA := hasComplement_incl (locPres T g P) J ha hai
  have hB := hasComplement_incl (locPres T g Q) J hb hbi
  have hPQ := hasComplement_incl P Q hval he
  obtain ⟨_, ⟨CP⟩⟩ := id hP
  obtain ⟨_, ⟨CQ⟩⟩ := id hQ
  obtain ⟨_, ⟨CA⟩⟩ := id hA
  obtain ⟨_, ⟨CB⟩⟩ := id hB
  obtain ⟨_, ⟨CPQ⟩⟩ := id hPQ
  have cA : ∀ x, J.toExtension.cotangentComplex (inclU (locPres T g P) J ha x) =
      inclV (locPres T g P) J ha ((locPres T g P).toExtension.cotangentComplex x) :=
    inclV_comm _ J ha
  have cB : ∀ x, J.toExtension.cotangentComplex (inclU (locPres T g Q) J hb x) =
      inclV (locPres T g Q) J hb ((locPres T g Q).toExtension.cotangentComplex x) :=
    inclV_comm _ J hb
  have cQ : ∀ x, (locPres T g Q).toExtension.cotangentComplex (locU T g Q x) =
      locV T g Q (Q.toExtension.cotangentComplex x) := locV_comm T g Q
  have hL : HasComplementBC ((inclU (locPres T g P) J ha).restrictScalars S ∘ₗ locU T g P)
      ((inclV (locPres T g P) J ha).restrictScalars S ∘ₗ locV T g P)
      J.toExtension.cotangentComplex :=
    ⟨_, ⟨CP.compRight CA cA (Module.finBasis S _) (Module.finBasis S _)⟩⟩
  have hM : HasComplementBC (locU T g Q ∘ₗ inclU P Q hval) (locV T g Q ∘ₗ inclV P Q hval)
      (locPres T g Q).toExtension.cotangentComplex :=
    ⟨_, ⟨CPQ.compBC CQ cQ (Module.finBasis S _) (Module.finBasis S _)⟩⟩
  have hR : HasComplementBC
      ((inclU (locPres T g Q) J hb).restrictScalars S ∘ₗ (locU T g Q ∘ₗ inclU P Q hval))
      ((inclV (locPres T g Q) J hb).restrictScalars S ∘ₗ (locV T g Q ∘ₗ inclV P Q hval))
      J.toExtension.cotangentComplex := by
    obtain ⟨_, ⟨CM⟩⟩ := id hM
    exact ⟨_, ⟨CM.compRight CB (fun x => cB x) (Module.finBasis S _) (Module.finBasis S _)⟩⟩
  rw [← iotaBC_compRight hP hA cA hL eb fb, ← iotaBC_compLeft hPQ hQ cQ hM eb fb,
    ← iotaBC_compRight hM hB cB hR eb fb]
  exact iotaBC_congr (loc_incl_u T g P Q hval J ha hb hab) (loc_incl_v T g P Q hval J ha hb hab)
    hL hR _

end Localization

/-! ### The naturality square -/

section Square

variable {R S : Type*} (T : Type*) [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
  [Algebra R T] [Algebra S T] [IsScalarTower R S T] (g : S) [IsLocalization.Away g T]
  [Nontrivial S] [Nontrivial T]
  {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (P₁ : Generators R S ι₁) (P₂ : Generators R S ι₂)
  [Module.Free S P₁.toExtension.Cotangent] [Module.Finite S P₁.toExtension.Cotangent]
  [Module.Free S P₂.toExtension.Cotangent] [Module.Finite S P₂.toExtension.Cotangent]

/-- The embedding of the variables of `locPres (joint P₁ P₂)` into those of
`joint (locPres P₁) (locPres P₂)`: `Y ↦ Y₁`. -/
def jointLocEmb : Unit ⊕ (ι₁ ⊕ ι₂) → (Unit ⊕ ι₁) ⊕ (Unit ⊕ ι₂)
  | Sum.inl u => Sum.inl (Sum.inl u)
  | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
  | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)

/-- The embedding sending `Y ↦ Y₂`. -/
def jointLocEmb₂ : Unit ⊕ (ι₁ ⊕ ι₂) → (Unit ⊕ ι₁) ⊕ (Unit ⊕ ι₂)
  | Sum.inl u => Sum.inr (Sum.inl u)
  | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
  | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)

lemma jointLocEmb₂_injective : Function.Injective (jointLocEmb₂ (ι₁ := ι₁) (ι₂ := ι₂)) := by
  rintro (u | i | i) (u' | i' | i') h <;> simp_all [jointLocEmb₂]

lemma jointLocEmb₂_val (x : Unit ⊕ (ι₁ ⊕ ι₂)) :
    (joint (locPres T g P₁) (locPres T g P₂)).val (jointLocEmb₂ x) =
      (locPres T g (joint P₁ P₂)).val x := by
  rcases x with u | i | i
  · rfl
  · rfl
  · rfl

/-- The values of the swap `Y₁ ↔ Y₂`. -/
def swapVal : (Unit ⊕ ι₁) ⊕ (Unit ⊕ ι₂) →
    (joint (locPres T g P₁) (locPres T g P₂)).Ring
  | Sum.inl (Sum.inl u) => X (Sum.inr (Sum.inl u))
  | Sum.inr (Sum.inl u) => X (Sum.inl (Sum.inl u))
  | x => X x

/-- **The swap `Y₁ ↔ Y₂`**, an automorphism of the joint presentation of the localisations. -/
def swapHom : (joint (locPres T g P₁) (locPres T g P₂)).Hom
    (joint (locPres T g P₁) (locPres T g P₂)) where
  val := swapVal T g P₁ P₂
  aeval_val x := by
    rcases x with (u | i) | (u | i) <;> simp [swapVal] <;> rfl

lemma swapHom_comp : (swapHom T g P₁ P₂).comp (swapHom T g P₁ P₂) = Generators.Hom.id _ := by
  ext x
  rcases x with (u | i) | (u | i) <;> simp [swapHom, swapVal]

lemma swap_mapU_bijective : Function.Bijective (mapU _ _ (swapHom T g P₁ P₂)) := by
  refine Function.Involutive.bijective fun x => ?_
  have := congrArg (fun φ => Extension.Cotangent.map φ.toExtensionHom x) (swapHom_comp T g P₁ P₂)
  simp only [Generators.Hom.toExtensionHom_comp, Extension.Cotangent.map_comp,
    Generators.Hom.toExtensionHom_id, Extension.Cotangent.map_id] at this
  exact this

lemma swap_mapV_bijective : Function.Bijective (mapV _ _ (swapHom T g P₁ P₂)) := by
  refine Function.Involutive.bijective fun x => ?_
  have := congrArg (fun φ => Extension.CotangentSpace.map φ.toExtensionHom x)
    (swapHom_comp T g P₁ P₂)
  simp only [Generators.Hom.toExtensionHom_comp, Extension.CotangentSpace.map_comp,
    Generators.Hom.toExtensionHom_id, Extension.CotangentSpace.map_id] at this
  exact this

lemma jointLocEmb_injective : Function.Injective (jointLocEmb (ι₁ := ι₁) (ι₂ := ι₂)) := by
  rintro (u | i | i) (u' | i' | i') h <;> simp_all [jointLocEmb]

lemma jointLocEmb_val (x : Unit ⊕ (ι₁ ⊕ ι₂)) :
    (joint (locPres T g P₁) (locPres T g P₂)).val (jointLocEmb x) =
      (locPres T g (joint P₁ P₂)).val x := by
  rcases x with u | i | i
  · rfl
  · rfl
  · rfl

/-- **The localisation naturality square** for the presentation-independent determinant of the
cotangent complex. -/
theorem locIso_canonicalIso (x : T ⊗[S] cotangentDetLine P₁) :
    locIso T g P₂ (LinearEquiv.baseChange S T _ _ (canonicalIso P₁ P₂) x) =
      canonicalIso (locPres T g P₁) (locPres T g P₂) (locIso T g P₁ x) := by
  classical
  have hJ := cotangent_free_of_incl P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl)
    Sum.inl_injective
  haveI := hJ.1; haveI := hJ.2
  -- reduce to `1 ⊗ ψ`
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t ψ =>
    rw [show t ⊗ₜ[S] ψ = t • ((1 : T) ⊗ₜ[S] ψ) by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one], LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul,
      LinearEquiv.map_smul, LinearEquiv.baseChange_tmul]
    congr 1
    set J' := joint (locPres T g P₁) (locPres T g P₂)
    have hJ' := cotangent_free_of_incl (locPres T g P₁) J' (e := Sum.inl) (fun _ => rfl)
      Sum.inl_injective
    haveI := hJ'.1; haveI := hJ'.2
    apply (inclIso (locPres T g P₂) J' (e := Sum.inr) (fun _ => rfl) Sum.inr_injective).injective
    have key1 := locIso_incl T g P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl) Sum.inl_injective
      J' (a := Sum.inl) (fun _ => rfl) Sum.inl_injective (b := jointLocEmb)
      (jointLocEmb_val T g P₁ P₂) jointLocEmb_injective (by rintro (u | i) <;> rfl) ψ
    have key2 := locIso_incl T g P₂ (joint P₁ P₂) (e := Sum.inr) (fun _ => rfl) Sum.inr_injective
      J' (a := Sum.inr) (fun _ => rfl) Sum.inr_injective (b := jointLocEmb₂)
      (jointLocEmb₂_val T g P₁ P₂) jointLocEmb₂_injective (by rintro (u | i) <;> rfl)
      (canonicalIso P₁ P₂ ψ)
    have hc : inclIso P₂ (joint P₁ P₂) (e := Sum.inr) (fun _ => rfl) Sum.inr_injective
        (canonicalIso P₁ P₂ ψ) =
        inclIso P₁ (joint P₁ P₂) (e := Sum.inl) (fun _ => rfl) Sum.inl_injective ψ := by
      rw [canonicalIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hc] at key2
    have hswap := inclIso_aut (locPres T g (joint P₁ P₂)) J' (swapHom T g P₁ P₂)
      (swap_mapU_bijective T g P₁ P₂) (swap_mapV_bijective T g P₁ P₂)
      (jointLocEmb_val T g P₁ P₂) (jointLocEmb₂_val T g P₁ P₂) jointLocEmb_injective
      jointLocEmb₂_injective (by rintro (u | i | i) <;> rfl)
    rw [key2, ← hswap, ← key1, canonicalIso, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]

end Square

end ArithCoh.Infrastructure
