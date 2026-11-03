import RequestProject.Infrastructure.CotangentDetMap

/-!
# Inclusions of presentations related by an automorphism give the same comparison map

General infrastructure. Let `P ⊆ Q` be an inclusion of presentations of `S` in two ways, by
`e` and by `e'`. Suppose `σ : Q → Q` is a morphism of presentations whose maps on `I/I²` and on
`Ω ⊗ S` are bijective, and `σ(X_{e i}) = X_{e' i}`. Then **`inclIso_aut`**:
`inclIso P Q e = inclIso P Q e'`.

The proof transports a complement along `σ` (`Complement.map`). The adapted bases change by `σ`
(`Split.top_map`), and `σ` acts trivially on the determinant line (`canonicalIso_map` together with
`canonicalIso_self`).
-/

noncomputable section

open Module MvPolynomial Algebra

namespace ArithCoh.Infrastructure

section Transport

variable {B : Type*} [CommRing B] {N M M' : Type*} [AddCommGroup N] [Module B N]
  [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M']

/-- Transport of a splitting along an isomorphism of the target. -/
def Split.map {u : N →ₗ[B] M} {m : ℕ} (s : Split u m) (f : M ≃ₗ[B] M') :
    Split (f.toLinearMap ∘ₗ u) m where
  ℓ := f ∘ s.ℓ
  π := s.π ∘ₗ f.symm.toLinearMap
  π_u x := by simp [s.π_u]
  π_ℓ j := by simp [s.π_ℓ]
  ker x hx := by
    obtain ⟨y, hy⟩ := s.ker (f.symm x) (by simpa using hx)
    exact ⟨y, by simp [hy]⟩
  inj := f.injective.comp s.inj

lemma Split.top_map [Nontrivial B] {u : N →ₗ[B] M} {m : ℕ} (s : Split u m) (f : M ≃ₗ[B] M')
    (b : Basis (Fin (finrank B N)) B N) :
    (s.map f).top b = mapBasis f (s.top b) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [Split.top_apply, mapBasis_apply, Split.top_apply, Fin.cast_cast]
  have : ⇑f ∘ Fin.append (u ∘ b) s.ℓ = Fin.append ((f.toLinearMap ∘ₗ u) ∘ b) (s.map f).ℓ := by
    rw [comp_fin_append]; rfl
  rw [← this]
  rfl

variable {E F E' F' E₂ F₂ : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
  [AddCommGroup E'] [Module B E'] [AddCommGroup F'] [Module B F'] [AddCommGroup E₂] [Module B E₂]
  [AddCommGroup F₂] [Module B F₂]

/-- Transport of a complement along isomorphisms of the targets compatible with `d`. -/
def Complement.map {u : E →ₗ[B] E'} {v : F →ₗ[B] F'} {d : E' →ₗ[B] F'} {m : ℕ}
    (C : Complement u v d m) (fE : E' ≃ₗ[B] E₂) (fF : F' ≃ₗ[B] F₂) {d₂ : E₂ →ₗ[B] F₂}
    (hd : ∀ x, d₂ (fE x) = fF (d x)) :
    Complement (fE.toLinearMap ∘ₗ u) (fF.toLinearMap ∘ₗ v) d₂ m where
  sE := C.sE.map fE
  sF := C.sF.map fF
  ℓ_eq j := by simp [Split.map, C.ℓ_eq, hd]
  π_d x := by
    simp only [Split.map, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have : fF.symm (d₂ x) = d (fE.symm x) := by
      rw [LinearEquiv.symm_apply_eq, ← hd, LinearEquiv.apply_symm_apply]
    rw [this, C.π_d]

end Transport

section Aut

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S]
variable {ι κ : Type*} [Finite ι] [Finite κ] (P : Generators R S ι) (Q : Generators R S κ)
  (σ : Q.Hom Q) (hu : Function.Bijective (mapU Q Q σ)) (hv : Function.Bijective (mapV Q Q σ))
  [Module.Free S P.toExtension.Cotangent] [Module.Finite S P.toExtension.Cotangent]
  [Module.Free S Q.toExtension.Cotangent] [Module.Finite S Q.toExtension.Cotangent]

include hu hv in
/-- `σ` acts trivially on the determinant line. -/
lemma gen_mapBasis_aut (eb : Basis (Fin (finrank S Q.toExtension.Cotangent)) S Q.toExtension.Cotangent)
    (fb : Basis (Fin (finrank S Q.toExtension.CotangentSpace)) S Q.toExtension.CotangentSpace) :
    gen (mapBasis (LinearEquiv.ofBijective _ hu) eb) (mapBasis (LinearEquiv.ofBijective _ hv) fb) =
      gen eb fb := by
  rw [← canonicalIso_map Q Q σ hu hv eb fb, canonicalIso_self]
  rfl

variable {e e' : ι → κ} (hval : ∀ i, Q.val (e i) = P.val i) (hval' : ∀ i, Q.val (e' i) = P.val i)
  (he : Function.Injective e) (he' : Function.Injective e')
  (hσ : ∀ i, σ.val (e i) = X (e' i))

include hσ in
lemma inclHom_aut : σ.comp (inclHom P Q hval) = inclHom P Q hval' := by
  ext i
  simp [inclHom, hσ]

include hσ in
lemma inclU_aut : inclU P Q hval' = mapU Q Q σ ∘ₗ inclU P Q hval := by
  rw [inclU, ← inclHom_aut P Q σ hval hval' hσ, Generators.Hom.toExtensionHom_comp,
    Extension.Cotangent.map_comp]
  rfl

include hσ in
lemma inclV_aut : inclV P Q hval' = mapV Q Q σ ∘ₗ inclV P Q hval := by
  rw [inclV, ← inclHom_aut P Q σ hval hval' hσ, Generators.Hom.toExtensionHom_comp,
    Extension.CotangentSpace.map_comp]
  rfl

include hu hv hσ in
/-- **Inclusions related by an automorphism give the same comparison isomorphism.** -/
theorem inclIso_aut : inclIso P Q hval he = inclIso P Q hval' he' := by
  set σE := LinearEquiv.ofBijective _ hu
  set σF := LinearEquiv.ofBijective _ hv
  have hd : ∀ x, Q.toExtension.cotangentComplex (σE x) = σF (Q.toExtension.cotangentComplex x) :=
    fun x => (Extension.CotangentSpace.map_cotangentComplex _ x).symm
  let C := inclComplement P Q hval he
  let C' := C.map σE σF hd
  have h' : HasComplement (σE.toLinearMap ∘ₗ inclU P Q hval) (σF.toLinearMap ∘ₗ inclV P Q hval)
      Q.toExtension.cotangentComplex := ⟨_, ⟨C'⟩⟩
  refine LinearEquiv.ext fun φ => ?_
  set eb := Module.finBasis S P.toExtension.Cotangent
  set fb := Module.finBasis S P.toExtension.CotangentSpace
  rw [eq_smul_gen eb fb φ, map_smul, map_smul]
  congr 1
  rw [inclIso_gen P Q hval he C eb fb, inclIso, iotaEquiv_apply,
    iota_congr (inclU_aut P Q σ hval hval' hσ) (inclV_aut P Q σ hval hval' hσ)
      (hasComplement_incl P Q hval' he') h', iota_gen h' C' eb fb]
  simp only [C', Complement.map]
  rw [Split.top_map, Split.top_map]
  exact (gen_mapBasis_aut Q σ hu hv _ _).symm

end Aut

end ArithCoh.Infrastructure
