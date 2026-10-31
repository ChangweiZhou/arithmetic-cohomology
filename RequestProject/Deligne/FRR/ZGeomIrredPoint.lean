import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # The generic residue field after a finite separable base change (worker wF1, row Z15 (b))

Mathlib only.
* `frrZ_isDomain_of_unique_prime`: `K'/K` finite separable, `F ⊗_K K'` with at most one prime ⇒ a domain
  (reduced: formally unramified base change; unique prime = nilradical = 0).
* **`frrZ_genericResidue_unique_prime`**: `Y → Spec K` with `Y` irreducible and `Y ×_K K'` irreducible
  (`frrZBCK'`), `K'/K` finite, `η` the generic point of `Y`: `κ(η) ⊗_K K'` has exactly one prime.
  (`Spec(κ(η) ⊗_K K') ≅ Spec κ(η) ×_Y (Y ×_K K')` (`pullbackRightPullbackFstIso`, `pullbackSpecIso`)
  embeds in `Y ×_K K'` onto the points over `η` (base change of the preimmersion `Spec κ(η) → Y`);
  the generic point of `Y ×_K K'` lies over `η` and specialises to every such point; all primes of the
  Artinian ring `κ(η) ⊗_K K'` are maximal.)
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
universe u

/-- **A finite separable base change with a single prime is a domain**: `F ⊗_K K'` is reduced
(`K'/K` separable, so formally unramified, and this is preserved by base change), so its unique prime is
its nilradical `0`. -/
theorem frrZ_isDomain_of_unique_prime {K F K' : Type u} [Field K] [Field F] [Algebra K F] [Field K']
    [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    (h : ∀ p q : PrimeSpectrum (F ⊗[K] K'), p = q) : IsDomain (F ⊗[K] K') := by
  haveI : Nontrivial (F ⊗[K] K') :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K F K'
      (algebraMap K F).injective (algebraMap K K').injective
  haveI : Algebra.FormallyUnramified K K' := Algebra.FormallyUnramified.of_isSeparable K K'
  haveI : Algebra.EssFiniteType F (F ⊗[K] K') := inferInstance
  haveI : IsReduced (F ⊗[K] K') := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[K] K')
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (F ⊗[K] K')) := inferInstance
  have hp : p.asIdeal = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hnil : x ∈ nilradical (F ⊗[K] K') := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro J hJ
      have := h p ⟨J, hJ⟩
      rw [this] at hx
      exact hx
    exact (IsReduced.eq_zero x ((mem_nilradical).mp hnil))
  haveI : (⊥ : Ideal (F ⊗[K] K')).IsPrime := hp ▸ p.isPrime
  exact IsDomain.of_bot_isPrime _

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] [Module.Finite K K']
  {Y : Scheme.{u}} (str : Y ⟶ Spec (CommRingCat.of K)) [IrreducibleSpace Y]

/-- `Y ×_K K'`. -/
abbrev frrZBCK' : Scheme.{u} := pullback str (Spec.map (CommRingCat.ofHom (algebraMap K K')))

/-- **Points over the generic point**: if `Y ×_K K'` is irreducible, then `κ(η) ⊗_K K'` has exactly one
prime. (Points of `Spec(κ(η) ⊗_K K') = Spec κ(η) ×_Y (Y ×_K K')` embed in `Y ×_K K'` over `η`; the generic
point of `Y ×_K K'` lies over `η` and specialises to each of them; primes of the Artinian ring
`κ(η) ⊗_K K'` are maximal.) `K` acts on `κ(η)` through `Spec κ(η) → Y → Spec K` (`hj`). -/
theorem frrZ_genericResidue_unique_prime
    [IrreducibleSpace (frrZBCK' (K' := K') str)] [Algebra K (Y.residueField (genericPoint Y))]
    (hj : Y.fromSpecResidueField (genericPoint Y) ≫ str =
      Spec.map (CommRingCat.ofHom (algebraMap K (Y.residueField (genericPoint Y))))) :
    ∀ p q : PrimeSpectrum (Y.residueField (genericPoint Y) ⊗[K] K'), p = q := by
  let η := genericPoint Y
  let e := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let j := Y.fromSpecResidueField η
  let T : pullback j (pullback.fst str e) ≅
      Spec (CommRingCat.of (Y.residueField η ⊗[K] K')) :=
    pullbackRightPullbackFstIso str e j ≪≫ pullback.congrHom hj rfl ≪≫
      pullbackSpecIso K (Y.residueField η) K'
  haveI : IsArtinianRing (Y.residueField η ⊗[K] K') := IsArtinianRing.of_finite (Y.residueField η) _
  -- the base change `Y ×_K K' → Y` is surjective, so the generic point lies over `η`
  haveI : Surjective e := ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  let ξ := genericPoint (frrZBCK' (K' := K') str)
  have hξ : pullback.fst str e ξ = η := by
    have h1 := (genericPoint_spec (frrZBCK' (K' := K') str)).image (pullback.fst str e).continuous
    rw [Set.image_univ, (pullback.fst str e).surjective.range_eq, closure_univ] at h1
    exact h1.eq (genericPoint_spec Y)
  have hrange : ∀ z, pullback.fst str e z = η →
      z ∈ Set.range (pullback.snd j (pullback.fst str e)) := fun z hz => by
    rw [Scheme.Pullback.range_snd, Scheme.range_fromSpecResidueField]
    exact hz
  obtain ⟨a₀, ha₀⟩ := hrange ξ hξ
  have hemb := (pullback.snd j (pullback.fst str e)).isEmbedding
  have hall : ∀ a, a = a₀ := fun a => by
    have hsp : pullback.snd j (pullback.fst str e) a₀ ⤳ pullback.snd j (pullback.fst str e) a :=
      ha₀ ▸ (genericPoint_spec (frrZBCK' (K' := K') str)).specializes (Set.mem_univ _)
    have hsp' := (hemb.isInducing.specializes_iff.mp hsp).map T.hom.continuous
    have hle := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp'
    have hmax := IsArtinianRing.isMaximal_of_isPrime (T.hom a₀).asIdeal
    have heq : T.hom a₀ = T.hom a :=
      PrimeSpectrum.ext (hmax.eq_of_le (T.hom a).isPrime.ne_top hle)
    exact (T.hom.isOpenEmbedding.injective heq).symm
  suffices H : ∀ p q : Spec (CommRingCat.of (Y.residueField η ⊗[K] K')), p = q from H
  intro p q
  have hp : T.hom (T.inv p) = p := Scheme.inv_hom_apply T p
  have hq : T.hom (T.inv q) = q := Scheme.inv_hom_apply T q
  rw [← hp, ← hq, hall (T.inv p), hall (T.inv q)]

end ArithCoh.Deligne.FRR
