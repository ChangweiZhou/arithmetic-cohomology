import Mathlib.RingTheory.Kaehler.Basic

/-! A bijective scalar map induces a bijective canonical Kähler map. The proof
uses the actual differential presentation and injectivity on its free module,
so it applies to the structure-sheaf ring isomorphisms of affine charts. -/

noncomputable section
namespace ArithCoh.Archimedean
variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

 theorem kaehlerMap_bijective_of_bijective_algebraMap
    (h : Function.Bijective (algebraMap A B)) :
    Function.Bijective (KaehlerDifferential.map k k A B) := by
  refine ⟨?_, KaehlerDifferential.map_surjective_of_surjective k k A B h.surjective⟩
  let F : (A →₀ A) →ₗ[A] (B →₀ B) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap A B)).comp
      (Finsupp.lmapDomain A A (algebraMap A B))
  have hF : Function.Injective F := by
    change Function.Injective (fun x : A →₀ A =>
      Finsupp.mapRange (algebraMap A B) (map_zero _) (Finsupp.mapDomain (algebraMap A B) x))
    exact (Finsupp.mapRange_injective _ _ h.injective).comp
      (Finsupp.mapDomain_injective h.injective)
  apply LinearMap.ker_eq_bot.mp
  rw [KaehlerDifferential.ker_map_of_surjective k A B h.surjective]
  change (LinearMap.ker F).map _ = ⊥
  rw [LinearMap.ker_eq_bot.mpr hF, Submodule.map_bot]

 def kaehlerEquivOfBijectiveAlgebraMap
    (h : Function.Bijective (algebraMap A B)) :
    KaehlerDifferential k A ≃ₗ[A] KaehlerDifferential k B :=
  LinearEquiv.ofBijective (KaehlerDifferential.map k k A B)
    (kaehlerMap_bijective_of_bijective_algebraMap k A B h)

 theorem kaehlerEquivOfBijectiveAlgebraMap_D
    (h : Function.Bijective (algebraMap A B)) (a : A) :
    kaehlerEquivOfBijectiveAlgebraMap k A B h (KaehlerDifferential.D k A a) =
      KaehlerDifferential.D k B (algebraMap A B a) :=
  KaehlerDifferential.map_D k k A B a

end ArithCoh.Archimedean
