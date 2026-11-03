import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Topology.KrullDimension

/-! # The generic fibre `X ×_{Spec R} Spec K` (worker wF1, row Z15 (a))

`R` a domain, `K = Frac R`, `f : X ⟶ Spec R`; FRR's `genericFibre C` is `frrZGenFib K C.f` (`R = 𝓞 K`).
* `frrZGenBase K = Spec.map (algebraMap R K)` is a flat preimmersion, so the generic-fibre inclusion
  `frrZGenFibι K f` is one too (Mathlib base change); with `ZPreimmersionStalk` its stalk and residue-field
  maps are isomorphisms.
* `frrZGenBase_apply`, `frrZ_genericFibre_over`, `frrZ_genericFibre_range`: the image of `X_K` is `f⁻¹(⊥)`.
* `frrZ_fiber_two_points`: a fibre of topological dimension `1` has two distinct points.
* **`frrZ_genericFibre_closed_ne_generic`**: for integral `X` with `dim f.fiber ⊥ = 1`, a closed point of
  `X_K` does not map to the generic point of `X` (`X_K → X` is an embedding).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Deligne.FRR
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- `Spec K → Spec R` for `K = Frac R`. -/
abbrev frrZGenBase : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

instance frrZGenBase_isPreimmersion : IsPreimmersion (frrZGenBase (R := R) K) :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors R)

instance frrZGenBase_flat : Flat (frrZGenBase (R := R) K) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  haveI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

/-- The generic point `⊥` of `Spec R`. -/
abbrev frrZBot : Spec (CommRingCat.of R) := ⟨⊥, Ideal.isPrime_bot⟩

theorem frrZGenBase_apply (t : Spec (CommRingCat.of K)) : frrZGenBase (R := R) K t = frrZBot := by
  have ht : t.asIdeal = ⊥ := by
    have := t.isPrime
    exact (Ideal.eq_bot_of_prime t.asIdeal)
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R K) t.asIdeal = ⊥
  rw [ht, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The generic fibre `X ×_R K`. -/
abbrev frrZGenFib : Scheme.{u} := pullback f (frrZGenBase (R := R) K)

/-- Its inclusion into `X`. -/
abbrev frrZGenFibι : frrZGenFib K f ⟶ X := pullback.fst f (frrZGenBase (R := R) K)

/-- The points of the generic fibre lie over `⊥`. -/
theorem frrZ_genericFibre_over (p : frrZGenFib K f) :
    f (frrZGenFibι K f p) = frrZBot := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, frrZGenBase_apply]

/-- The image of the generic fibre is `f⁻¹(⊥)`. -/
theorem frrZ_genericFibre_range :
    Set.range (frrZGenFibι K f) = f ⁻¹' {frrZBot} := by
  rw [Scheme.Pullback.range_fst]
  congr 1
  ext s
  simp only [Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, ht⟩ => ht ▸ frrZGenBase_apply K t, fun hs => ?_⟩
  obtain ⟨t⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  exact ⟨t, (frrZGenBase_apply K t).trans hs.symm⟩

/-- A fibre of topological dimension `1` has two distinct points. -/
theorem frrZ_fiber_two_points {Y : Scheme.{u}} (h : X ⟶ Y) (s : Y)
    (hdim : topologicalKrullDim (h.fiber s) = 1) : ∃ a b : X, h a = s ∧ h b = s ∧ a ≠ b := by
  by_contra hne
  push_neg at hne
  haveI : Subsingleton (h ⁻¹' {s}) := ⟨fun a b => Subtype.ext (hne a b a.2 b.2)⟩
  have h0 : topologicalKrullDim (h.fiber s) ≤ 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (h.fiberHomeo s).isHomeomorph]
    exact topologicalKrullDim_zero_of_discreteTopology _
  rw [hdim] at h0
  exact absurd h0 (by decide)

/-- A closed point of the generic fibre is not the generic point of an integral `X` whose generic
fibre has dimension `1`. -/
theorem frrZ_genericFibre_closed_ne_generic [IsIntegral X]
    (hdim : topologicalKrullDim (f.fiber frrZBot) = 1) (x : frrZGenFib K f)
    (hx : IsClosed ({x} : Set (frrZGenFib K f))) :
    frrZGenFibι K f x ≠ genericPoint X := by
  intro hgen
  obtain ⟨a, b, ha, hb, hab⟩ := frrZ_fiber_two_points f frrZBot hdim
  have hr := frrZ_genericFibre_range K f
  obtain ⟨a', rfl⟩ : a ∈ Set.range (frrZGenFibι K f) := hr ▸ ha
  obtain ⟨b', rfl⟩ : b ∈ Set.range (frrZGenFibι K f) := hr ▸ hb
  have hemb := (frrZGenFibι K f).isEmbedding
  have key : ∀ c, c = x := fun c => by
    have hsp : frrZGenFibι K f x ⤳ frrZGenFibι K f c :=
      hgen ▸ (genericPoint_spec X).specializes (Set.mem_univ _)
    exact (hemb.isInducing.specializes_iff.mp hsp).mem_closed hx rfl
  exact hab (by rw [key a', key b'])

end ArithCoh.Deligne.FRR
