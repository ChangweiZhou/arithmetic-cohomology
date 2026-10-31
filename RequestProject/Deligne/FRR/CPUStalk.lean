import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # M5b-CPU (5): the point ideal of a field-valued point and the uniformizer locally (worker wF3)

* `frrCPU_local_generation` (algebra): if `A_𝔭` has maximal ideal `(π/1)`, every `c ∈ 𝔭` satisfies
  `h·c = π·u` for some `h ∉ 𝔭`.
* `frrCPU_mem_maximalIdeal_iff`: for a local homomorphism `ψ` from a local ring to a field,
  `s ∈ 𝔪 ↔ ψ s = 0`.
* **`frrCPU_primeIdealOf_eq_ker`**: for `z : Spec Ω ⟶ X` (`Ω` a field) with closed point `x` in an
  affine open `V`, the prime of `x` in `Γ(X, V)` is the kernel of `c ↦ ψ(germ_x c)`, where
  `ψ = stalkClosedPointTo z : O_{X,x} → Ω`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace ArithCoh.Deligne.FRR

/-- Principal maximal ideal of `A_𝔭` gives local generation by `π` on `A`. -/
theorem frrCPU_local_generation {A Ap : Type*} [CommRing A] [CommRing Ap] [IsLocalRing Ap]
    [Algebra A Ap]     (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime Ap p] (π : A)
    (hm : maximalIdeal Ap = Ideal.span {algebraMap A Ap π}) (c : A) (hc : c ∈ p) :
    ∃ h u : A, h ∉ p ∧ h * c = π * u := by
  have hcm : algebraMap A Ap c ∈ maximalIdeal Ap :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p c).mpr hc
  rw [hm, Ideal.mem_span_singleton'] at hcm
  obtain ⟨z, hz⟩ := hcm
  obtain ⟨⟨w, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have hspec := IsLocalization.mk'_spec Ap w s
  change IsLocalization.mk' Ap w s * algebraMap A Ap π = algebraMap A Ap c at hz
  have heq : algebraMap A Ap (c * s) = algebraMap A Ap (π * w) := by
    rw [map_mul, map_mul, ← hz, ← hspec]; ring
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.primeCompl Ap).mp heq
  refine ⟨t * s, t * w, (p.primeCompl.mul_mem t.2 s.2 : _), ?_⟩
  calc (t : A) * s * c = t * (c * s) := by ring
    _ = t * (π * w) := ht
    _ = π * (t * w) := by ring

/-- A local homomorphism to a field kills exactly the maximal ideal. -/
theorem frrCPU_mem_maximalIdeal_iff {S Ω : Type*} [CommRing S] [IsLocalRing S] [Field Ω]
    (ψ : S →+* Ω) [IsLocalHom ψ] (s : S) : s ∈ maximalIdeal S ↔ ψ s = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hs
    by_contra h0
    exact hs (isUnit_of_map_unit ψ s (IsUnit.mk0 _ h0))
  · intro h0 hs
    have := hs.map ψ
    rw [h0] at this
    exact not_isUnit_zero this

universe u
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (z : Spec (CommRingCat.of Ω) ⟶ X)

/-- **The prime of the closed point of `z` is the kernel of evaluation at `z`.** -/
theorem frrCPU_primeIdealOf_eq_ker {V : X.Opens} (hV : IsAffineOpen V)
    (hx : z (closedPoint (CommRingCat.of Ω)) ∈ V) :
    (hV.primeIdealOf ⟨_, hx⟩).asIdeal =
      RingHom.ker ((Scheme.stalkClosedPointTo z).hom.comp (X.presheaf.germ V _ hx).hom) := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨_, hx⟩ : V)
  haveI := hV.isLocalization_stalk ⟨_, hx⟩
  ext c
  have h1 := IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk ((⟨_, hx⟩ : V) : X)) (hV.primeIdealOf ⟨_, hx⟩).asIdeal c
  rw [← h1, frrCPU_mem_maximalIdeal_iff (Scheme.stalkClosedPointTo z).hom, RingHom.mem_ker]
  rfl

end ArithCoh.Deligne.FRR
