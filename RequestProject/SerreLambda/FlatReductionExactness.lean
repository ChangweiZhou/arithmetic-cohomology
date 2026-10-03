module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Exactness detection by actual scalar reduction

This is the elementary local algebra needed for the arithmetic amplitude route.
The reduced differential is Mathlib's actual `QuotSMulTop.map`. A cycle that
becomes a boundary modulo `r` is a boundary plus `r` times an actual cycle,
provided `r` is regular on the outgoing term. Finite generation and Nakayama
then detect exactness. The geometric identification with a fibre complex is a
separate obligation and is not assumed as a property of the arithmetic curve.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped Pointwise nonZeroDivisors

namespace ArithCoh.SerreLambda

variable {R : Type*} [CommRing R]
  (S : ShortComplex (ModuleCat R)) (r : R)

/-- A cocycle which is a reduced boundary is a boundary plus a scalar
multiple of a genuine cocycle. Regularity is used on the outgoing term. -/
theorem cycle_lift_of_reduction_exact (hreg : IsSMulRegular S.X₃ r)
    (hex : Function.Exact (QuotSMulTop.map r S.f.hom) (QuotSMulTop.map r S.g.hom))
    (z : S.X₂) (hz : S.g z = 0) :
    ∃ (w : S.X₂) (b : S.X₁), S.g w = 0 ∧ z = S.f b + r • w := by
  have hz' : QuotSMulTop.map r S.g.hom (Submodule.Quotient.mk z) = 0 := by
    simp [hz]
  obtain ⟨b', hb'⟩ := (hex (Submodule.Quotient.mk z)).mp hz'
  obtain ⟨b, rfl⟩ := (Submodule.mkQ_surjective (r • (⊤ : Submodule R S.X₁))) b'
  have hmem : z - S.f b ∈ r • (⊤ : Submodule R S.X₂) :=
    (Submodule.Quotient.eq _).mp hb'.symm
  obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hw0 : S.g w = 0 := by
    apply hreg.right_eq_zero_of_smul
    rw [← map_smul, hw, map_sub, hz, S.moduleCat_zero_apply, sub_self]
  refine ⟨w, b, hw0, ?_⟩
  rw [hw]
  abel

/-- The actual cycle/boundary quotient is scalar-divisible under the reduced
exactness condition. No cohomology comparison is substituted for the maps. -/
theorem homology_smul_surjective_of_reduction_exact
    (hreg : IsSMulRegular S.X₃ r)
    (hex : Function.Exact (QuotSMulTop.map r S.f.hom) (QuotSMulTop.map r S.g.hom)) :
    Function.Surjective (fun x : S.moduleCatLeftHomologyData.H => r • x) := by
  intro x
  obtain ⟨z, rfl⟩ := (Submodule.mkQ_surjective (LinearMap.range S.moduleCatToCycles)) x
  obtain ⟨w, b, hw, hz⟩ := cycle_lift_of_reduction_exact S r hreg hex z.val z.property
  refine ⟨Submodule.Quotient.mk (⟨w, hw⟩ : LinearMap.ker S.g.hom), ?_⟩
  change (Submodule.Quotient.mk (r • (⟨w, hw⟩ : LinearMap.ker S.g.hom)) :
    LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) = Submodule.Quotient.mk z
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-b, ?_⟩
  apply Subtype.ext
  change S.f (-b) = r • w - z.val
  rw [map_neg, hz]
  abel

/-- The precise finite-generation step: a Jacobson-radical scalar cannot act
surjectively on a nonzero finite module. -/
theorem finite_subsingleton_of_smul_surjective (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hr : r ∈ (⊥ : Ideal R).jacobson)
    (hdiv : Function.Surjective (fun x : M => r • x)) : Subsingleton M := by
  have htop : (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {r}) ⊤ Module.Finite.fg_top
      (by
        intro x _
        obtain ⟨y, rfl⟩ := hdiv x
        exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) (Submodule.mem_top))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ (⊤ : Submodule R M) := Submodule.mem_top
  rw [htop] at hx
  exact hx

/-- Finite actual homology and actual reduction exactness imply original
exactness. This is the local Nakayama step, with every hypothesis visible. -/
theorem exact_of_reduction_exact [Module.Finite R S.homology]
    (hr : r ∈ (⊥ : Ideal R).jacobson) (hreg : IsSMulRegular S.X₃ r)
    (hex : Function.Exact (QuotSMulTop.map r S.f.hom) (QuotSMulTop.map r S.g.hom)) :
    S.Exact := by
  let e := S.moduleCatHomologyIso.toLinearEquiv
  letI : Module.Finite R S.moduleCatLeftHomologyData.H := Module.Finite.equiv e
  have hzero := finite_subsingleton_of_smul_surjective r S.moduleCatLeftHomologyData.H hr
    (homology_smul_surjective_of_reduction_exact S r hreg hex)
  letI : Subsingleton S.homology := e.toEquiv.subsingleton_congr.mpr hzero
  exact (S.exact_iff_isZero_homology).mpr (ModuleCat.isZero_of_subsingleton _)

end ArithCoh.SerreLambda
