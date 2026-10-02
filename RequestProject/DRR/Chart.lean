module

public import RequestProject.DRR.ModuleDet
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Computing Steinitz classes through charts

A *chart* of a finitely generated module `M` over a Dedekind domain `R` (fraction field `K`) is an
injective `R`-linear map `j : M → V` into a finite-dimensional `K`-vector space whose image spans
`V`.  Then `K ⊗[R] M ≃ V` (`isBaseChange_of_chart`), and the Steinitz class of `M` is the class of the
determinant ideal of `range j` for any `K`-basis of `V` (`stClass_eq_detClass_of_chart`).

This is the tool to compute `stClass` and `modDet` on explicit modules; it is used for the
regression checks in `StExamples`.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.DRR

section Chart

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {M V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

omit [IsDedekindDomain R] in
/-- A chart exhibits `V` as the base change `K ⊗[R] M`. -/
theorem isBaseChange_of_chart (j : M →ₗ[R] V) (hinj : Function.Injective j)
    (hspan : Submodule.span K (LinearMap.range j : Set V) = ⊤) : IsBaseChange K j := by
  rw [← isLocalizedModule_iff_isBaseChange R⁰ K j]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs : algebraMap R K (s : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      have hxy' : algebraMap R K (s : R) • x = algebraMap R K (s : R) • y := by
        simpa [algebraMap_smul] using hxy
      exact smul_right_injective V hs hxy'
    · intro y
      refine ⟨(algebraMap R K (s : R))⁻¹ • y, ?_⟩
      show (s : R) • ((algebraMap R K (s : R))⁻¹ • y) = y
      rw [← algebraMap_smul K (s : R), smul_smul, mul_inv_cancel₀ hs, one_smul]
  · intro y
    let W : Submodule K V :=
      { carrier := {y | ∃ (m : M) (s : R⁰), s • y = j m}
        zero_mem' := ⟨0, 1, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨m₁, s₁, h₁⟩ ⟨m₂, s₂, h₂⟩
          refine ⟨s₂ • m₁ + s₁ • m₂, s₁ * s₂, ?_⟩
          have e₁ : ((s₁ : R⁰) : R) • y₁ = j m₁ := h₁
          have e₂ : ((s₂ : R⁰) : R) • y₂ = j m₂ := h₂
          show ((s₁ * s₂ : R⁰) : R) • (y₁ + y₂) = j (((s₂ : R⁰) : R) • m₁ + ((s₁ : R⁰) : R) • m₂)
          rw [map_add, map_smul, map_smul, ← e₁, ← e₂, Submonoid.coe_mul, smul_add, mul_smul,
            mul_smul, smul_comm ((s₁ : R⁰) : R) ((s₂ : R⁰) : R) y₁]
        smul_mem' := by
          rintro c y ⟨m, s, h⟩
          obtain ⟨r, t, ht, hc⟩ := IsFractionRing.div_surjective (A := R) c
          have htne : algebraMap R K t ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
          refine ⟨r • m, ⟨t, ht⟩ * s, ?_⟩
          have e : ((s : R⁰) : R) • y = j m := h
          show (((⟨t, ht⟩ * s : R⁰)) : R) • (c • y) = j (r • m)
          rw [map_smul, ← e, Submonoid.coe_mul, ← algebraMap_smul K (t * (s : R⁰)),
            ← algebraMap_smul K r, map_mul, smul_comm, ← mul_smul, ← hc, ← algebraMap_smul K (s : R)]
          rw [smul_smul]
          congr 1
          field_simp }
    have hW : W = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨m, 1, by simp⟩
    have : y ∈ W := by rw [hW]; trivial
    obtain ⟨m, s, h⟩ := this
    exact ⟨(m, s), h⟩
  · intro x₁ x₂ h
    exact ⟨1, by simp [hinj h]⟩

/-- **The Steinitz class through a chart.** -/
theorem stClass_eq_detClass_of_chart [Module.Finite R M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (j : M →ₗ[R] V) (hinj : Function.Injective j)
    (hspan : Submodule.span K (LinearMap.range j : Set V) = ⊤) :
    stClass R K M = detClass b (LinearMap.range j)
      (isUnit_detIdeal b _ (Module.Finite.iff_fg.mp (Module.Finite.range j)) hspan) := by
  classical
  let J : K ⊗[R] M ≃ₗ[K] V := (isBaseChange_of_chart j hinj hspan).equiv
  have hJ : (canLattice R K M).map (J.toLinearMap.restrictScalars R) = LinearMap.range j := by
    ext x
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by simp [J, IsBaseChange.equiv_tmul]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, by simp [J, IsBaseChange.equiv_tmul]⟩
  have h1 := detClass_map_equiv (canBasis R K M) b J (canLattice R K M) (isUnit_canLattice R K M)
  have h2 := detClass_congr_lattice b hJ
    (isUnit_detIdeal_map_equiv (canBasis R K M) b J _ (isUnit_canLattice R K M))
    (isUnit_detIdeal b _ (Module.Finite.iff_fg.mp (Module.Finite.range j)) hspan)
  unfold stClass
  rw [← h1, h2]

end Chart

end ArithCoh.DRR
