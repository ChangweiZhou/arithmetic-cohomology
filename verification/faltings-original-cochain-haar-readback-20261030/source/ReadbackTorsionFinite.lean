import ActualSurfaceCochainHaar
noncomputable section
set_option autoImplicit false
open NumberField Module
namespace ArithCoh.Faltings.ActualRR
variable {K : Type} [Field K] [NumberField K]
  (M : Type) [AddCommGroup M] [Module (𝓞 K) M] [Module.Finite (𝓞 K) M]
/-- Exact existing nonzero-annihilator proof,staged for the actual surface H1. -/
theorem numberRingTorsion_finite : Finite (Submodule.torsion (𝓞 K) M) := by
  let T : Type := ↥(Submodule.torsion (𝓞 K) (M))
  let addT : AddCommGroup T := inferInstanceAs
    (AddCommGroup (Submodule.torsion (𝓞 K) (M)))
  letI : AddCommGroup T := addT
  let modT : Module (𝓞 K) T := inferInstanceAs
    (Module (𝓞 K) (Submodule.torsion (𝓞 K) (M)))
  letI : Module (𝓞 K) T := modT
  let I := Module.annihilator (𝓞 K) T
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := 𝓞 K) (M := M))
  have hI : I ≠ ⊥ := by
    intro h
    have hmem : a ∈ I := by simpa only [Submodule.annihilator_top] using ha
    rw [h, Ideal.mem_bot] at hmem
    exact (nonZeroDivisors.ne_zero ha0) hmem
  letI : Finite ((𝓞 K) ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let hT := Module.isTorsionBySet_annihilator (𝓞 K) T
  let qmodT : Module ((𝓞 K) ⧸ I) T :=
    @Module.IsTorsionBySet.module (𝓞 K) T inferInstance addT modT I inferInstance hT
  letI : Module ((𝓞 K) ⧸ I) T := qmodT
  letI : @IsScalarTower (𝓞 K) ((𝓞 K) ⧸ I) T
      (inferInstance : SMul (𝓞 K) ((𝓞 K) ⧸ I)) qmodT.toSMul modT.toSMul :=
    @Module.IsTorsionBySet.isScalarTower (𝓞 K) T inferInstance addT modT I inferInstance hT
      (𝓞 K) inferInstance modT.toSMul inferInstance inferInstance
  letI : Module.Finite ((𝓞 K) ⧸ I) T :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ I) T
  exact Module.finite_of_finite ((𝓞 K) ⧸ I)
end ArithCoh.Faltings.ActualRR
