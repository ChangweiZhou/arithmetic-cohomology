import RequestProject.Faltings.OriginalInsertionHaarChiReadback

/-! The literal trace-normalized base covolume in original χ is converted to
the plain Haar covolume used by the actual flag calculation. No discriminant
constant or factor of two is folded into a determinant frame scalar. -/
noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory
open scoped nonZeroDivisors Classical
local macro "actualBaseHaar%" k:term:max : term => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalBaseHaarCovolume)
  `(@$id $k _ _)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

private theorem originalBaseIdealLattice_one :
    mixedEmbedding.idealLattice K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      mixedEmbedding.integerLattice K := by
  ext z
  rw [mixedEmbedding.mem_idealLattice]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx
    exact ⟨a, hz⟩
  · rintro ⟨a, rfl⟩
    exact ⟨algebraMap (𝓞 K) K a,
      (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨a, rfl⟩, rfl⟩

/-- The exact correction term in the checked χ readback has plain base volume. -/
theorem originalBaseHaar_log_normalization :
    Real.log (actualBaseHaar% K) -
        (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log 2 =
      Real.log (ZLattice.covolume (mixedEmbedding.integerLattice K) volume) := by
  change Real.log (ZLattice.covolume
      (mixedEmbedding.idealLattice K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
      (ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume)) - _ = _
  rw [ActualRR.actualHaarCovolume_smul _ volume _ (pow_pos (by norm_num) _),
    originalBaseIdealLattice_one,
    Real.log_mul (pow_ne_zero _ (by norm_num)) (ZLattice.covolume_ne_zero _ volume),
    Real.log_pow]
  ring

#print axioms originalBaseHaar_log_normalization
end ArithCoh.Faltings.RiemannRochConstruction
