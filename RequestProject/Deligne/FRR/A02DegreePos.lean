import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-! # A02 `hpos`: horizontal primes have positive generic degree (worker wF1)

FRR (branch `claude/gifted-allen-66nogn`) has, for a horizontal prime `p` with horizontal Cartier
divisor `E`, `RR.primeGenericDegree_eq_unitRank : deg p = (originalSupportedUnitDetData C E).rank` and
`actualRRRestrictionUnitPointIndexEquiv C E σ : Fin rank ≃ primeHorizontalPointIndex K L`, where
`primeHorizontalPointIndex K L` is the abbreviation `MaximalSpectrum (ℂ ⊗[K] L)` and `L` the generic field
of `E`. This file proves the remaining mathematical input: `ℂ ⊗[K] L` is a nonzero ring (both factors are
nonzero and flat over the field `K`), so it has a maximal ideal and every such rank is positive.
* `frrA02_tensor_nontrivial`, `frrA02_maximalSpectrum_nonempty`, `frrA02_card_maximalSpectrum_pos`;
* **`frrA02_rank_pos_of_pointEquiv`**: `Fin r ≃ MaxSpec(ℂ ⊗[K] L) → (0 : ℝ) < r`.
The FRR-side statement `FaltingsZetaHorizontalDegreePos` (`∀ p, (C.f p.1).asIdeal = ⊥ →
0 < RR.primeGenericDegree C hregular hdim p`) is closed in `docs/consumer_patches/FaltingsZetaHorizontalDegreePos.lean`.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Deligne.FRR

section Points
variable (K L : Type) [Field K] [CommRing L] [Nontrivial L] [Algebra K L] [Algebra K ℂ]

/-- `ℂ ⊗[K] L ≠ 0` for a nonzero `K`-algebra `L` (both factors are free and nonzero over the field `K`). -/
theorem frrA02_tensor_nontrivial : Nontrivial (ℂ ⊗[K] L) := by
  haveI : Module.Free K ℂ := Module.Free.of_divisionRing K ℂ
  haveI : Module.Flat K ℂ := Module.Flat.of_free
  infer_instance

/-- `ℂ ⊗[K] L` has a maximal ideal: the horizontal point index of FRR is nonempty. -/
theorem frrA02_maximalSpectrum_nonempty : Nonempty (MaximalSpectrum (ℂ ⊗[K] L)) := by
  haveI := frrA02_tensor_nontrivial K L
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ℂ ⊗[K] L)
  exact ⟨⟨m, hm⟩⟩

theorem frrA02_card_maximalSpectrum_pos [Fintype (MaximalSpectrum (ℂ ⊗[K] L))] :
    0 < Fintype.card (MaximalSpectrum (ℂ ⊗[K] L)) := by
  haveI := frrA02_maximalSpectrum_nonempty K L
  exact Fintype.card_pos

/-- **Positivity of a rank indexed by the horizontal points.** If `Fin r ≃ MaxSpec(ℂ ⊗[K] L)`
(FRR's `actualRRRestrictionUnitPointIndexEquiv`), then `0 < r`. -/
theorem frrA02_rank_pos_of_pointEquiv {r : ℕ} (e : Fin r ≃ MaximalSpectrum (ℂ ⊗[K] L)) :
    (0 : ℝ) < r := by
  obtain ⟨i⟩ := frrA02_maximalSpectrum_nonempty K L
  have : 0 < r := Fin.pos (e.symm i)
  exact_mod_cast this

end Points
end ArithCoh.Deligne.FRR
