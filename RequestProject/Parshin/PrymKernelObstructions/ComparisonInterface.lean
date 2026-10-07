import RequestProject.Parshin.PrymKernelObstructions.Algebra
import RequestProject.Parshin.PrymKernelObstructions.Normalization
import RequestProject.Parshin.PrymKernelComparison.Ledger

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymKernelObstructions

/-!
Compatibility between the independently proved obstruction/normalization
lemmas and the kernel-comparison development. These are module-map and
conditional numerical identities, not geometric realization statements.
-/

/-- Our actual unit row is exactly the comparison package's packet for the
identity detector and multiplication by a on the complementary summand. -/
theorem unitPacket_eq_comparison {R : Type*} [CommRing R] (a : R) :
    unitPacket a = PrymKernelComparison.packetMap
      (LinearMap.id : R →ₗ[R] R) (LinearMap.mulLeft R a) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  simp [unitPacket, PrymKernelComparison.packetMap]

/-- With no extra cohomological lattice correction, both developments retain
exactly the same vertical, analytic-torsion and source-normalization terms. -/
theorem arithmeticCorrection_eq_comparison (verticalEta verticalXi kappa fieldDegree
    torsionTarget torsionEta torsionXi : ℝ) :
    arithmeticCorrection verticalEta verticalXi kappa fieldDegree
      torsionTarget torsionEta torsionXi 0 =
      PrymKernelComparison.metricRemainder verticalEta verticalXi kappa fieldDegree
        torsionTarget torsionEta torsionXi := by
  simp [arithmeticCorrection, PrymKernelComparison.metricRemainder]

/-- The comparison package's corrected RR converter and degree test give the
same exact kernel LOWER budget as the reference-free normalization. Neither
a geometric RR identity nor a bound on the kernel is silently supplied. -/
theorem comparison_kernel_lower_budget_iff
    (W D H correction average full source kernel : ℝ)
    (hRR : 12 * average = 7 * W - 5 * D + correction)
    (hAverage : average = full + (61 / 63 : ℝ) * source - kernel) :
    W ≤ 3 * D + H ↔
      kernel ≥ (61 / 63 : ℝ) * source + full - (4 / 3 : ℝ) * D -
        (7 * H + correction) / 12 := by
  have hFactor : average = full + ((61 / 63 : ℝ) * source - kernel) := by
    linarith
  have hConverter := PrymKernelComparison.kernel_degree_converter
    W D correction average full ((61 / 63 : ℝ) * source - kernel) hRR hFactor
  have hDegree := PrymKernelComparison.degree_test_iff
    W D correction H full ((61 / 63 : ℝ) * source - kernel) hConverter
  calc
    W ≤ 3 * D + H ↔
        full + ((61 / 63 : ℝ) * source - kernel) ≤
          (4 / 3 : ℝ) * D + (7 * H + correction) / 12 := hDegree
    _ ↔ average ≤ (4 / 3 : ℝ) * D + (7 * H + correction) / 12 := by
      rw [hFactor]
    _ ↔ kernel ≥ (61 / 63 : ℝ) * source + full - (4 / 3 : ℝ) * D -
        (7 * H + correction) / 12 :=
      kernel_lower_budget_iff average full source kernel D
        ((7 * H + correction) / 12) hAverage

end ArithCoh.Parshin.PrymKernelObstructions
