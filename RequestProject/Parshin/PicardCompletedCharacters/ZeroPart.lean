import RequestProject.Parshin.PicardCompletedCharacters.Products
import RequestProject.Parshin.PicardInvariantNormalization.CompletedCover
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open MvPowerSeries PicardToricIntegration PicardInvariantNormalization
variable {R : Type*} [CommRing R]
local instance ZeroPartSelfAction (s : R) : MulAction (SeriesNode s) (SeriesNode s) :=
  Monoid.toMulAction _
local instance ZeroPartSelfModule (s : R) : Module (SeriesNode s) (SeriesNode s) :=
  Semiring.toModule

/-- The degree-zero projector lands in the actual completed base image. -/
theorem zero_projection_in_base (s : R) (x : SeriesNode s) :
    projection s 0 x ∈ (completedBaseMap s).range := by
  obtain ⟨a,ha⟩ := completed_residue_span s x
  rw [ha,map_sum]
  apply Subring.sum_mem
  intro r _
  rw [projection_residue]
  split_ifs with hr
  · have hd : r 0 = r 1 := by
      have hh : ∀ r : CubeResidue, weight (residueExponent r) = 0 → r 0 = r 1 := by decide
      exact hh r hr
    rw [← hd,mul_assoc,← mul_pow,series_node_relation]
    rw [← completedBaseMap_scalar,← map_pow,← map_mul]
    exact RingHom.mem_range_self _ _
  · exact Subring.zero_mem _

/-- The actual degree-zero subring equals the actual base image. -/
theorem zero_part_iff (s : R) (x : SeriesNode s) :
    projection s 0 x = x ↔ x ∈ (completedBaseMap s).range := by
  constructor
  · intro h
    rw [← h]
    exact zero_projection_in_base s x
  · rintro ⟨b,rfl⟩
    simp only [projection_base,ite_true]

/-- Canonical equivalence with the actual base image, with no normality premise. -/
def base_range_equiv (s : R) : SeriesNode (s^3) ≃+* (completedBaseMap s).range :=
  RingEquiv.ofBijective (completedBaseMap s).rangeRestrict
    ⟨fun a b h => PicardInvariantNormalization2.completedBaseMap_injective s
      (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
end ArithCoh.Parshin.PicardCompletedCharacters
