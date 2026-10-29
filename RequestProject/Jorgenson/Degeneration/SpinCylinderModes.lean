module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderL2

/-! # Isometric embeddings of actual spin modes in cylinder L²

Each genuine half-integral angular function multiplies the radial L²
coefficient on the actual Fermi product measure. The map is linear on
almost-everywhere classes and isometric. No abstract supplied mode Hilbert
space or separation equivalence is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderModeEmbedding (n : ℤ) : RadialL2 →ₗᵢ[ℂ] CylinderL2 where
  toFun f := (cylinderMode_memLp n f).toLp (fun p => cylinderModeWeight n p * f p.1)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(cylinderMode_memLp n (f + g)).coeFn_toLp,
      (cylinderMode_memLp n f).coeFn_toLp, (cylinderMode_memLp n g).coeFn_toLp,
      cylinderFst_measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add ((cylinderMode_memLp n f).toLp _) ((cylinderMode_memLp n g).toLp _)]
      with p h1 h2 h3 h4 h5
    have hrad : (f + g) p.1 = f p.1 + g p.1 := by
      simpa only [Function.comp_apply, Pi.add_apply] using h4
    rw [h1, h5, Pi.add_apply, h2, h3, hrad, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(cylinderMode_memLp n (c • f)).coeFn_toLp,
      (cylinderMode_memLp n f).coeFn_toLp,
      cylinderFst_measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((cylinderMode_memLp n f).toLp _)] with p h1 h2 h3 h4
    have hrad : (c • f) p.1 = c * f p.1 := by
      simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using h3
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, hrad]
    change cylinderModeWeight n p * (c * f p.1) = c * (cylinderModeWeight n p * f p.1)
    ring
  norm_map' f := by
    change ‖(cylinderMode_memLp n f).toLp (fun p => cylinderModeWeight n p * f p.1)‖ = ‖f‖
    rw [Lp.norm_toLp]
    calc
      _ = ENNReal.toReal (eLpNorm (radialLift f) 2 cylinderMeasure) := by
        apply congrArg ENNReal.toReal
        apply eLpNorm_congr_norm_ae
        filter_upwards [coeFn_radialLift f] with p hp
        rw [hp, norm_mul, cylinderModeWeight_norm, one_mul]
      _ = ‖radialLift f‖ := rfl
      _ = ‖f‖ := radialLift.norm_map f

theorem coeFn_cylinderModeEmbedding (n : ℤ) (f : RadialL2) :
    (cylinderModeEmbedding n f : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => cylinderModeWeight n p * f p.1 := (cylinderMode_memLp n f).coeFn_toLp

/-- The mode embedding preserves the literal radial Hilbert norm. -/
theorem cylinderModeEmbedding_norm (n : ℤ) (f : RadialL2) : ‖cylinderModeEmbedding n f‖ = ‖f‖ :=
  (cylinderModeEmbedding n).norm_map f

/-- Its range is a genuine closed angular-mode subspace of the cylinder. -/
theorem cylinderModeEmbedding_isClosed_range (n : ℤ) :
    IsClosed (Set.range (cylinderModeEmbedding n)) :=
  (cylinderModeEmbedding n).isometry.isClosedEmbedding.isClosed_range

end ArithCoh.Jorgenson.Degeneration.Spin
