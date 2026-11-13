import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility

noncomputable section
namespace ArithCoh.Archimedean.ComplexPointInsertion

theorem reciprocalProduct_cancel {A B x y g g' : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) (hs : g = g')
    (H : (A * (x / g)) * y = (B * (y / g')) * x) : A = B := by
  apply mul_right_cancel₀ (mul_ne_zero (div_ne_zero hx hg) hy)
  calc
    A * (x / g * y) = (B * (y / g')) * x := by simpa only [mul_assoc] using H
    _ = B * (x / g * y) := by rw [← hs]; ring

theorem rankOneTransport_inverse
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (hV : Module.finrank ℂ V = 1) (hW : Module.finrank ℂ W = 1)
    (x : TopExterior W) :
    topExteriorTransport e (topExteriorTransport e.symm x) = x := by
  apply (topExteriorRankOneEquiv W hW).injective
  rw [ActualCrossExteriorFibreCompatibility.rankOneTransport_natural e hV hW,
    ActualCrossExteriorFibreCompatibility.rankOneTransport_natural e.symm hW hV]
  exact e.apply_symm_apply _

end ArithCoh.Archimedean.ComplexPointInsertion
