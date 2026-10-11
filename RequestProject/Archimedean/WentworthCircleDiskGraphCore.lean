module

public import RequestProject.Archimedean.WentworthCircleDiskModes

set_option autoImplicit false

/-!
# Actual disk modes form a core for the circle multiplier

For every boundary function in the maximal |V| domain, its two-sided Fourier
partial sums and their actual scaled disk normal traces converge jointly in
L² × L². Thus the geometric mode realization reaches the whole maximal graph,
not only individual eigenvectors. This does not construct the exterior
punctured-surface Dirichlet-to-Neumann operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

/-- Fourier summation in the genuine boundary Hilbert space. -/
theorem hasSum_boundary_modes (f : H) :
    HasSum (fun n : ℤ => coeff f n • mode n) f :=
  HilbertBasis.hasSum_repr fourierBasis f

/-- The maximal multiplier graph is the joint limit of actual harmonic disk
boundary modes and their scaled outward normal traces. The finite-sum net in
`HasSum` retains all positive and negative frequencies. -/
theorem hasSum_disk_normal_graph (f : absDDomain) (ε : ℝ) (hε : ε ≠ 0) :
    HasSum (fun n : ℤ =>
      (coeff f.val n • mode n,
       coeff f.val n • ((ε : ℂ) • diskNormalTrace n ε hε)))
      (f.val, absD f) := by
  have hN := hasSum_boundary_modes (absD f)
  have hN' : HasSum (fun n : ℤ =>
      coeff f.val n • ((ε : ℂ) • diskNormalTrace n ε hε)) (absD f) := by
    simpa only [diskNormalTrace_scaled, absD_mode, coeff_absD, smul_smul,
      mul_comm] using hN
  exact (hasSum_boundary_modes f.val).prodMk hN'

end ArithCoh.Archimedean.WentworthCircle

end
