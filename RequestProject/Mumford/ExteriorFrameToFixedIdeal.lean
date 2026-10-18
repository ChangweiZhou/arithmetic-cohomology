module

public import RequestProject.Mumford.FrameToFixedIdeal
public import RequestProject.Mumford.OriginalS6ExteriorFrameScalarCore

/-! Actual top-exterior component maps into a fixed determinant ideal. The
reference-generator transition supplies the precise scalar normalization; the
full linear-equivalence square is proved, not assumed. -/

@[expose] public section
noncomputable section
namespace ArithCoh.Mumford.FiniteNormSquare

variable {R K N N' : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [Module.IsTorsionFree R K]
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {n : ℕ}

/-- The literal top-exterior map commutes with the independently constructed
maps into one fixed determinant ideal. The scalar relation uses the actual
basis determinant of the coefficient equivalence. -/
theorem exteriorFrameToFixedIdeal_naturality
    (I : Submodule R K) (b : Module.Basis (Fin n) R N)
    (c : Module.Basis (Fin n) R N') (u : N ≃ₗ[R] N')
    (δ δ' : K) (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hI : I = Submodule.span R {δ}) (hI' : I = Submodule.span R {δ'})
    (hchange : δ = δ' * algebraMap R K (c.det (fun i => u (b i)))) :
    frameToFixedIdeal I (detCoordinate b) δ hδ hI =
      (exteriorMapEquiv n u).trans
        (frameToFixedIdeal I (detCoordinate c) δ' hδ' hI') := by
  apply frameToFixedIdeal_naturality
  rw [ArithCoh.Mumford.OriginalS6Divisor.frameTransitionScalar_exteriorMap_eq_det]
  simpa only [Algebra.smul_def, mul_comm] using hchange

end ArithCoh.Mumford.FiniteNormSquare
