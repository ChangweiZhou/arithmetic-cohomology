module

public import RequestProject.Archimedean.WentworthCircleRealProjection
public import RequestProject.Archimedean.WentworthCirclePeriodicTrace

set_option autoImplicit false

/-!
# The genuine real-valued Haar-L² boundary space is a CLOSED real subspace

The real projection is constructed pointwise on complex Haar-L². Its
idempotence is proved from ofReal (Re (ofReal x)) = ofReal x.
Consequently its range is the closed fixed-point space of a bounded
real-linear projection. Every original continuous periodic REAL
function's genuine L² class belongs to that range.

This is the real Hilbert target in Wentworth's trace-density gate;
it prevents identifying the target with the full complex boundary
space before the paper's separate complexification step.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory

/-- Idempotence of the ACTUAL pointwise real projection on the
genuine complex Haar-L² space. There is no supplied projection law. -/
theorem realPartH_idempotent (f : H) :
    realPartH (realPartH f) = realPartH f := by
  apply Lp.ext
  filter_upwards
    [(Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL
      2 AddCircle.haarAddCircle (realPartH f),
     (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL
      2 AddCircle.haarAddCircle f]
    with θ houter hinner
  rw [houter, hinner]
  simp [realPartH, Complex.ofReal_re]

/-- The real boundary subspace has precisely the fixed points of
the genuine real-part projection. -/
theorem mem_realBoundarySubspace_iff (f : H) :
    f ∈ realBoundarySubspace ↔ realPartH f = f := by
  change (∃ g : H, realPartH g = f) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    exact realPartH_idempotent g
  · intro hf
    exact ⟨f, hf⟩

/-- The actual real-valued Haar-L² boundary subspace is CLOSED
in the complex ambient Haar Hilbert norm. -/
theorem realBoundarySubspace_isClosed :
    IsClosed (realBoundarySubspace : Set H) := by
  have hSet :
      (realBoundarySubspace : Set H) =
        {f : H | realPartH f = f} := by
    ext f
    exact mem_realBoundarySubspace_iff f
  rw [hSet]
  exact isClosed_eq realPartH.continuous continuous_id

/-- Every genuine periodic REAL function maps to an L² class fixed
by the actual pointwise real projection. -/
theorem realPartH_periodicTrace
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    realPartH (periodicTrace f hf hp) = periodicTrace f hf hp := by
  apply Lp.ext
  filter_upwards
    [(Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL
      2 AddCircle.haarAddCircle (periodicTrace f hf hp),
     (periodicTraceMap f hf hp).coeFn_toLp
      (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle]
    with θ hout htr
  rw [hout, htr]
  change (( (f (AddCircle.equivIoc (2 * Real.pi) 0 θ) : ℂ).re : ℝ) : ℂ) =
    (f (AddCircle.equivIoc (2 * Real.pi) 0 θ) : ℂ)
  simp only [Complex.ofReal_re]

/-- Every genuine original periodic real trace belongs to the
canonical closed real Haar-L² subspace. -/
theorem periodicTrace_mem_realBoundarySubspace
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    periodicTrace f hf hp ∈ realBoundarySubspace :=
  (mem_realBoundarySubspace_iff _).mpr
    (realPartH_periodicTrace f hf hp)

end ArithCoh.Archimedean.WentworthCircle
end
