module

public import RequestProject.Mumford.OriginalS6CanonicalDualFraction
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring

/-!
# Original S6 fractional determinant ideals: actual tensor-dual K-evaluation

Let I,J be the ACTUAL original rank-one localized determinant IDEALS
as submodules of the SAME number field K. A nonzero generator d of J
defines the fraction of a genuine R-linear functional f:J->R by
    j_d(f) = algebraMap R K (f d) / (d:K).
The preceding original source proved scalar-rescaling invariance.

This file constructs an honest R-LINEAR evaluation on the WHOLE
original source or target tensor-dual module:
    ev_(I,J;d)(x tensor f) = (x:K) * j_d(f).
The two maps are built from the original submodule and its literal
R-dual, not an auxiliary Picard representative or assumed norm map.

The essential refinement is independence of d whenever d generates
the SAME literal J and the alternative nonzero e lies in J. The proof
extracts the actual R-coefficient e=r*d from J=R*d, uses the genuine
R-linear f, and cancels algebraMap(r) in K. This is exactly what is
needed for two genuinely different original omega atlases: their
nonzero deltaP and deltaB both generate the UNCHANGED localized
original Q1 and B determinant ideals.

This DOES NOT yet assert that the original normalized geometric norm
sends ev_source to rho_v * ev_target; that is the next named map-level
square. No global Mumford/Deligne/DRR endpoint is asserted.

SOURCE CANDIDATE ONLY. Focused Lean and axioms audit not executed.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K]

/-- The original dual fraction is additive on the ACTUAL dual
module of the literal fractional ideal. -/
theorem originalDualFraction_add
    (J : Submodule R K) (d : J)
    (f g : Module.Dual R J) :
    originalDualFraction J d (f + g) =
      originalDualFraction J d f + originalDualFraction J d g := by
  simp only [originalDualFraction, LinearMap.add_apply, map_add, add_div]

/-- The actual original dual fraction is R-linear, with R acting
on the SAME K through the original algebra structure. -/
theorem originalDualFraction_smul
    (J : Submodule R K) (d : J)
    (r : R) (f : Module.Dual R J) :
    originalDualFraction J d (r • f) =
      r • originalDualFraction J d f := by
  change (algebraMap R K ((r • f) d)) / (d : K) =
    r • (algebraMap R K (f d) / (d : K))
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
  ring

/-- An actual dual-coordinate R-linear map on the literal ideal J. -/
noncomputable def originalDualFractionLinear
    (J : Submodule R K) (d : J) :
    Module.Dual R J →ₗ[R] K where
  toFun := originalDualFraction J d
  map_add' := originalDualFraction_add J d
  map_smul' := originalDualFraction_smul J d

/-- If the alternative reference element e belongs to R*d and is
nonzero in K, the fraction f(e)/e equals f(d)/d. Crucially, this
does not require an arbitrary comparison scalar or a second line. -/
theorem originalDualFraction_eq_of_mem_span
    (J : Submodule R K) (d e : J) (f : Module.Dual R J)
    (hd : (d : K) ≠ 0) (he : (e : K) ≠ 0)
    (hmem : (e : K) ∈ Submodule.span R {(d : K)}) :
    originalDualFraction J e f = originalDualFraction J d f := by
  obtain ⟨r, hcoeff⟩ := (Submodule.mem_span_singleton).mp hmem
  have hde : (r • d : J) = e := by
    apply Subtype.ext
    simpa only [Submodule.coe_smul] using hcoeff
  have hr_nonzero : algebraMap R K r ≠ 0 := by
    intro hz
    apply he
    calc
      (e : K) = r • (d : K) := hcoeff.symm
      _ = algebraMap R K r * (d : K) := Algebra.smul_def r (d : K)
      _ = 0 := by rw [hz, zero_mul]
  rw [← hde]
  exact originalDualFraction_rescale J d f r hr_nonzero hd

/-- Any two nonzero elements of the SAME literal principal ideal
give the SAME original dual fraction; a single proven generator
suffices, with no unit-class quotient. -/
theorem originalDualFraction_eq_of_generator
    (J : Submodule R K) (d e : J) (f : Module.Dual R J)
    (hd : (d : K) ≠ 0) (he : (e : K) ≠ 0)
    (hgen : Submodule.span R {(d : K)} = J) :
    originalDualFraction J e f = originalDualFraction J d f := by
  have hmem : (e : K) ∈ Submodule.span R {(d : K)} := by
    rw [hgen]
    exact e.property
  exact originalDualFraction_eq_of_mem_span J d e f hd he hmem

/-- REAL R-linear map from the original Q2/Q1 or P/B tensor-dual
line to K. No assumed pairing isomorphism, no chosen norm map. -/
noncomputable def originalTensorDualFraction
    (I J : Submodule R K) (d : J) :
    (I ⊗[R] Module.Dual R J) →ₗ[R] K :=
  TensorProduct.lift {
    toFun := fun x => {
      toFun := fun f => (x : K) * originalDualFraction J d f
      map_add' := by
        intro f g
        change (x : K) * originalDualFraction J d (f + g) =
          (x : K) * originalDualFraction J d f +
            (x : K) * originalDualFraction J d g
        rw [originalDualFraction_add, mul_add]
      map_smul' := by
        intro r f
        change (x : K) * originalDualFraction J d (r • f) =
          r • ((x : K) * originalDualFraction J d f)
        rw [originalDualFraction_smul, Algebra.smul_def, Algebra.smul_def]
        ring
    }
    map_add' := by
      intro x y
      ext f
      change (((x + y : I) : K) * originalDualFraction J d f) =
        (x : K) * originalDualFraction J d f +
          (y : K) * originalDualFraction J d f
      rw [Submodule.coe_add, add_mul]
    map_smul' := by
      intro r x
      ext f
      change (((r • x : I) : K) * originalDualFraction J d f) =
        r • ((x : K) * originalDualFraction J d f)
      rw [Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
      ring
  }

/-- Exact evaluation of a genuine pure tensor of ORIGINAL modules. -/
@[simp] theorem originalTensorDualFraction_tmul
    (I J : Submodule R K) (d : J)
    (x : I) (f : Module.Dual R J) :
    originalTensorDualFraction I J d (x ⊗ₜ[R] f) =
      (x : K) * originalDualFraction J d f := by
  simp only [originalTensorDualFraction, TensorProduct.lift.tmul]
  rfl

/-- On a genuine dual generator f with f(d)=1, the tensor
evaluation is exactly the quotient of the ORIGINAL K-values x/d. -/
theorem originalTensorDualFraction_normalized_tmul
    (I J : Submodule R K) (d : J)
    (x : I) (f : Module.Dual R J)
    (hf : f d = 1) :
    originalTensorDualFraction I J d (x ⊗ₜ[R] f) =
      (x : K) / (d : K) := by
  simp only [originalTensorDualFraction_tmul, originalDualFraction, hf, map_one]
  ring

/-- Principal-generator independence holds as an equality of WHOLE
R-linear tensor-evaluation maps, not just a pure-tensor identity.
This is the full original-local-ideal transport needed before any
claim that the geometric norm maps are literally atlas-independent. -/
theorem originalTensorDualFraction_eq_of_generator
    (I J : Submodule R K) (d e : J)
    (hd : (d : K) ≠ 0) (he : (e : K) ≠ 0)
    (hgen : Submodule.span R {(d : K)} = J) :
    originalTensorDualFraction I J d =
      originalTensorDualFraction I J e := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul x f =>
      have h := originalDualFraction_eq_of_generator J d e f hd he hgen
      simpa only [originalTensorDualFraction_tmul] using
        congrArg (fun q : K => (x : K) * q) h.symm

end ArithCoh.Mumford.OriginalS6Divisor
