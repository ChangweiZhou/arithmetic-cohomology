import RequestProject.Mumford.UniversalWeierstrass.Scaling
import RequestProject.Mumford.UniversalWeierstrass.Translation
import RequestProject.Mumford.UniversalWeierstrass.Shear

/-!
# Invariance of the Mumford section under the whole change-of-variables group

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

Every admissible change of variables `C = (u, r, s, t)` factors as
`C = shear(s u⁻¹, t u⁻³) * shift(r u⁻²) * scale(u)` (`change_decomp`). Since Mathlib's action
satisfies `(C * C') • W = C • (C' • W)`, `C • W` is obtained by scaling, then translating, then
shearing. `changeTransport C W` is the composite of the three induced maps on `λ(𝒪)^{⊗12}`:
* `Scaling.lean`: one cover-preserving map of Čech complexes;
* `Translation.lean`: one cover-preserving map of Čech complexes;
* `Shear.lean`: the cover-changing comparison through the refinement.

`mumfordSection_change` proves that the Mumford section is invariant under it.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k]

/-- The factorisation of an arbitrary change of variables. -/
theorem change_decomp (C : WeierstrassCurve.VariableChange k) :
    shearChange (C.s * ((C.u⁻¹ : kˣ) : k)) (C.t * ((C.u⁻¹ : kˣ) : k) ^ 3) *
        shiftChange (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) * scaleChange C.u = C := by
  have h1 : ((C.u⁻¹ : kˣ) : k) * (C.u : k) = 1 := C.u.inv_mul
  obtain ⟨u, r, s, t⟩ := C
  simp only [shearChange, shiftChange, scaleChange, WeierstrassCurve.VariableChange.mul_def,
    Units.val_mul, Units.val_one, one_mul, mul_one, one_pow, zero_mul, mul_zero, add_zero,
    zero_add] at h1 ⊢
  congr 1
  · linear_combination r * (pow_mul_pow_eq_one 2 h1)
  · linear_combination s * h1
  · linear_combination t * (pow_mul_pow_eq_one 3 h1)

theorem change_smul_decomp (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    shearCurve (C.s * ((C.u⁻¹ : kˣ) : k)) (C.t * ((C.u⁻¹ : kˣ) : k) ^ 3)
        (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W)) = C • W := by
  rw [shearCurve, shiftCurve, scaleCurve, ← mul_smul, ← mul_smul, change_decomp]

/-- Transport of `λ^{⊗12}` along an equality of Weierstrass curves. -/
def lambdaPow12Cast {W₁ W₂ : WeierstrassCurve k} (h : W₁ = W₂) :
    lambdaPow12 W₁ →ₗ[k] lambdaPow12 W₂ := by
  subst h; exact LinearMap.id

lemma lambdaPow12Cast_mumfordSection {W₁ W₂ : WeierstrassCurve k} (h : W₁ = W₂) :
    lambdaPow12Cast h (mumfordSection W₁) = mumfordSection W₂ := by
  subst h; rfl

/-- Step 1 of `C`: scaling by `u` (opaque wrapper, to keep definitional unfolding cheap). -/
def stepScale (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    lambdaPow12 W →ₗ[k] lambdaPow12 (scaleCurve C.u W) :=
  lambdaPow12Scale W C.u

lemma stepScale_mumfordSection (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    stepScale C W (mumfordSection W) = mumfordSection (scaleCurve C.u W) :=
  mumfordSection_scale W C.u

/-- Step 2 of `C`: translation by `r u⁻²`. -/
def stepShift (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    lambdaPow12 (scaleCurve C.u W) →ₗ[k]
      lambdaPow12 (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W)) :=
  lambdaPow12Shift (scaleCurve C.u W) (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2)

lemma stepShift_mumfordSection (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    stepShift C W (mumfordSection (scaleCurve C.u W)) =
      mumfordSection (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W)) :=
  mumfordSection_shift _ _

/-- Step 3 of `C`: the shear by `(s u⁻¹, t u⁻³)` (cover-changing). -/
def stepShear (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    lambdaPow12 (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W)) →ₗ[k]
      lambdaPow12 (shearCurve (C.s * ((C.u⁻¹ : kˣ) : k)) (C.t * ((C.u⁻¹ : kˣ) : k) ^ 3)
        (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W))) :=
  lambdaPow12Shear _ _ _

lemma stepShear_mumfordSection (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    stepShear C W (mumfordSection (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W))) =
      mumfordSection (shearCurve (C.s * ((C.u⁻¹ : kˣ) : k)) (C.t * ((C.u⁻¹ : kˣ) : k) ^ 3)
        (shiftCurve (C.r * ((C.u⁻¹ : kˣ) : k) ^ 2) (scaleCurve C.u W))) :=
  mumfordSection_shear _ _ _

/-- The map on `λ(𝒪)^{⊗12}` induced by an arbitrary change of variables `C`. -/
def changeTransport (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    lambdaPow12 W →ₗ[k] lambdaPow12 (C • W) :=
  lambdaPow12Cast (change_smul_decomp C W) ∘ₗ stepShear C W ∘ₗ stepShift C W ∘ₗ stepScale C W

/-- **Invariance under the whole change-of-variables group.** -/
theorem mumfordSection_change (C : WeierstrassCurve.VariableChange k) (W : WeierstrassCurve k) :
    changeTransport C W (mumfordSection W) = mumfordSection (C • W) := by
  rw [changeTransport, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    stepScale_mumfordSection, stepShift_mumfordSection, stepShear_mumfordSection,
    lambdaPow12Cast_mumfordSection]

end ArithCoh.UniversalWeierstrass
