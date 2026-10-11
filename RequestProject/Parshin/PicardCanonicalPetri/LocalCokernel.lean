import RequestProject.Parshin.PicardCanonicalPetri.Cancellation
import RequestProject.Parshin.PicardXLH.Length
import Mathlib.RingTheory.OrderOfVanishing
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCanonicalPetri
open ArithCoh.Parshin.PicardFittingBridge
variable {R A K : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]

/-- A map between actual trivialized lines, not a presentation ideal. -/
def localLineMap (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R) (a : R) : A →ₗ[R] K :=
  (sectionEmbedding f a).comp e.toLinearMap

lemma localLineMap_range (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R) (a : R) :
    LinearMap.range (localLineMap e f a) = LinearMap.range (sectionEmbedding f a) := by
  exact LinearMap.range_comp_of_range_eq_top _ e.range

/-- The coefficient equation identifies a genuinely supplied line map. -/
lemma identify_localLineMap (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (a : R) (h : ∀ x, f (j x) = a * e x) :
    j = localLineMap e f a := by
  ext x
  apply f.injective
  simpa [localLineMap, sectionEmbedding] using h x

def localCokernelEquiv (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R) (a : R) :
    (K ⧸ LinearMap.range (localLineMap e f a)) ≃ₗ[R] (R ⧸ Ideal.span {a}) :=
  (Submodule.quotEquivOfEq _ _ (localLineMap_range e f a)).trans
    (sectionCokernelEquiv f a)

/-- A proved local coefficient gives the actual line-map quotient R/(s^2). -/
def petriLineCokernelEquiv (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) :
    (K ⧸ LinearMap.range j) ≃ₗ[R] (R ⧸ Ideal.span {s^2}) :=
  (Submodule.quotEquivOfEq _ _
    (congrArg LinearMap.range (identify_localLineMap e f j _ h))).trans
    ((localCokernelEquiv e f ((u : R)*s^2)).trans
      (Ideal.quotientEquivAlgOfEq R
        (Ideal.span_singleton_mul_left_unit u.isUnit (s^2))).toLinearEquiv)

/-- Length is deduced from the actual quotient, including infinite length.
The identification of Ring.ord with the DVR valuation is `LooseEnds.ord_eq_addVal`. -/
theorem petriLine_length (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R) (hs : s ∈ nonZeroDivisors R)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) :
    Module.length R (K ⧸ LinearMap.range j) = 2 * Ring.ord R s := by
  rw [(petriLineCokernelEquiv e f j u s h).length_eq]
  change Ring.ord R (s^2) = _
  rw [pow_two, Ring.ord_mul R hs, two_mul]

/-- The local line quotient has the same length as the computed Petri cokernel. -/
theorem petriLine_length_eq_petri (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R) (hs : s ∈ nonZeroDivisors R)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) :
    Module.length R (K ⧸ LinearMap.range j) =
      Module.length R (ArithCoh.Parshin.PicardXLH.PetriCoordinates R ⧸
        LinearMap.range (ArithCoh.Parshin.PicardXLH.petriMul s)) := by
  rw [petriLine_length e f j u s hs h,
    ArithCoh.Parshin.PicardXLH.petri_cokernel_length]
  rfl
end ArithCoh.Parshin.PicardCanonicalPetri
