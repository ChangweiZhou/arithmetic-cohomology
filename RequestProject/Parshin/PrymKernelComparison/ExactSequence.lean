import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Length
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymKernelComparison

section Modules
variable {R P W F : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
  [AddCommGroup F] [Module R F]

def packetMap (B : P →ₗ[R] F) (C : W →ₗ[R] F) : P × W →ₗ[R] F := B.coprod C

def kernelProjection (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    LinearMap.ker (packetMap B C) →ₗ[R] W :=
  (LinearMap.snd R P W).comp (LinearMap.ker (packetMap B C)).subtype

def complementToQuotient (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    W →ₗ[R] F ⧸ LinearMap.range B := (LinearMap.range B).mkQ.comp C

theorem detector_image_le_packet (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    LinearMap.range B ≤ LinearMap.range (packetMap B C) := by
  rintro y ⟨a,rfl⟩
  exact ⟨(a,0),by simp [packetMap]⟩

def quotientTransition (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    (F ⧸ LinearMap.range B) →ₗ[R] F ⧸ LinearMap.range (packetMap B C) :=
  Submodule.factor (detector_image_le_packet B C)

theorem kernelProjection_injective (B : P →ₗ[R] F) (C : W →ₗ[R] F)
    (hB : Function.Injective B) : Function.Injective (kernelProjection B C) := by
  intro z z' hz
  change z.val.2 = z'.val.2 at hz
  have h : B z.val.1 + C z.val.2 = 0 := z.property
  have h' : B z'.val.1 + C z'.val.2 = 0 := z'.property
  apply Subtype.ext
  apply Prod.ext
  · apply hB
    apply add_right_cancel (b := C z'.val.2)
    rw [←hz]
    exact h.trans (by simpa only [hz] using h'.symm)
  · exact hz

theorem kernelProjection_range_iff (B : P →ₗ[R] F) (C : W →ₗ[R] F) (w : W) :
    w ∈ LinearMap.range (kernelProjection B C) ↔ C w ∈ LinearMap.range B := by
  constructor
  · rintro ⟨z,hz⟩
    change z.val.2 = w at hz
    have h0 : B z.val.1 + C z.val.2 = 0 := z.property
    have h : B z.val.1 + C w = 0 := by simpa only [hz] using h0
    refine ⟨-z.val.1,?_⟩
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr h
  · rintro ⟨a,ha⟩
    refine ⟨⟨(-a,w),?_⟩,rfl⟩
    change B (-a) + C w = 0
    rw [map_neg,ha,neg_add_cancel]

theorem projection_complement_exact (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    Function.Exact (kernelProjection B C) (complementToQuotient B C) := by
  apply LinearMap.exact_iff.mpr
  ext w
  change ((Submodule.Quotient.mk (C w) : F ⧸ LinearMap.range B) = 0) ↔
    w ∈ LinearMap.range (kernelProjection B C)
  rw [Submodule.Quotient.mk_eq_zero,kernelProjection_range_iff]

theorem complement_range (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    LinearMap.range (complementToQuotient B C) =
      (LinearMap.range (packetMap B C)).map (LinearMap.range B).mkQ := by
  apply le_antisymm
  · rintro y ⟨w,rfl⟩
    exact ⟨C w,⟨(0,w),by simp [packetMap]⟩,rfl⟩
  · rintro y ⟨z,⟨⟨a,w⟩,rfl⟩,rfl⟩
    refine ⟨w,?_⟩
    have hb : (LinearMap.range B).mkQ (B a) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
    simp [complementToQuotient,packetMap,map_add,hb]

theorem complement_transition_exact (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    Function.Exact (complementToQuotient B C) (quotientTransition B C) := by
  apply LinearMap.exact_iff.mpr
  rw [complement_range]
  ext y
  refine Quotient.inductionOn' y ?_
  intro z
  change ((Submodule.Quotient.mk z : F ⧸ LinearMap.range (packetMap B C)) = 0) ↔
    Submodule.Quotient.mk z ∈ (LinearMap.range (packetMap B C)).map (LinearMap.range B).mkQ
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hz
    exact ⟨z,hz,rfl⟩
  · rintro ⟨a,ha,he⟩
    have hz : z-a ∈ LinearMap.range B := (Submodule.Quotient.eq _).mp he.symm
    have hsum := (LinearMap.range (packetMap B C)).add_mem
      ((detector_image_le_packet B C) hz) ha
    simpa using hsum

theorem quotientTransition_surjective (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    Function.Surjective (quotientTransition B C) := Submodule.factor_surjective (detector_image_le_packet B C)

/-- The cokernel of the actual kernel projection is the actual image in F/I,
which is the canonical embedded realization of J/I. -/
def projectionCokernelEquiv (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    (W ⧸ LinearMap.range (kernelProjection B C)) ≃ₗ[R]
      (LinearMap.range (packetMap B C)).map (LinearMap.range B).mkQ :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (projection_complement_exact B C)).symm).trans
    ((complementToQuotient B C).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (complement_range B C)))

/-- Index savings are proved by module length additivity for the exact
sequence, not inserted as an input. Lengths are extended naturals here. -/
theorem detector_length_eq_packet_add_projection (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    Module.length R (F ⧸ LinearMap.range B) =
      Module.length R (F ⧸ LinearMap.range (packetMap B C)) +
        Module.length R (W ⧸ LinearMap.range (kernelProjection B C)) := by
  have h := Module.length_eq_add_of_exact
    (LinearMap.ker (quotientTransition B C)).subtype (quotientTransition B C)
    (Submodule.subtype_injective _) (quotientTransition_surjective B C)
    (LinearMap.exact_subtype_ker_map _)
  rw [LinearMap.exact_iff.mp (complement_transition_exact B C)] at h
  have he := (Submodule.quotEquivOfEq _ _
    (LinearMap.exact_iff.mp (projection_complement_exact B C)).symm).trans
      (complementToQuotient B C).quotKerEquivRange
  rw [←he.length_eq] at h
  exact h.trans (add_comm _ _)

theorem packet_length_le_detector (B : P →ₗ[R] F) (C : W →ₗ[R] F) :
    Module.length R (F ⧸ LinearMap.range (packetMap B C)) ≤
      Module.length R (F ⧸ LinearMap.range B) := by
  rw [detector_length_eq_packet_add_projection B C]
  exact le_self_add

/-- Over a ring where the detector is an actual linear equivalence, the
packet kernel is the graph of minus the inverse detector times C. -/
def kernelGraphEquiv (B : P ≃ₗ[R] F) (C : W →ₗ[R] F) :
    W ≃ₗ[R] LinearMap.ker (packetMap B.toLinearMap C) where
  toFun w := ⟨(-B.symm (C w),w),by simp [packetMap]⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · have hz : B z.val.1 + C z.val.2 = 0 := z.property
      apply B.injective
      simpa [map_neg] using (eq_neg_of_add_eq_zero_left hz).symm
    · rfl
  map_add' a b := by
    apply Subtype.ext
    change (-B.symm (C (a+b)),a+b) = (-B.symm (C a),a)+(-B.symm (C b),b)
    apply Prod.ext
    · simp only [map_add,Prod.fst_add,neg_add]
    · rfl
  map_smul' a w := by apply Subtype.ext; simp

theorem kernelProjection_graph_inverse (B : P ≃ₗ[R] F) (C : W →ₗ[R] F) (w : W) :
    kernelProjection B.toLinearMap C (kernelGraphEquiv B C w) = w := rfl

end Modules
end ArithCoh.Parshin.PrymKernelComparison
