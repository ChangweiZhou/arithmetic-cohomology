import LocalAllLogNormedInterpretation
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The chosen field interpretation restricts to the actual ground fields

The SAME native Galois equivariance of a chosen predecessor field-output
forces it to carry the actual successor ground field exactly onto the actual
predecessor logarithmic ground field. Neither an independent ground-field map
nor preservation of the ground field is assumed. The proof uses the Galois
fixed-field theorem in the original PadicAlgCl, not a replacement field.
This does not supply the original full strip, Psi systems, Lambda, all-integer
source diagram, or the decisive q comparison.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalAllLogGroundField
open NumberField Iut.LocalConstruct
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages
open LocalAllLogNormedInterpretation

/-- The actual selected field is exactly the fixed field of its full native GK. -/
theorem mem_ground_iff_fixed (p : Nat.Primes)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : PadicAlgCl p) :
    x ∈ K ↔ ∀ sigma : GK p K, sigma x = x := by
  constructor
  · intro hx sigma
    exact sigma.commutes ⟨x,hx⟩
  · intro hx
    have hr := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) (K := PadicAlgCl p) x).mpr hx
    obtain ⟨y,hy⟩ := hr
    exact hy ▸ y.property

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)
  (p : Nat.Primes) (a : Labels S.initial j)
  (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)

local notation "Ksrc" => SuccessorGround h27 S p w
local notation "Kpre" => PredecessorGround h27 S j C p a w
local notation "e" => I.finiteInterpretation p a w
local notation "phi" => I.finiteGalois p a w

/-- No ground-field preservation field is added to FieldInterpretation. -/
theorem interpretation_mem_ground (x : PadicAlgCl p) (hx : x ∈ Ksrc) :
    e x ∈ localLogField p ((C.predecessor a).nativeLog p) Kpre := by
  change logFieldEquiv ((C.predecessor a).nativeLog p) (e x) ∈ Kpre
  apply (mem_ground_iff_fixed p Kpre _).mpr
  intro tau
  obtain ⟨sigma,hsigma⟩ := (phi).surjective tau
  have hfix : sigma x = x := sigma.commutes ⟨x,hx⟩
  have h := I.finite_equivariant p a w sigma x
  rw [hfix,hsigma] at h
  change e x = (logFieldEquiv ((C.predecessor a).nativeLog p)).symm (tau (logFieldEquiv ((C.predecessor a).nativeLog p) (e x))) at h
  have he := congrArg (logFieldEquiv ((C.predecessor a).nativeLog p)) h
  rw [(logFieldEquiv ((C.predecessor a).nativeLog p)).apply_symm_apply] at he
  exact he.symm

/-- Reflection is forced as well, because the actual Galois map is an equivalence. -/
theorem interpretation_mem_ground_iff (x : PadicAlgCl p) :
    e x ∈ localLogField p ((C.predecessor a).nativeLog p) Kpre ↔ x ∈ Ksrc := by
  constructor
  · intro hx
    change logFieldEquiv ((C.predecessor a).nativeLog p) (e x) ∈ Kpre at hx
    apply (mem_ground_iff_fixed p Ksrc x).mpr
    intro sigma
    apply (e).injective
    rw [I.finite_equivariant p a w sigma x]
    apply (logFieldEquiv ((C.predecessor a).nativeLog p)).injective
    change logFieldEquiv ((C.predecessor a).nativeLog p) ((logFieldEquiv ((C.predecessor a).nativeLog p)).symm
      (phi sigma (logFieldEquiv ((C.predecessor a).nativeLog p) (e x)))) = logFieldEquiv ((C.predecessor a).nativeLog p) (e x)
    rw [(logFieldEquiv ((C.predecessor a).nativeLog p)).apply_symm_apply]
    exact (phi sigma).commutes ⟨logFieldEquiv ((C.predecessor a).nativeLog p) (e x),hx⟩
  · exact interpretation_mem_ground h27 S j C I p a w x

/-- The actual finite-ground-field equivalence, restricted from the same
ambient field interpretation, with its original Qp scalars. -/
def groundLogEquiv : Ksrc ≃ₐ[ℚ_[p]] localLogField p ((C.predecessor a).nativeLog p) Kpre where
  toFun x := ⟨e x,interpretation_mem_ground h27 S j C I p a w x x.property⟩
  invFun y := ⟨(e).symm y,by
    apply (interpretation_mem_ground_iff h27 S j C I p a w ((e).symm y)).mp
    simpa only [(e).apply_symm_apply] using y.property⟩
  left_inv x := Subtype.ext ((e).symm_apply_apply x)
  right_inv y := Subtype.ext ((e).apply_symm_apply y)
  map_mul' x y := Subtype.ext ((e).map_mul x y)
  map_add' x y := Subtype.ext ((e).map_add x y)
  commutes' q := by
    apply Subtype.ext
    exact (e).commutes q

@[simp] theorem groundLogEquiv_value (x : Ksrc) :
    ((groundLogEquiv h27 S j C I p a w x : localLogField p ((C.predecessor a).nativeLog p) Kpre) : LogField ((C.predecessor a).nativeLog p)) =
      e (x : PadicAlgCl p) := rfl

/-- The derived ground-field restriction retains the true spectral norm. -/
theorem groundLogEquiv_norm (x : Ksrc) :
    ‖groundLogEquiv h27 S j C I p a w x‖ = ‖x‖ :=
  interpretation_norm p ((C.predecessor a).nativeLog p) e x

/-- Thus the derived restriction is an actual topological field equivalence,
not merely a cardinality or abstract group correspondence. -/
theorem groundLogEquiv_isometry :
    Isometry (groundLogEquiv h27 S j C I p a w) :=
  AddMonoidHomClass.isometry_of_norm _ (groundLogEquiv_norm h27 S j C I p a w)

end Iut.SourceFaithful.LocalAllLogGroundField
