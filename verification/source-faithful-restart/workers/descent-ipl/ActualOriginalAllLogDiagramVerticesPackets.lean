import ActualOriginalAllLogDiagramVerticesFields
import ActualSourceInd2Family
import Mathlib.RingTheory.PiTensorProduct

/-!
# ALL original source capsules and the embedded WHOLE field

III3.11(i)(a),(c): stages j=0,...,ell', all actual place tuples and the
original valuation-section lifts. Whole-field placement depends on the
actual selected tensor factor; it is not a region or a value-group label.
These are concrete holomorphic coordinate endpoints for the accepted source
Kummer reconstruction, not a proof of that reconstruction or all-log identity.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesPackets
open scoped TensorProduct
open NumberField Iut.LocalConstruct
open ActualOriginalAllLogDiagramVerticesFields ActualSourceDeterminantWeights
open ActualInitialThetaWeightedArch
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

abbrev Stage := Fin (((D.ℓ-1)/2)+1)
abbrev Labels (j : Stage D) := Fin (j.val+1)
def selected (j : Stage D) : Labels D j := Fin.last j.val
abbrev FiniteTuple (j : Stage D) (p : Nat.Primes) := Labels D j → BaseFiber (F := WholeField D) p

def places (j : Stage D) (p : Nat.Primes) (t : FiniteTuple D j p) : Labels D j → Place D.Kt :=
  fun a => .finite (D.V.sectFin (t a).val)

instance placesOver (j : Stage D) (p : Nat.Primes) (t : FiniteTuple D j p) (a : Labels D j) :
    Fact (IsOver D.Kt p (places D j p t a)) :=
  ⟨(isOver_finite_iff p _).mpr ((Iut.residueChar_eq_of_liesOver
    (D.V.sectFin_liesOver (t a).val)).trans (t a).property)⟩

abbrev FinitePacket (j : Stage D) (p : Nat.Primes) :=
  ∀ t : FiniteTuple D j p, Tensor D.Kt (.finite p) (places D j p t)

/-- The WHOLE original field acts through the prescribed selected factor, in EVERY summand. -/
def finiteEmbedding (j : Stage D) (p : Nat.Primes) : WholeField D →+* FinitePacket D j p where
  toFun x t := incl p (places D j p t) (selected D j) (D.V.sectFin (t (selected D j)).val) rfl
    (finiteValue D (t (selected D j)).val x)
  map_one' := by funext t; simp
  map_mul' x y := by funext t; simp
  map_zero' := by funext t; simp
  map_add' x y := by funext t; simp

abbrev ArchTuple (j : Stage D) := Labels D j → InfinitePlace (WholeField D)
local instance realAlgebraAt (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v
abbrev ArchFactor (j : Stage D) (t : ArchTuple D j) (a : Labels D j) :=
  (D.V.sectInf (t a)).Completion
abbrev ArchPacket (j : Stage D) (t : ArchTuple D j) := ⨂[ℝ] a, ArchFactor D j t a

def archEmbeddingAt (j : Stage D) (t : ArchTuple D j) : WholeField D →+* ArchPacket D j t :=
  (PiTensorProduct.singleAlgHom (R := ℝ) (A := ArchFactor D j t) (selected D j)).toRingHom.comp
    (archValue D (t (selected D j)))

/-- A true arithmetic tensor character, assembled from all actual completion charts. -/
def archCharacter (j : Stage D) (t : ArchTuple D j) : ArchPacket D j t →ₐ[ℝ] ℂ :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℝ (Labels D j) ℂ).compLinearMap
      (fun a => (chartReal D (D.V.sectInf (t a))).toLinearMap))
    (by simp)
    (by intro x y; simp [Finset.prod_mul_distrib])

@[simp] theorem archCharacter_single (j : Stage D) (t : ArchTuple D j)
    (a : Labels D j) (x : ArchFactor D j t a) :
    archCharacter D j t (PiTensorProduct.singleAlgHom (R := ℝ) (A := ArchFactor D j t) a x) =
      chartReal D (D.V.sectInf (t a)) x := by
  simp [archCharacter,PiTensorProduct.singleAlgHom]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.mulSingle_eq_of_ne hb]
  · simp

/-- Whole-field placement in the actual infinite tensor is genuinely injective. -/
theorem archEmbeddingAt_injective (j : Stage D) (t : ArchTuple D j) :
    Function.Injective (archEmbeddingAt D j t) := by
  intro x y h
  apply (archValue D (t (selected D j))).injective
  apply (chartReal D (D.V.sectInf (t (selected D j)))).injective
  have hc := congrArg (archCharacter D j t) h
  change archCharacter D j t (PiTensorProduct.singleAlgHom (selected D j)
      (archValue D (t (selected D j)) x)) =
    archCharacter D j t (PiTensorProduct.singleAlgHom (selected D j)
      (archValue D (t (selected D j)) y)) at hc
  simpa only [archCharacter_single] using hc

/-- Source global packet contains ALL primes, ALL arch tuples and the WHOLE field. -/
abbrev GlobalPacket (j : Stage D) :=
  (∀ p : Nat.Primes, FinitePacket D j p) × (∀ t : ArchTuple D j, ArchPacket D j t)

def wholeEmbedding (j : Stage D) : WholeField D →+* GlobalPacket D j where
  toFun x := (fun p => finiteEmbedding D j p x,fun t => archEmbeddingAt D j t x)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem wholeEmbedding_injective (j : Stage D) : Function.Injective (wholeEmbedding D j) := by
  intro x y h
  let w : InfinitePlace (WholeField D) := Classical.choice inferInstance
  let t : ArchTuple D j := fun _ => w
  exact archEmbeddingAt_injective D j t (congrArg (fun z : GlobalPacket D j => z.2 t) h)
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesPackets
