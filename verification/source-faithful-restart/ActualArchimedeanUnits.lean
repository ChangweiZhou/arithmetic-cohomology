import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The native archimedean unit system of IUT II Definition 4.9(v)

The stages are the actual complex unit circle modulo its finite N-torsion,
with N = (n+1)!. These N form a multiplicatively cofinal sequence. The maps
between stages are continuous surjections, and the native projections from
the circle are compatible. The whole system, rather than a single quotient
by all torsion with a putative substitute topology, is retained.

Inversion is kept as the simultaneous ambiguity of the entire projection
family, as required on p.157. This constructs the native unit-group portion,
not the Aut-holomorphic orbispace or the full split Frobenioid.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualArchimedeanUnits

/-- Actual N-torsion of the complex unit circle. -/
def torsionN (N : ℕ) : Subgroup Circle := (powMonoidHom N : Circle →* Circle).ker

@[simp] theorem mem_torsionN (N : ℕ) (z : Circle) :
    z ∈ torsionN N ↔ z ^ N = 1 := Iff.rfl

/-- A fixed countable multiplicatively cofinal sequence of positive integers. -/
def level (n : ℕ) : ℕ := (n + 1).factorial

theorem level_pos (n : ℕ) : 0 < level n := Nat.factorial_pos _

theorem level_dvd {n m : ℕ} (h : n ≤ m) : level n ∣ level m :=
  Nat.factorial_dvd_factorial (Nat.succ_le_succ h)

/-- Every positive integer divides some chosen level. -/
theorem levels_cofinal (N : ℕ) (hN : 0 < N) : ∃ n : ℕ, N ∣ level n :=
  ⟨N, Nat.dvd_factorial hN (Nat.le_succ N)⟩

theorem torsionN_mono {N M : ℕ} (h : N ∣ M) : torsionN N ≤ torsionN M := by
  intro z hz
  obtain ⟨k, rfl⟩ := h
  change z ^ (N * k) = 1
  rw [pow_mul, (mem_torsionN N z).mp hz, one_pow]

theorem torsionN_closed (N : ℕ) : IsClosed (torsionN N : Set Circle) :=
  isClosed_singleton.preimage (continuous_pow N)

/-- Each native stage has the quotient topology by the indicated N-torsion. -/
abbrev Stage (n : ℕ) := Circle ⧸ torsionN (level n)

instance stage_compact (n : ℕ) : CompactSpace (Stage n) := inferInstance

instance stage_hausdorff (n : ℕ) : T2Space (Stage n) := by
  letI : IsClosed (torsionN (level n) : Set Circle) := torsionN_closed _
  infer_instance

/-- The native compatible surjections of Definition 4.9(v). -/
def projection (n : ℕ) : Circle →* Stage n := QuotientGroup.mk' _

theorem projection_continuous (n : ℕ) : Continuous (projection n) :=
  QuotientGroup.continuous_mk

theorem projection_surjective (n : ℕ) : Function.Surjective (projection n) :=
  QuotientGroup.mk_surjective

/-- The native projection kills exactly N-torsion at level N. -/
theorem projection_kernel (n : ℕ) : (projection n).ker = torsionN (level n) :=
  QuotientGroup.ker_mk' _

/-- Quotienting by additional torsion gives the actual transition surjection. -/
def transition {n m : ℕ} (h : n ≤ m) : Stage n →* Stage m :=
  QuotientGroup.map _ _ (MonoidHom.id Circle) (torsionN_mono (level_dvd h))

@[simp] theorem transition_projection {n m : ℕ} (h : n ≤ m) (z : Circle) :
    transition h (projection n z) = projection m z := rfl

theorem transition_continuous {n m : ℕ} (h : n ≤ m) : Continuous (transition h) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact projection_continuous m

theorem transition_surjective {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (transition h) := by
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective m x
  exact ⟨projection n z, rfl⟩

@[simp] theorem transition_refl (n : ℕ) (x : Stage n) :
    transition (show n ≤ n from le_rfl) x = x := by
  obtain ⟨z, rfl⟩ := projection_surjective n x
  rfl

@[simp] theorem transition_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (x : Stage n) :
    transition hmk (transition hnm x) = transition (hnm.trans hmk) x := by
  obtain ⟨z, rfl⟩ := projection_surjective n x
  rfl

/-- The source's inversion ambiguity on the actual native unit circle. -/
def inversion : Circle ≃ₜ* Circle where
  toMulEquiv := MulEquiv.inv Circle
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

@[simp] theorem inversion_apply (z : Circle) : inversion z = z⁻¹ := rfl

theorem inversion_involutive : Function.Involutive inversion := inv_inv

/-- Inversion on each quotient is a genuine continuous group automorphism. -/
def stageInversion (n : ℕ) : Stage n ≃ₜ* Stage n where
  toMulEquiv := MulEquiv.inv _
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

@[simp] theorem projection_inversion (n : ℕ) (z : Circle) :
    projection n (inversion z) = stageInversion n (projection n z) :=
  map_inv _ _

theorem transition_inversion {n m : ℕ} (h : n ≤ m) (x : Stage n) :
    transition h (stageInversion n x) = stageInversion m (transition h x) :=
  map_inv _ _

/-- The alternative entire projection family, using the same inversion at every stage. -/
def inverseProjection (n : ℕ) : Circle →* Stage n :=
  (projection n).comp inversion.toMonoidHom

theorem inverseProjection_continuous (n : ℕ) : Continuous (inverseProjection n) :=
  (projection_continuous n).comp inversion.continuous

theorem inverseProjection_surjective (n : ℕ) :
    Function.Surjective (inverseProjection n) :=
  (projection_surjective n).comp inversion.surjective

theorem inverseProjection_kernel (n : ℕ) :
    (inverseProjection n).ker = torsionN (level n) := by
  ext z
  change projection n z⁻¹ = 1 ↔ z ^ level n = 1
  rw [map_inv, inv_eq_one, ← MonoidHom.mem_ker, projection_kernel, mem_torsionN]

theorem transition_inverseProjection {n m : ℕ} (h : n ≤ m) (z : Circle) :
    transition h (inverseProjection n z) = inverseProjection m z := rfl

/-- Keep the source's simultaneous ambiguity, without independently flipping stages. -/
def projectionOrbit : Set (∀ n : ℕ, Circle →* Stage n) :=
  {projection, inverseProjection}

theorem mem_projectionOrbit (f : ∀ n : ℕ, Circle →* Stage n) :
    f ∈ projectionOrbit ↔ f = projection ∨ f = inverseProjection := by
  simp only [projectionOrbit, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Changing the sign twice restores the original entire projection family. -/
theorem inverseProjection_inversion (n : ℕ) (z : Circle) :
    inverseProjection n (inversion z) = projection n z := by
  change projection n (z⁻¹)⁻¹ = projection n z
  rw [inv_inv]

/-- Embed the actual circle's N-torsion into the complex field's N-th roots. -/
def torsionNToComplexRoots (N : ℕ) : torsionN N → rootsOfUnity N ℂ :=
  fun z => ⟨Circle.toUnits z.1, (mem_rootsOfUnity' N _).mpr (by
    exact congrArg (fun w : Circle => (w : ℂ)) ((mem_torsionN N z.1).mp z.2))⟩

theorem torsionNToComplexRoots_injective (N : ℕ) :
    Function.Injective (torsionNToComplexRoots N) := by
  intro z w h
  apply Subtype.ext
  apply Circle.ext
  exact congrArg (fun u : rootsOfUnity N ℂ => ((u.1 : ℂˣ) : ℂ)) h

/-- These are genuinely finite torsion groups whenever N is nonzero. -/
instance torsionN_finite (N : ℕ) [NeZero N] : Finite (torsionN N) :=
  Finite.of_injective _ (torsionNToComplexRoots_injective N)


end Iut.SourceFaithful.ActualArchimedeanUnits

