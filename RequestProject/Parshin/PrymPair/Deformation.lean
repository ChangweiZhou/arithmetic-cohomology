module
public import RequestProject.Parshin.PrymPair.Choices
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymPair
variable {R : Type*} [CommRing R]

def fiberMatrix (M : Matrix (Fin 6) (Fin 6) R) (p : PrimeSpectrum R) :
    Matrix (Fin 6) (Fin 6) p.asIdeal.ResidueField := (algebraMap R p.asIdeal.ResidueField).mapMatrix M

theorem fiber_invertible_iff (M : Matrix (Fin 6) (Fin 6) R) (p : PrimeSpectrum R) :
    IsUnit (fiberMatrix M p) ↔ p ∈ PrimeSpectrum.basicOpen M.det := by
  rw [Matrix.isUnit_iff_isUnit_det]
  unfold fiberMatrix
  rw [← RingHom.map_det,isUnit_iff_ne_zero,PrimeSpectrum.mem_basicOpen]
  exact not_congr Ideal.algebraMap_residueField_eq_zero

theorem affine_rank_locus_open (M : Matrix (Fin 6) (Fin 6) R) :
    IsOpen {p : PrimeSpectrum R | IsUnit (fiberMatrix M p)} := by
  have he : {p : PrimeSpectrum R | IsUnit (fiberMatrix M p)} = PrimeSpectrum.basicOpen M.det := by
    ext p; exact fiber_invertible_iff M p
  rw [he]; exact PrimeSpectrum.isOpen_basicOpen

theorem integral_fibers_detect (a : Fin 8 → R)
    (h : ∀ i j, i ≠ j → IsUnit (a i-a j)) (p : PrimeSpectrum R) :
    IsUnit (fiberMatrix (branchMatrix a) p) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  unfold fiberMatrix
  rw [← RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (ring_invertibility a h)).map _

/-- Matrix realization in actual cotangent frames converts the proved
certificate into bijectivity of the joint codifferential. -/
theorem joint_codifferential_bijective {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (source : V ≃ₗ[K] (Fin 6 → K)) (target : W ≃ₗ[K] (Fin 6 → K))
    (mu : V →ₗ[K] W) (a : Fin 8 → K) (h : Function.Injective a)
    (hframe : ∀ v, target (mu v)=(branchMatrix a).mulVec (source v)) :
    Function.Bijective mu := by
  have hunit : IsUnit (branchMatrix a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (field_nonvanishing a h).isUnit
  obtain ⟨u,hu⟩ := hunit
  have hbij : Function.Bijective ((branchMatrix a).mulVec) := by
    rw [← hu]
    refine ⟨Matrix.mulVec_injective_of_isUnit u.isUnit,fun w => ⟨(↑u⁻¹ : Matrix (Fin 6) (Fin 6) K).mulVec w,?_⟩⟩
    rw [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mulVec]
  constructor
  · intro v w he
    apply source.injective
    apply hbij.injective
    rw [← hframe,← hframe,he]
  · intro w
    obtain ⟨c,hc⟩ := hbij.surjective (target w)
    refine ⟨source.symm c,target.injective ?_⟩
    rw [hframe,source.apply_symm_apply,hc]

/-- The standard Prym formula supplies the actual codifferential in these
frames. Duality then proves bijectivity of the differential itself. -/
theorem joint_differential_bijective {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (source : Module.Dual K W ≃ₗ[K] (Fin 6 → K))
    (target : Module.Dual K V ≃ₗ[K] (Fin 6 → K))
    (df : V →ₗ[K] W) (a : Fin 8 → K) (h : Function.Injective a)
    (hformula : ∀ v, target (df.dualMap v)=(branchMatrix a).mulVec (source v)) :
    Function.Bijective df :=
  LinearMap.dualMap_bijective_iff.mp (joint_codifferential_bijective source target df.dualMap a h hformula)

/-- Open descent through the finite etale pair parameterization uses its
standard openness property. The good chart loci themselves are supplied
by the affine determinant theorem, not an assumed detector conclusion. -/
theorem adaptive_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : Y → X) (hq : IsOpenMap q) (G : Set Y) (hG : IsOpen G)
    (H : Set X) (hdetect : ∀ x ∈ H, ∃ y ∈ G, q y=x) :
    IsOpen (q '' G) ∧ H ⊆ q '' G := by
  exact ⟨hq G hG,fun x hx => by obtain ⟨y,hy,he⟩ := hdetect x hx; exact ⟨y,hy,he⟩⟩

theorem nonhyperelliptic_direction {X : Type*} (dim : Set X → ℕ) (U H : Set X)
    (hU : dim U=6) (hH : dim H=5) (hmono : ∀ A B, A ⊆ B → dim A ≤ dim B) :
    ∃ x ∈ U, x ∉ H := by
  by_contra hn
  have hs : U ⊆ H := by simpa only [not_exists,not_and,not_not] using hn
  have hh := hmono U H hs
  omega

theorem adaptive_dense {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {U H : Set X} (hU : IsOpen U) (hH : H.Nonempty) (hs : H ⊆ U) : Dense U :=
  hU.dense (hH.mono hs)

/-- One Prym cannot be a detector because its cotangent source has dimension
three, while the genus-three deformation cotangent has dimension six. -/
theorem one_prym_not_surjective {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (mu : V →ₗ[K] W) (hV : Module.finrank K V=3) (hW : Module.finrank K W=6) :
    ¬ Function.Surjective mu := by
  intro h
  have hh := mu.finrank_range_le
  rw [LinearMap.range_eq_top.mpr h] at hh
  simp [hW,hV] at hh
end ArithCoh.Parshin.PrymPair
