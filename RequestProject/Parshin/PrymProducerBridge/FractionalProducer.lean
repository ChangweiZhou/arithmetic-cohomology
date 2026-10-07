import RequestProject.SerreLambda.ArithmeticSerreDeterminant
import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Parshin.PrymCorrelatedPacket.SectionTensor

/-!
# Fractional coordinates of the actual arithmetic determinant producer

S6 produces a tensor of genuine invertible determinant lattices from the
common geometric Cech complex. Mathlib's equivalence between invertible
submodules and invertible fractional ideals retains these lattices exactly.
This file supplies the resulting metrized fractional line to the Parshin
packet. A log metric is still supplied explicitly on coordinate `1` in
these chosen determinant coordinates. An analytic Hodge Gram matrix needs
its actual cohomology determinant comparison, including the scalar, before
it supplies this metric. No Quillen metric, Deligne pairing, or arithmetic
Riemann--Roch comparison is asserted here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors
open NumberField AlgebraicGeometry
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda

namespace ArithCoh.Parshin.PrymProducerBridge

attribute [local irreducible] commonCechFiniteModel

variable {K : Type} [Field K] [NumberField K]

/-- The actual fractional ideal of an invertible integral lattice. The
inverse of Mathlib's multiplicative equivalence preserves its submodule. -/
def invertibleFractional (I : (Submodule (𝓞 K) K)ˣ) :
    FractionalIdeal (𝓞 K)⁰ K :=
  ((FractionalIdeal.unitsMulEquivSubmodule (S := (𝓞 K)⁰) (P := K)).symm I).val

@[simp] theorem invertibleFractional_submodule (I : (Submodule (𝓞 K) K)ˣ) :
    (invertibleFractional I : Submodule (𝓞 K) K) = I.val := rfl

theorem invertibleFractional_ne_zero (I : (Submodule (𝓞 K) K)ˣ) :
    invertibleFractional I ≠ 0 :=
  Units.ne_zero _

@[simp] theorem invertibleFractional_one :
    invertibleFractional (1 : (Submodule (𝓞 K) K)ˣ) = 1 := by
  exact congrArg Units.val
    (map_one (FractionalIdeal.unitsMulEquivSubmodule
      (S := (𝓞 K)⁰) (P := K)).symm)

@[simp] theorem invertibleFractional_mul (I J : (Submodule (𝓞 K) K)ˣ) :
    invertibleFractional (I * J) = invertibleFractional I * invertibleFractional J := by
  exact congrArg Units.val
    (map_mul (FractionalIdeal.unitsMulEquivSubmodule
      (S := (𝓞 K)⁰) (P := K)).symm I J)

@[simp] theorem invertibleFractional_inv (I : (Submodule (𝓞 K) K)ˣ) :
    invertibleFractional I⁻¹ = (invertibleFractional I)⁻¹ := by
  simpa only [invertibleFractional, Units.val_inv_eq_inv_val] using congrArg Units.val
    (map_inv (FractionalIdeal.unitsMulEquivSubmodule
      (S := (𝓞 K)⁰) (P := K)).symm I)

@[simp] theorem invertibleFractional_pow (I : (Submodule (𝓞 K) K)ˣ) (n : ℕ) :
    invertibleFractional (I ^ n) = (invertibleFractional I) ^ n := by
  exact congrArg Units.val
    (map_pow (FractionalIdeal.unitsMulEquivSubmodule
      (S := (𝓞 K)⁰) (P := K)).symm I n)

@[simp] theorem invertibleFractional_prod {ι : Type*} [Fintype ι]
    (I : ι → (Submodule (𝓞 K) K)ˣ) :
    invertibleFractional (∏ i, I i) = ∏ i, invertibleFractional (I i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

/-- Supply a log metric on the retained determinant coordinates. Every
finite-place term comes from the actual integral lattice `I`. -/
def invertibleMetrizedLine (I : (Submodule (𝓞 K) K)ˣ)
    (metric : InfinitePlace K → ℝ) : MetrizedFractionalLine K where
  lattice := invertibleFractional I
  lattice_ne_zero := invertibleFractional_ne_zero I
  logMetric := metric

@[simp] theorem invertibleMetrizedLine_lattice (I : (Submodule (𝓞 K) K)ˣ)
    (metric : InfinitePlace K → ℝ) :
    ((invertibleMetrizedLine I metric).lattice : Submodule (𝓞 K) K) = I.val := rfl

@[simp] theorem invertibleMetrizedLine_logMetric (I : (Submodule (𝓞 K) K)ˣ)
    (metric : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    (invertibleMetrizedLine I metric).logMetric w = metric w := rfl

theorem invertibleMetrizedLine_degree (I : (Submodule (𝓞 K) K)ˣ)
    (metric : InfinitePlace K → ℝ) :
    (invertibleMetrizedLine I metric).degree =
      -Real.log (FractionalIdeal.absNorm (invertibleFractional I) : ℝ)
        - ∑ w : InfinitePlace K, (w.mult : ℝ) * metric w := rfl

theorem tensorPower_lattice_coefficient (A : MetrizedFractionalLine K) (n : ℕ) :
    (A.tensorPower n).lattice = A.lattice ^ n := by
  induction n with
  | zero => simp [MetrizedFractionalLine.tensorPower, MetrizedFractionalLine.unit]
  | succ n ih =>
    simp only [MetrizedFractionalLine.tensorPower, MetrizedFractionalLine.tensor,
      ih, pow_succ]

/-- The packet lattice is formed from the actual integral determinant
coordinates, before conversion to fractional ideals. -/
def integralPacketLattice {ι : Type*} [Fintype ι]
    (target : (Submodule (𝓞 K) K)ˣ) (roots : ι → (Submodule (𝓞 K) K)ˣ) :
    (Submodule (𝓞 K) K)ˣ :=
  target ^ Fintype.card ι * ∏ i, ((roots i)⁻¹) ^ 6

theorem fractionalPacket_lattice_from_integral {ι : Type*} [Fintype ι]
    (target : (Submodule (𝓞 K) K)ˣ) (roots : ι → (Submodule (𝓞 K) K)ˣ)
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : ι → InfinitePlace K → ℝ) :
    (PrymAdelicPacket.fractionalPacket (invertibleMetrizedLine target targetMetric)
      (fun i => invertibleMetrizedLine (roots i) (rootMetric i))).lattice =
        invertibleFractional (integralPacketLattice target roots) := by
  simp only [PrymAdelicPacket.fractionalPacket, MetrizedFractionalLine.tensor,
    MetrizedFractionalLine.finiteTensor, MetrizedFractionalLine.dual,
    tensorPower_lattice_coefficient, invertibleMetrizedLine, integralPacketLattice,
    invertibleFractional_mul, invertibleFractional_pow, invertibleFractional_prod,
    invertibleFractional_inv]

variable (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (hL : LocallyRankOne L)

/-- The product of the two actual determinant lattices of the chosen
geometric finite projective model, with degree one taken inversely. -/
def arithmeticLambdaLattice : (Submodule (𝓞 K) K)ˣ :=
  (integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0).lattice *
  (integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1).lattice⁻¹

/-- The actual cohomology determinant, in its genuine lattice coordinates.
The map uses the integral multiplication/dual evaluation equivalence. -/
def arithmeticLambdaCoordinateEquiv :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      (arithmeticLambdaLattice C L hL : Submodule (𝓞 K) K) :=
  lambdaLatticeEquiv _ _

/-- The fractional line used by the packet now receives its lattice from
the actual geometric arithmetic determinant producer. -/
def arithmeticLambdaFractionalLine (metric : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K :=
  invertibleMetrizedLine (arithmeticLambdaLattice C L hL) metric

@[simp] theorem arithmeticLambdaFractionalLine_submodule
    (metric : InfinitePlace K → ℝ) :
    ((arithmeticLambdaFractionalLine C L hL metric).lattice : Submodule (𝓞 K) K) =
      (arithmeticLambdaLattice C L hL).val := rfl

/-- Equality of underlying lattices upgrades the coordinate map to an
integral equivalence with the fractional ideal's actual module. -/
def arithmeticLambdaFractionalCoordinateEquiv (metric : InfinitePlace K → ℝ) :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      (arithmeticLambdaFractionalLine C L hL metric).lattice :=
  arithmeticLambdaCoordinateEquiv C L hL

/-- A nonzero integral determinant element exists even when the line is
not globally free. This uses the actual nonzero fractional ideal, without
postulating a global integral basis. -/
theorem arithmeticLambda_exists_nonzero :
    ∃ x : arithmeticLambdaLine C L hL, x ≠ 0 := by
  have h := (FractionalIdeal.eq_zero_iff).not.mp
    (invertibleFractional_ne_zero (arithmeticLambdaLattice C L hL))
  push_neg at h
  obtain ⟨c, hc, hn⟩ := h
  let e := arithmeticLambdaCoordinateEquiv C L hL
  refine ⟨e.symm ⟨c, hc⟩, ?_⟩
  intro hx
  have he : (⟨c, hc⟩ : (arithmeticLambdaLattice C L hL : Submodule (𝓞 K) K)) = 0 :=
    e.symm.map_eq_zero_iff.mp hx
  exact hn (congrArg Subtype.val he)

/-- The number-field coordinate of an actual integral determinant element. -/
def arithmeticLambdaCoordinate (x : arithmeticLambdaLine C L hL) : K :=
  (arithmeticLambdaCoordinateEquiv C L hL x : K)

theorem arithmeticLambdaCoordinate_mem (metric : InfinitePlace K → ℝ)
    (x : arithmeticLambdaLine C L hL) :
    arithmeticLambdaCoordinate C L hL x ∈
      (arithmeticLambdaFractionalLine C L hL metric).lattice :=
  (arithmeticLambdaCoordinateEquiv C L hL x).property

theorem arithmeticLambdaCoordinate_ne_zero {x : arithmeticLambdaLine C L hL}
    (hx : x ≠ 0) : arithmeticLambdaCoordinate C L hL x ≠ 0 := by
  intro h
  apply hx
  apply (arithmeticLambdaCoordinateEquiv C L hL).map_eq_zero_iff.mp
  exact Subtype.ext h

/-- The actual number-field product formula supplies the section identity
for a nonzero element of the geometric integral determinant line. -/
theorem arithmeticLambda_degree_eq_coordinate (metric : InfinitePlace K → ℝ)
    {x : arithmeticLambdaLine C L hL} (hx : x ≠ 0) :
    (arithmeticLambdaFractionalLine C L hL metric).degree =
      (arithmeticLambdaFractionalLine C L hL metric).finiteSectionDegree
        (arithmeticLambdaCoordinate C L hL x) -
      (arithmeticLambdaFractionalLine C L hL metric).infiniteSectionLogNorm
        (arithmeticLambdaCoordinate C L hL x) :=
  MetrizedFractionalLine.degree_eq_section _
    (arithmeticLambdaCoordinate_ne_zero C L hL hx)

variable {ι : Type*} [Fintype ι]
  (roots : ι → C.X.Modules) (hRoots : ∀ i, LocallyRankOne (roots i))

/-- The packet's entire finite lattice now comes from actual arithmetic
determinants of geometric coefficient sheaves, with metrics supplied separately. -/
theorem arithmetic_packet_lattice
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : ι → InfinitePlace K → ℝ) :
    (PrymAdelicPacket.fractionalPacket
      (arithmeticLambdaFractionalLine C L hL targetMetric)
      (fun i => arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i))).lattice =
      invertibleFractional (integralPacketLattice (arithmeticLambdaLattice C L hL)
        (fun i => arithmeticLambdaLattice C (roots i) (hRoots i))) :=
  fractionalPacket_lattice_from_integral _ _ targetMetric rootMetric

/-- A single global rational section of the full packet, formed from
nonzero actual determinant elements. The inverse factors are rational
sections, and are not asserted to be integral dual sections. -/
def arithmeticPacketSection (targetSection : arithmeticLambdaLine C L hL)
    (rootSection : ∀ i, arithmeticLambdaLine C (roots i) (hRoots i)) : K :=
  (arithmeticLambdaCoordinate C L hL targetSection) ^ Fintype.card ι *
    ∏ i, ((arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i))⁻¹) ^ 6

theorem arithmeticPacketSection_ne_zero
    {targetSection : arithmeticLambdaLine C L hL}
    {rootSection : ∀ i, arithmeticLambdaLine C (roots i) (hRoots i)}
    (hTarget : targetSection ≠ 0) (hRoot : ∀ i, rootSection i ≠ 0) :
    arithmeticPacketSection C L hL roots hRoots targetSection rootSection ≠ 0 := by
  apply mul_ne_zero
  · exact pow_ne_zero _ (arithmeticLambdaCoordinate_ne_zero C L hL hTarget)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ (inv_ne_zero
      (arithmeticLambdaCoordinate_ne_zero C (roots i) (hRoots i) (hRoot i)))

theorem arithmeticPacketSection_finite_cost
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : ι → InfinitePlace K → ℝ)
    {targetSection : arithmeticLambdaLine C L hL}
    {rootSection : ∀ i, arithmeticLambdaLine C (roots i) (hRoots i)}
    (hTarget : targetSection ≠ 0) (hRoot : ∀ i, rootSection i ≠ 0) :
    (PrymAdelicPacket.fractionalPacket
      (arithmeticLambdaFractionalLine C L hL targetMetric)
      (fun i => arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i))).finiteSectionDegree
          (arithmeticPacketSection C L hL roots hRoots targetSection rootSection) =
      (Fintype.card ι : ℝ) *
        (arithmeticLambdaFractionalLine C L hL targetMetric).finiteSectionDegree
          (arithmeticLambdaCoordinate C L hL targetSection) -
      6 * ∑ i, (arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i)).finiteSectionDegree
          (arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i)) := by
  have ht := arithmeticLambdaCoordinate_ne_zero C L hL hTarget
  have hr i := arithmeticLambdaCoordinate_ne_zero C (roots i) (hRoots i) (hRoot i)
  have hroot i :
      ((arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i)).dual.tensorPower 6).finiteSectionDegree
          (((arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i))⁻¹)^6) =
        -6 * (arithmeticLambdaFractionalLine C (roots i) (hRoots i)
          (rootMetric i)).finiteSectionDegree
            (arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i)) := by
    rw [MetrizedFractionalLine.finiteSectionDegree_tensorPower _ (inv_ne_zero (hr i)) 6,
      MetrizedFractionalLine.finiteSectionDegree_dual _ (hr i)]
    norm_num
  rw [PrymAdelicPacket.fractionalPacket, arithmeticPacketSection]
  rw [MetrizedFractionalLine.finiteSectionDegree_tensor _ _
    (pow_ne_zero _ ht)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (inv_ne_zero (hr i))))]
  rw [MetrizedFractionalLine.finiteSectionDegree_tensorPower _ ht (Fintype.card ι)]
  rw [MetrizedFractionalLine.finiteSectionDegree_finiteTensor _ _
    (fun i => pow_ne_zero _ (inv_ne_zero (hr i)))]
  simp_rw [hroot]
  rw [← Finset.mul_sum]
  ring

theorem arithmeticPacketSection_infinite_cost
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : ι → InfinitePlace K → ℝ)
    {targetSection : arithmeticLambdaLine C L hL}
    {rootSection : ∀ i, arithmeticLambdaLine C (roots i) (hRoots i)}
    (hTarget : targetSection ≠ 0) (hRoot : ∀ i, rootSection i ≠ 0) :
    (PrymAdelicPacket.fractionalPacket
      (arithmeticLambdaFractionalLine C L hL targetMetric)
      (fun i => arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i))).infiniteSectionLogNorm
          (arithmeticPacketSection C L hL roots hRoots targetSection rootSection) =
      (Fintype.card ι : ℝ) *
        (arithmeticLambdaFractionalLine C L hL targetMetric).infiniteSectionLogNorm
          (arithmeticLambdaCoordinate C L hL targetSection) -
      6 * ∑ i, (arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i)).infiniteSectionLogNorm
          (arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i)) := by
  have ht := arithmeticLambdaCoordinate_ne_zero C L hL hTarget
  have hr i := arithmeticLambdaCoordinate_ne_zero C (roots i) (hRoots i) (hRoot i)
  have hroot i :
      ((arithmeticLambdaFractionalLine C (roots i) (hRoots i)
        (rootMetric i)).dual.tensorPower 6).infiniteSectionLogNorm
          (((arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i))⁻¹)^6) =
        -6 * (arithmeticLambdaFractionalLine C (roots i) (hRoots i)
          (rootMetric i)).infiniteSectionLogNorm
            (arithmeticLambdaCoordinate C (roots i) (hRoots i) (rootSection i)) := by
    rw [MetrizedFractionalLine.infiniteSectionLogNorm_tensorPower _ (inv_ne_zero (hr i)) 6,
      MetrizedFractionalLine.infiniteSectionLogNorm_dual]
    norm_num
  rw [PrymAdelicPacket.fractionalPacket, arithmeticPacketSection]
  rw [MetrizedFractionalLine.infiniteSectionLogNorm_tensor _ _
    (pow_ne_zero _ ht)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (inv_ne_zero (hr i))))]
  rw [MetrizedFractionalLine.infiniteSectionLogNorm_tensorPower _ ht (Fintype.card ι)]
  rw [MetrizedFractionalLine.infiniteSectionLogNorm_finiteTensor _ _
    (fun i => pow_ne_zero _ (inv_ne_zero (hr i)))]
  simp_rw [hroot]
  rw [← Finset.mul_sum]
  ring

end ArithCoh.Parshin.PrymProducerBridge
