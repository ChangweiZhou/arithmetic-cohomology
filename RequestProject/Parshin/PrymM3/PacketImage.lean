module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3

section Packet

variable {R I : Type*} [CommRing R] [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
variable {W : Type*} [AddCommGroup W] [Module R W]

/-- The full finite packet sums the specified block maps. Its source is the
finite dependent product, which also models the finite direct sum. No geometric
construction of the blocks or their maps is asserted here. -/
def fullPacketMap (μ : ∀ i, V i →ₗ[R] W) : (∀ i, V i) →ₗ[R] W :=
  ∑ i, (μ i).comp (LinearMap.proj i)

theorem fullPacketMap_apply (μ : ∀ i, V i →ₗ[R] W) (v : ∀ i, V i) :
    fullPacketMap μ v = ∑ i, μ i (v i) := by
  simp [fullPacketMap]

/-- A single actual block vector gives its block image in the packet. -/
theorem fullPacketMap_single [DecidableEq I] (μ : ∀ i, V i →ₗ[R] W)
    (i : I) (v : V i) : fullPacketMap μ (Pi.single i v) = μ i v := by
  rw [fullPacketMap_apply]
  simp_rw [LinearMap.apply_single]
  simp

theorem block_range_le_fullPacketMap_range (μ : ∀ i, V i →ₗ[R] W) (i : I) :
    LinearMap.range (μ i) ≤ LinearMap.range (fullPacketMap μ) := by
  classical
  rintro w ⟨v, rfl⟩
  exact ⟨Pi.single i v, fullPacketMap_single μ i v⟩

/-- The intrinsic packet image is exactly the sum of its actual block images.
This proves the equality without assuming packet rank or surjectivity. -/
theorem fullPacketMap_range (μ : ∀ i, V i →ₗ[R] W) :
    LinearMap.range (fullPacketMap μ) = ⨆ i, LinearMap.range (μ i) := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    rw [fullPacketMap_apply]
    exact Submodule.sum_mem_iSup (fun i => ⟨v i, rfl⟩)
  · exact iSup_le (block_range_le_fullPacketMap_range μ)

theorem fullPacketMap_range_le_iff (μ : ∀ i, V i →ₗ[R] W) (L : Submodule R W) :
    LinearMap.range (fullPacketMap μ) ≤ L ↔ ∀ i, LinearMap.range (μ i) ≤ L := by
  rw [fullPacketMap_range, iSup_le_iff]

theorem fullPacketMap_surjective_iff (μ : ∀ i, V i →ₗ[R] W) :
    Function.Surjective (fullPacketMap μ) ↔ (⨆ i, LinearMap.range (μ i)) = ⊤ := by
  rw [← LinearMap.range_eq_top, fullPacketMap_range]

/-- Relabeling all blocks by a bijection preserves the packet image. -/
theorem fullPacketMap_relabel_range {J : Type*} [Fintype J] (e : J ≃ I)
    (μ : ∀ i, V i →ₗ[R] W) :
    LinearMap.range (fullPacketMap (fun j => μ (e j))) =
      LinearMap.range (fullPacketMap μ) := by
  rw [fullPacketMap_range, fullPacketMap_range]
  exact e.iSup_comp (g := fun i => LinearMap.range (μ i))

variable {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]

/-- Invertible source changes over the stated base ring preserve the image.
For integral lattices these must be linear equivalences over the integral ring,
not merely equivalences after passing to its fraction field. -/
theorem fullPacketMap_sourceEquiv_range (μ : ∀ i, V i →ₗ[R] W)
    (e : ∀ i, U i ≃ₗ[R] V i) :
    LinearMap.range (fullPacketMap (fun i => (μ i).comp (e i).toLinearMap)) =
      LinearMap.range (fullPacketMap μ) := by
  rw [fullPacketMap_range, fullPacketMap_range]
  congr 1
  funext i
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (e i))

/-- The specified family of linear source maps acts coordinate by coordinate. -/
def packetSourceMap (f : ∀ i, V i →ₗ[R] U i) : (∀ i, V i) →ₗ[R] (∀ i, U i) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))

omit [Fintype I] in
theorem packetSourceMap_apply (f : ∀ i, V i →ₗ[R] U i) (v : ∀ i, V i) (i : I) :
    packetSourceMap f v i = f i (v i) := rfl

variable {W' : Type*} [AddCommGroup W'] [Module R W']

/-- A supplied block compatibility identity implies packet naturality. This is
linear algebra of already specified maps, not a construction of stack descent. -/
theorem fullPacketMap_naturality (μ : ∀ i, V i →ₗ[R] W)
    (ν : ∀ i, U i →ₗ[R] W') (f : ∀ i, V i →ₗ[R] U i) (t : W →ₗ[R] W')
    (hcompat : ∀ i, (ν i).comp (f i) = t.comp (μ i)) :
    (fullPacketMap ν).comp (packetSourceMap f) = t.comp (fullPacketMap μ) := by
  ext v
  simp only [LinearMap.comp_apply, fullPacketMap_apply, packetSourceMap_apply,
    map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact LinearMap.congr_fun (hcompat i) (v i)

/-- Target coordinates transport the packet image by the specified target map. -/
theorem fullPacketMap_target_range (μ : ∀ i, V i →ₗ[R] W) (t : W →ₗ[R] W') :
    LinearMap.range (fullPacketMap (fun i => t.comp (μ i))) =
      (LinearMap.range (fullPacketMap μ)).map t := by
  have hmap : fullPacketMap (fun i => t.comp (μ i)) = t.comp (fullPacketMap μ) := by
    ext v
    simp [fullPacketMap_apply, map_sum]
  rw [hmap, LinearMap.range_comp]

end Packet

section Sign

variable {R A B C : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C]

/-- Two deck signs cancel for a specified bilinear product. Interpreting this as
an actual multiplication of anti-invariant sections requires the geometric map. -/
theorem bilinear_neg_neg (b : A →ₗ[R] B →ₗ[R] C) (u : A) (v : B) :
    b (-u) (-v) = b u v := by
  simp

end Sign

section Dimension

variable {K I : Type*} [Field K] [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable [∀ i, Module.Finite K (V i)]

/-- The genus-three packet's numerical source dimension, conditional on an
actual 63-element index set and actual three-dimensional blocks. Counting
two-torsion and constructing symmetric-square Hodge blocks are external. -/
theorem packet_finrank_189 (hcard : Fintype.card I = 63)
    (hblocks : ∀ i, Module.finrank K (V i) = 3) :
    Module.finrank K (∀ i, V i) = 189 := by
  rw [Module.finrank_pi_fintype]
  simp [hblocks, hcard]

end Dimension

section TwoTorsionIndex

/-- The 63 nonzero points of a six-dimensional `𝔽₂`-space: the index set of the
genus-three packet, read as the nonzero 2-torsion. Only the cardinality is fixed
here; identifying the index with actual 2-torsion is external. -/
def NonzeroTwoTorsion : Type := {v : Fin 6 → ZMod 2 // v ≠ 0}

instance : Fintype NonzeroTwoTorsion := by unfold NonzeroTwoTorsion; infer_instance

theorem card_nonzeroTwoTorsion : Fintype.card NonzeroTwoTorsion = 63 := by
  unfold NonzeroTwoTorsion
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_unique]
  norm_num

/-- The packet dimension with the index cardinality discharged. Only the rank-three
Hodge blocks remain as geometric input. -/
theorem packet_finrank_189_of_two_torsion {K : Type*} [Field K]
    {V : NonzeroTwoTorsion → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] (hblocks : ∀ i, Module.finrank K (V i) = 3) :
    Module.finrank K (∀ i, V i) = 189 :=
  packet_finrank_189 card_nonzeroTwoTorsion hblocks

end TwoTorsionIndex

end ArithCoh.Parshin.PrymM3
