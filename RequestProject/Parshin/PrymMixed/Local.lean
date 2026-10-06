module
public import RequestProject.Parshin.PrymMixed.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary
variable {R S : Type*} [CommRing R] [CommRing S]

theorem fourPacket_map (f : R →+* S) (a : Fin 8 → R) :
    (fourPacket a).map f=fourPacket (f ∘ a) := by
  ext i j
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [fourPacket,Matrix.fromCols,branchMatrix,repairMatrix,repairLabels,jointMatrix,
      quartic,rootsCubic,Matrix.map_apply,Function.comp_def]

/-- A unit maximal minor supplies a right preimage, even for a general
column selection. No desired surjectivity is assumed. -/
theorem surjective_of_unit_minor {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix (Fin 6) J R) (s : Fin 6 → J) (h : IsUnit ((M.submatrix id s).det)) :
    Function.Surjective M.mulVec := by
  intro y
  obtain ⟨p,hp⟩ := (unit_matrix_bijective _ ((Matrix.isUnit_iff_isUnit_det _).mpr h)).surjective y
  refine ⟨∑ k : Fin 6, p k • (Pi.single (s k) (1 : R) : J → R),?_⟩
  change M.mulVecLin _=y
  rw [map_sum]
  simp_rw [map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rw [← hp]
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Finset.sum_apply,mul_comm]

/-- Arbitrary local rings, with no restriction on the characteristic for
the algebraic statement. Characteristic two is excluded only geometrically. -/
theorem four_unit_minor [IsLocalRing R] (a : Fin 8 → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    ∃ s : Fin 6 → Fin 6 ⊕ Fin 6, IsUnit ((fourPacket a).submatrix id s).det := by
  obtain ⟨s,hs⟩ := four_minor_nonzero (IsLocalRing.residue R ∘ a) h
  refine ⟨s,(IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [RingHom.map_det]
  have he : ((fourPacket a).submatrix id s).map (IsLocalRing.residue R)=
      (fourPacket (IsLocalRing.residue R ∘ a)).submatrix id s := by
    rw [← fourPacket_map]; rfl
  change (((fourPacket a).submatrix id s).map (IsLocalRing.residue R)).det ≠ 0
  rwa [he]

theorem four_surjective [IsLocalRing R] (a : Fin 8 → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) : Function.Surjective (fourPacket a).mulVec := by
  obtain ⟨s,hs⟩ := four_unit_minor a h
  exact surjective_of_unit_minor _ s hs

theorem four_fitting_unit [IsLocalRing R] (a : Fin 8 → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) : packetIdeal a=⊤ := by
  obtain ⟨s,hs⟩ := four_unit_minor a h
  exact Ideal.eq_top_of_isUnit_mem (I := packetIdeal a)
    (Ideal.subset_span (Set.mem_range.mpr ⟨s,rfl⟩)) hs

/-- Standard geometric realization is a coordinate identification only.
The conclusion follows from the proved matrix theorem. -/
theorem stable_four_surjective [IsLocalRing R]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] (Fin 6 ⊕ Fin 6 → R)) (target : W ≃ₗ[R] (Fin 6 → R))
    (mu : V →ₗ[R] W) (a : Fin 8 → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a))
    (hframe : ∀ v, target (mu v)=(fourPacket a).mulVec (source v)) : Function.Surjective mu := by
  intro w
  obtain ⟨v,hv⟩ := four_surjective a h (target w)
  refine ⟨source.symm v,target.injective ?_⟩
  rw [hframe,source.apply_symm_apply,hv]
theorem four_field_surjective {K : Type*} [Field K] (a : Fin 8 → K)
    (h : AtMostTwo a) : Function.Surjective (fourPacket a).mulVec := by
  obtain ⟨s,hs⟩ := four_minor_nonzero a h
  exact surjective_of_unit_minor _ s (isUnit_iff_ne_zero.mpr hs)

theorem two_collision_mixed_unit (a : Fin 8 → R)
    (h02 : IsUnit (a 0-a 2)) (h05 : IsUnit (a 0-a 5))
    (h15 : IsUnit (a 1-a 5)) (h16 : IsUnit (a 1-a 6)) (h17 : IsUnit (a 1-a 7)) :
    IsUnit ((fourPacket a).submatrix id (mixedSelection (Sum.inr 4))).det := by
  rw [two_collision_mixed_determinant]
  exact (((h02.mul h05).mul h15).mul h16).mul h17

theorem two_collision_surjective (a : Fin 8 → R)
    (h02 : IsUnit (a 0-a 2)) (h05 : IsUnit (a 0-a 5))
    (h15 : IsUnit (a 1-a 5)) (h16 : IsUnit (a 1-a 6)) (h17 : IsUnit (a 1-a 7)) :
    Function.Surjective (fourPacket a).mulVec :=
  surjective_of_unit_minor _ _ (two_collision_mixed_unit a h02 h05 h15 h16 h17)
end ArithCoh.Parshin.PrymMixed
