module
public import RequestProject.Parshin.PrymUniversal.FourField
public import RequestProject.Parshin.PrymUniversal.MatrixImage
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev FourIndex (t : ℕ) :=
  (Fin (t+3) ⊕ Fin (t+3)) ⊕ ((Fin (t+1) ⊕ Fin 1) ⊕ (Fin (t+1) ⊕ Fin 1))

def fourPoly (t : ℕ) (a : Fin (t+8) → R) : FourIndex t → R[X]
  | .inl (.inl k) => q (a 0) (a 1)*X^k.val
  | .inl (.inr k) => q (a 2) (a 5)*X^k.val
  | .inr (.inl (.inl k)) => F₁ t a*X^k.val
  | .inr (.inl (.inr _)) => G₁ t a
  | .inr (.inr (.inl k)) => F₂ t a*X^k.val
  | .inr (.inr (.inr _)) => G₂ t a

theorem four_span (t : ℕ) (a : Fin (t+8) → R) :
    Submodule.span R (Set.range (fourPoly t a))=fourEven t a := by
  obtain ⟨hq1,hq2,hf1,hg1,hf2,hg2⟩ := four_members t a
  let L := Submodule.span R (Set.range (fourPoly t a))
  have hm (j : FourIndex t) : fourPoly t a j∈L := Submodule.subset_span ⟨j,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases j with (k | k) | ((k | k) | (k | k))
    · exact hq1 (multiple_mem _ (t+2) k (by omega))
    · exact hq2 (multiple_mem _ (t+2) k (by omega))
    · have hf : multiples (F₁ t a) t ≤ fourEven t a := by
        unfold fourEven; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
      exact hf (multiple_mem _ t k (by omega))
    · exact hg1
    · have hf : multiples (F₂ t a) t ≤ fourEven t a := by
        unfold fourEven; exact le_sup_of_le_left le_sup_right
      exact hf (multiple_mem _ t k (by omega))
    · exact hg2
  · unfold fourEven
    apply sup_le <;> try apply sup_le
    · apply sup_le
      · apply sup_le
        · apply sup_le
          · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; exact hm (.inl (.inl k))
          · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; exact hm (.inl (.inr k))
        · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; exact hm (.inr (.inl (.inl k)))
      · apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        fin_cases k
        simpa using hm (.inr (.inl (.inr 0)))
    · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; exact hm (.inr (.inr (.inl k)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      fin_cases k
      simpa using hm (.inr (.inr (.inr 0)))

def fourMatrix (t : ℕ) (a : Fin (t+8) → R) : Matrix (Fin (t+5)) (FourIndex t) R :=
  fun i j => (fourPoly t a j).coeff i.val

def fourFinMatrix (t : ℕ) (a : Fin (t+8) → R) :
    Matrix (Fin (t+5)) (Fin (Fintype.card (FourIndex t))) R :=
  (fourMatrix t a).submatrix id (Fintype.equivFin (FourIndex t)).symm

theorem fourPoly_map (f : R →+* S) (t : ℕ) (a : Fin (t+8) → R) (j : FourIndex t) :
    (fourPoly t a j).map f=fourPoly t (f ∘ a) j := by
  rcases j with (k | k) | ((k | k) | (k | k)) <;>
    simp [fourPoly,F₁,F₂,G₁,G₂,tailForm,q,Polynomial.map_prod,Function.comp_def]

theorem fourFinMatrix_map (f : R →+* S) (t : ℕ) (a : Fin (t+8) → R) :
    (fourFinMatrix t a).map f=fourFinMatrix t (f ∘ a) := by
  ext i j
  simpa [fourFinMatrix,fourMatrix,Matrix.map_apply,Matrix.submatrix_apply,coeff_map] using
    congrArg (fun p : S[X] => p.coeff i.val) (fourPoly_map f t a ((Fintype.equivFin (FourIndex t)).symm j))

variable {K : Type*} [Field K]

theorem four_field_surjective (t : ℕ) (a : Fin (t+8) → K) (h : AtMostTwo a) :
    Function.Surjective (fourFinMatrix t a).mulVec := by
  apply coefficient_matrix_surjective (fun j => fourPoly t a ((Fintype.equivFin (FourIndex t)).symm j))
  have he : Set.range (fun j => fourPoly t a ((Fintype.equivFin (FourIndex t)).symm j))=
      Set.range (fourPoly t a) := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨Fintype.equivFin (FourIndex t) j,by simp⟩
  rw [he,four_span,four_field_coverage t a h]

/-- The coverage theorem lifts from residue fields to arbitrary local
rings through an actual unit maximal minor. -/
theorem four_unit_minor [IsLocalRing R] (t : ℕ) (a : Fin (t+8) → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    ∃ s : Fin (t+5) → Fin (Fintype.card (FourIndex t)),
      IsUnit ((fourFinMatrix t a).submatrix id s).det := by
  obtain ⟨s,hs⟩ := nonzero_minor_of_surjective _ (four_field_surjective t (IsLocalRing.residue R ∘ a) h)
  refine ⟨s,(IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [RingHom.map_det]
  change (((fourFinMatrix t a).map (IsLocalRing.residue R)).submatrix id s).det≠0
  rwa [fourFinMatrix_map]

theorem four_local_surjective [IsLocalRing R] (t : ℕ) (a : Fin (t+8) → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    Function.Surjective (fourFinMatrix t a).mulVec := by
  obtain ⟨s,hs⟩ := four_unit_minor t a h
  exact surjective_of_unit_minor _ s hs

theorem four_fitting_unit [IsLocalRing R] (t : ℕ) (a : Fin (t+8) → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    Envelope.minorIdeal (fourFinMatrix t a)=⊤ := by
  obtain ⟨s,hs⟩ := four_unit_minor t a h
  exact Ideal.eq_top_of_isUnit_mem (I := Envelope.minorIdeal (fourFinMatrix t a))
    (Ideal.subset_span (Set.mem_range.mpr ⟨s,rfl⟩)) hs

/-- Adding the odd monomial coordinates, supplied by either quartet,
preserves coverage. The arbitrary k specialization includes k=g-2. -/
theorem four_with_odd_surjective [IsLocalRing R] (t k : ℕ) (a : Fin (t+8) → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    Function.Surjective (Matrix.fromBlocks (fourFinMatrix t a) 0 0
      (1 : Matrix (Fin k) (Fin k) R)).mulVec := by
  intro y
  obtain ⟨v,hv⟩ := four_local_surjective t a h (fun i => y (.inl i))
  refine ⟨Sum.elim v (fun i => y (.inr i)),?_⟩
  ext i
  rcases i with i | i
  · simpa [Matrix.fromBlocks_mulVec] using congrFun hv i
  · simp [Matrix.fromBlocks_mulVec]
end ArithCoh.Parshin.PrymUniversal
